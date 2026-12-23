/-
Surgeries on circles over a space, read on closed curves.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeComm
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.SelfMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Small
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Surgery
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Steps
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.TubeLoops
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Exchange

/-!
# Surgeries on circles, read on closed curves

Of the maps of two four-manifolds to a space `K` only the values on closed curves matter here.  A
surgery on a circle respects them if the circle is null in `K`, and then they extend.

## Main definitions

* `FurtherTheorems.StableTheory.SameOnLoops`: two maps to `K` which agree on closed curves.
* `FurtherTheorems.StableTheory.IsLoopStep`: a surgery on a circle over `K`.
-/

open Set Function Topology Metric
open HandleCalculus.Wall
open Manifold.CircleSurgery (circleVector norm_circleVector retraction_coe)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {K : Type*} [TopologicalSpace K]

/-- The maps `f` and `g` to `K` are homotopic on the closed curves off `S` which correspond to one
another under `h`. -/
def SameOnLoops {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, K)) (g : C(Y, K))
    (h : X → Y) (S : Set X) : Prop :=
  ∀ (γ : C(Circle, X)) (δ : C(Circle, Y)), (∀ θ, γ θ ∉ S) → (∀ θ, δ θ = h (γ θ)) →
    (f.comp γ).Homotopic (g.comp δ)

/-- Maps which are homotopic off a set agree on the closed curves off it. -/
theorem AgreeOff.sameOnLoops {A B : FourOver K} {h : A.space.carrier → B.space.carrier}
    {S : Set A.space.carrier} (hm : AgreeOff A B h S) : SameOnLoops A.map B.map h S := by
  obtain ⟨H, hH, h0, h1⟩ := hm
  intro γ δ hγ hδ
  refine ⟨⟨⟨fun p => H (p.1, γ p.2), hH.comp_continuous (by fun_prop) fun p => hγ p.2⟩,
    fun θ => h0 _ (hγ θ), fun θ => ?_⟩⟩
  show H (1, γ θ) = B.map (δ θ)
  rw [h1 _ (hγ θ), hδ]

/-- The second four-manifold over `K` is the first one surgered on a circle, as far as closed curves
see it. -/
def IsLoopStep (A B : FourOver K) : Prop :=
  ∃ (T : CircleModel → A.space.carrier) (F : SphereModel → B.space.carrier)
    (h : A.space.carrier → B.space.carrier),
    IsExchange A.space B.space T F h ∧ SameOnLoops A.map B.map h (circleCore T)

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier} {f : C(Z.carrier, K)} {g : C(M.carrier, K)}

/-- A circle which is surgered over `K` is null in `K`: it bounds a fibre of the sphere tube. -/
theorem nullhomotopic_core (e : IsExchange Z M T F h) (hs : SameOnLoops f g h (circleCore T)) :
    (f.comp e.circleTube.coreMap).Nullhomotopic := by
  let a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have ha : (a : EuclideanSpace ℝ (Fin 3)) ≠ 0 := ne_zero_of_mem_unit_sphere a
  have hcv : Continuous circleVector := Manifold.CircleSurgery.contMDiff_circleVector.continuous
  let γ : C(Circle, Z.carrier) := ⟨fun θ => T (a, θ),
    e.circleTube.isOpenEmbedding.continuous.comp (Continuous.prodMk_right _)⟩
  let δ : C(Circle, M.carrier) := ⟨fun θ => F (a, circleVector θ),
    e.sphereTube.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have h1 := hs γ δ (fun θ hc => ha (e.circleTube.mem_core_iff.1 hc)) fun θ => by
    show F (a, circleVector θ) = h (T (a, θ))
    rw [e.map_tube _ ha, retraction_coe, norm_eq_of_mem_sphere, one_smul]
  have h0 : (f.comp e.circleTube.coreMap).Homotopic (f.comp γ) :=
    ⟨⟨⟨fun p => f (T ((p.1 : ℝ) • (a : EuclideanSpace ℝ (Fin 3)), p.2)),
      f.continuous.comp (e.circleTube.isOpenEmbedding.continuous.comp (by fun_prop))⟩,
      fun θ => by simp [IsCircleTube.coreMap], fun θ => by simp [γ]⟩⟩
  have h2 : (g.comp δ).Homotopic (.const _ (g (F (a, 0)))) :=
    ⟨⟨⟨fun p => g (F (a, (1 - p.1 : ℝ) • circleVector p.2)),
      g.continuous.comp (e.sphereTube.isOpenEmbedding.continuous.comp (by fun_prop))⟩,
      fun θ => by simp [δ], fun θ => by simp⟩⟩
  exact ⟨_, (h0.trans h1).trans h2⟩

/-- **Maps extend over a surgery** on a circle which is null in `K`. -/
theorem exists_sameOnLoops (e : IsExchange Z M T F h)
    (hn : (f.comp e.circleTube.coreMap).Nullhomotopic) :
    ∃ g : C(M.carrier, K), SameOnLoops f g h (circleCore T) := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨f', hf, hf'⟩ := exists_homotopic_const_near e.circleTube.isOpenEmbedding f hk
  obtain ⟨ρ, hρ⟩ := e.exists_complementHomeomorph
  classical
  let g : M.carrier → K := fun y => if hy : y ∈ sphereCore F then k else f' (ρ.symm ⟨y, hy⟩)
  have hg : ∀ z ∉ circleCore T, g (h z) = f' z := fun z hz => by
    have hz' := e.apply_notMem hz
    rw [show g (h z) = f' (ρ.symm ⟨h z, hz'⟩) from dif_neg hz',
      show (⟨h z, hz'⟩ : ↥(sphereCore F)ᶜ) = ρ ⟨z, hz⟩ from Subtype.ext (hρ ⟨z, hz⟩).symm,
      ρ.symm_apply_apply]
  have hgF : ∀ q : SphereModel, ‖q.2‖ < 1 → g (F q) = k := fun q hq => by
    by_cases h0 : q.2 = 0
    · exact dif_pos (e.sphereTube.mem_core_iff.2 h0)
    · obtain ⟨a, ha, θ, rfl⟩ := exists_meridian_coords h0
      rw [← e.map_tube a ha θ, hg _ fun hc => ha (e.circleTube.mem_core_iff.1 hc)]
      exact hf' _ (by simpa [norm_smul, norm_circleVector] using hq.le)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ sphereCore F
    · obtain ⟨q, hq, rfl⟩ := hy
      have ho : F '' {q | ‖q.2‖ < 1} ∈ 𝓝 (F q) :=
        (e.sphereTube.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop)
          continuous_const)).mem_nhds ⟨q, by simp [show q.2 = 0 from hq], rfl⟩
      exact continuousAt_const.congr (Filter.eventually_of_mem ho fun _ ⟨q', hq', hy'⟩ =>
        hy' ▸ (hgF q' hq').symm)
    · obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
      rw [ContinuousAt, ← (e.isLocalDiffeomorphAt z hz).map_nhds_eq', Filter.tendsto_map'_iff,
        hg z hz]
      exact (f'.continuous.tendsto z).congr' (Filter.eventually_of_mem
        (e.circleTube.isClosed_core.isOpen_compl.mem_nhds hz) fun w hw => (hg w hw).symm)
  refine ⟨⟨g, hgc⟩, fun γ δ hγ hδ => (hf.comp (.refl γ)).trans ?_⟩
  rw [show f'.comp γ = (⟨g, hgc⟩ : C(M.carrier, K)).comp δ from ContinuousMap.ext fun θ =>
    ((congrArg g (hδ θ)).trans (hg _ (hγ θ))).symm]

/-- An exchange is continuous off the core. -/
theorem continuousOn_exchange (e : IsExchange Z M T F h) : ContinuousOn h (circleCore T)ᶜ :=
  fun z hz => (e.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt.continuousWithinAt

/-- A closed curve in a surgered manifold comes, up to homotopy, from one off the circle, and the
homotopy avoids what is apart from the new sphere. -/
theorem exists_homotopy_apply (e : IsExchange Z M T F h) {S : Set M.carrier} (hS : IsClosed S)
    (hd : ∀ q, F q ∉ S) {δ : C(Circle, M.carrier)} (hδ : ∀ θ, δ θ ∉ S) :
    ∃ (γ : C(Circle, Z.carrier)) (H : C(unitInterval × Circle, M.carrier)), (∀ p, H p ∉ S) ∧
      (∀ θ, H (0, θ) = δ θ) ∧ ∀ θ, γ θ ∉ circleCore T ∧ H (1, θ) = h (γ θ) := by
  have hF : IsOpenEmbedding fun q => (⟨F q, hd q⟩ : ↥Sᶜ) :=
    .of_comp _ hS.isOpen_compl.isOpenEmbedding_subtypeVal e.sphereTube.isOpenEmbedding
  obtain ⟨δ', ⟨H⟩, hδ'⟩ := exists_homotopic_off_sphere hF ⟨fun θ => ⟨δ θ, hδ θ⟩, by fun_prop⟩
  have hoff : ∀ θ, (δ' θ : M.carrier) ∉ sphereCore F := fun θ ⟨q, hq, he⟩ =>
    hδ' θ ⟨q, hq, Subtype.ext he⟩
  obtain ⟨ρ, hρ⟩ := e.exists_complementHomeomorph
  refine ⟨⟨fun θ => ρ.symm ⟨δ' θ, hoff θ⟩, by fun_prop⟩, ⟨fun p => H p, by fun_prop⟩,
    fun p => (H p).2, fun θ => congrArg Subtype.val (H.apply_zero θ),
    fun θ => ⟨(ρ.symm ⟨δ' θ, hoff θ⟩).2, ?_⟩⟩
  show (H (1, θ) : M.carrier) = h (ρ.symm ⟨δ' θ, hoff θ⟩)
  rw [← hρ, ρ.apply_symm_apply, H.apply_one]

variable {Z₁ : ClosedFour} {U : CircleModel → Z.carrier} {G : SphereModel → Z₁.carrier}
  {k : Z.carrier → Z₁.carrier} {f₁ : C(Z₁.carrier, K)}

/-- **Surgeries over `K` on disjoint circles commute.** -/
theorem exists_diamond_of_disjoint (e : IsExchange Z M T F h)
    (hs : SameOnLoops f g h (circleCore T)) (e₁ : IsExchange Z Z₁ U G k)
    (hs₁ : SameOnLoops f f₁ k (circleCore U)) (hTU : Disjoint (range T) (range U)) :
    ∃ D : FourOver K, IsLoopStep ⟨M, g⟩ D ∧ IsLoopStep ⟨Z₁, f₁⟩ D := by
  have hUT : ∀ p, U p ∉ circleCore T := fun p hp =>
    disjoint_left.1 hTU (image_subset_range _ _ hp) (mem_range_self p)
  have hTU' : ∀ p, T p ∉ circleCore U := fun p hp =>
    disjoint_left.1 hTU (mem_range_self p) (image_subset_range _ _ hp)
  have hV : IsCircleTube M (h ∘ U) := e₁.circleTube.comp
    (fun p => e.isLocalDiffeomorphAt _ (hUT p)) (fun p => e.preservesAt _ (hUT p))
    (e.injOn.mono (range_subset_iff.2 hUT))
  obtain ⟨W, G₂, k₂, e₂⟩ := hV.exists_surgery
  obtain ⟨w, hw⟩ := nullhomotopic_core e₁ hs₁
  obtain ⟨d, hd⟩ := exists_sameOnLoops (f := g) e₂ ⟨w, (hs e₁.circleTube.coreMap
    e₂.circleTube.coreMap (fun θ => hUT _) fun θ => rfl).symm.trans hw⟩
  obtain ⟨h₁, e₃, -, hcomm⟩ := e.exists_comm e₁ e₂ hTU
  refine ⟨⟨W, d⟩, ⟨_, _, _, e₂, hd⟩, _, _, _, e₃, fun γ δ hγ hδ => ?_⟩
  obtain ⟨γ₀, H, hH, hH0, hH1⟩ := exists_homotopy_apply e₁ e₃.circleTube.isClosed_core
    (fun q ⟨p, _, hp⟩ => e₁.disjoint_range_image hTU.symm p ⟨q, hp.symm⟩) hγ
  have h0T : ∀ θ, γ₀ θ ∉ circleCore T := fun θ ⟨p, hp, hpe⟩ =>
    hH (1, θ) ⟨p, hp, ((hH1 θ).2.trans (congrArg k hpe.symm)).symm⟩
  -- the curve and its image over the four manifolds
  let γ₁ : C(Circle, Z₁.carrier) := ⟨fun θ => H (1, θ), by fun_prop⟩
  let β : C(Circle, M.carrier) := ⟨fun θ => h (γ₀ θ),
    (continuousOn_exchange e).comp_continuous γ₀.continuous h0T⟩
  have hβ : ∀ θ, β θ ∉ circleCore (h ∘ U) := fun θ => e.apply_notMem_comp hTU (h0T θ) (hH1 θ).1
  let δ₁ : C(Circle, W.carrier) := ⟨fun θ => h₁ (H (1, θ)),
    (continuousOn_exchange e₃).comp_continuous (by fun_prop) fun θ => hH _⟩
  have a1 : (f₁.comp γ).Homotopic (f₁.comp γ₁) := ⟨⟨f₁.comp H, fun θ => congrArg f₁ (hH0 θ),
    fun θ => rfl⟩⟩
  have a2 := hs₁ γ₀ γ₁ (fun θ => (hH1 θ).1) fun θ => (hH1 θ).2
  have a3 := hs γ₀ β h0T fun θ => rfl
  have a4 := hd β δ₁ hβ fun θ => (congrArg h₁ (hH1 θ).2).trans (hcomm _ (h0T θ) (hH1 θ).1)
  have a5 : (d.comp δ).Homotopic (d.comp δ₁) := ⟨⟨⟨fun p => d (h₁ (H p)), d.continuous.comp
    ((continuousOn_exchange e₃).comp_continuous H.continuous hH)⟩, fun θ => by
      show d (h₁ (H (0, θ))) = d (δ θ)
      rw [hH0, hδ], fun θ => rfl⟩⟩
  exact (a1.trans a2.symm).trans ((a3.trans a4).trans a5.symm)

/-- The core of a circle tube is moved to any parallel by an ambient isotopy. -/
theorem exists_isotopy_parallel (hU : IsCircleTube Z U) (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier, IsAmbientIsotopy Z univ Φ ∧
      ∀ θ, Φ 1 (U (0, θ)) = U (a, θ) := by
  have hs : ∀ t : ℝ, ContMDiff (𝓡 1) ((𝓡 3).prod (𝓡 1)) ∞ fun θ : Circle => (t • a, θ) :=
    fun t => contMDiff_const.prodMk contMDiff_id
  obtain ⟨Φ, σ, hΦ, -, hσ0, hσ1, -, h⟩ := exists_ambientIsotopy_of_family (Z := Z) (I' := 𝓡 1)
    (X := Circle) (F := fun p => U (p.1 • a, p.2)) isOpen_univ
    (hU.isLocalDiffeomorph.contMDiff.comp
      ((contMDiff_fst.smul contMDiff_const).prodMk contMDiff_snd)).contMDiffOn
    isCompact_univ (subset_univ _) (fun t _ x _ y _ hxy => (Prod.ext_iff.1 (hU.injective hxy)).2)
    (fun t _ θ _ => by
      have hd := (hs t).mdifferentiableAt (x := θ) (by simp)
      rw [show (fun x => U (t • a, x)) = U ∘ fun θ => (t • a, θ) from rfl, mfderiv_comp θ
        (hU.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)) hd]
      refine ((hU.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
      have h1 := mdifferentiableAt_snd.hasMFDerivAt.comp θ hd.hasMFDerivAt
      have h2 := h1.mfderiv.symm.trans (mfderiv_id (I := 𝓡 1) (x := θ))
      exact LeftInverse.injective fun v => DFunLike.congr_fun h2 v)
    isOpen_univ fun _ _ _ _ => trivial
  refine ⟨Φ, hΦ, fun θ => ?_⟩
  simpa [hσ1] using h 1 θ trivial

/-- Some parallel of a circle tube misses a circle. -/
theorem exists_parallel_notMem (hT : IsCircleTube Z T) (hU : IsCircleTube Z U) :
    ∃ a, ∀ θ, U (a, θ) ∉ circleCore T := by
  have hc : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ fun θ : Circle => T (0, θ) :=
    hT.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hψ : ∀ p, ContMDiffAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ (invFun U) (U p) := fun p =>
    (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := invFun U) (hU.isLocalDiffeomorph p)
      ((Diffeomorph.refl ((𝓡 3).prod (𝓡 1)) CircleModel ∞).isLocalDiffeomorph p)
      (Filter.Eventually.of_forall (leftInverse_invFun hU.injective))).contMDiffAt
  obtain ⟨a, ha⟩ := (Manifold.dense_compl_image_of_contMDiffOn (I := 𝓡 1) (M := Circle)
    (s := (fun θ : Circle => T (0, θ)) ⁻¹' range U) (f := fun θ => (invFun U (T (0, θ))).1)
    (hU.isOpen_range.preimage hc.continuous) (fun θ ⟨p, hp⟩ => by
      have h := hψ p
      rw [hp] at h
      have h' : ContMDiffAt (𝓡 1) (𝓡 3) ∞ (fun θ => (invFun U (T (0, θ))).1) θ :=
        contMDiffAt_fst.comp θ (h.comp θ hc.contMDiffAt)
      exact (h'.of_le (by simp)).contMDiffWithinAt) (by simp)).nonempty
  refine ⟨a, fun θ ⟨⟨b, θ'⟩, hb, he⟩ => ha ⟨θ', ?_, ?_⟩⟩
  · exact ⟨(a, θ), by rw [← he, show b = 0 from hb]⟩
  · show (invFun U (T (0, θ'))).1 = a
    rw [← show b = 0 from hb, he, leftInverse_invFun hU.injective]

/-- Circle tubes with disjoint cores have thinner ones with disjoint ranges. -/
theorem exists_thin_disjoint_range (hT : IsCircleTube Z T) (hU : IsCircleTube Z U)
    (hd : Disjoint (circleCore T) (circleCore U)) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ Disjoint (range (thinCircle r T)) (range (thinCircle s U)) := by
  obtain ⟨r, hr, hr0⟩ := ((TopManifold.SphereSurgery.exists_radius
    (hU.isClosed_core.isOpen_compl.preimage hT.isOpenEmbedding.continuous) fun θ =>
      disjoint_left.1 hd ⟨_, rfl, rfl⟩).and self_mem_nhdsWithin).exists
  have hC : IsCompact (T '' (closedBall 0 r ×ˢ univ)) :=
    ((isCompact_closedBall _ _).prod isCompact_univ).image hT.isOpenEmbedding.continuous
  obtain ⟨s, hs, hs0⟩ := ((TopManifold.SphereSurgery.exists_radius
    (hC.isClosed.isOpen_compl.preimage hU.isOpenEmbedding.continuous) fun θ ⟨p, hp, he⟩ =>
      hr p.1 (mem_closedBall_zero_iff.1 hp.1) p.2 ⟨_, rfl, he.symm⟩).and self_mem_nhdsWithin).exists
  refine ⟨r, s, hr0, hs0, disjoint_left.2 ?_⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact hs _ (norm_squash_lt hs0 q.1).le q.2 ⟨(squash r p.1, p.2),
    ⟨mem_closedBall_zero_iff.2 (norm_squash_lt hr0 p.1).le, trivial⟩, hq.symm⟩

/-- **The diamond**: two surgeries on circles of one four-manifold over `K` have a common further
surgery. -/
theorem IsLoopStep.exists_diamond {A B C : FourOver K} (hB : IsLoopStep A B)
    (hC : IsLoopStep A C) : ∃ D, IsLoopStep B D ∧ IsLoopStep C D := by
  obtain ⟨T, F, h, e, hs⟩ := hB
  obtain ⟨U, G, k, e₁, hs₁⟩ := hC
  obtain ⟨a, ha⟩ := exists_parallel_notMem e.circleTube e₁.circleTube
  obtain ⟨Φ, hΦ, hΦa⟩ := exists_isotopy_parallel e₁.circleTube a
  have e₂ := e₁.map_source (Φ 1) (hΦ.preserves 1)
  have hd : Disjoint (circleCore T) (circleCore (Φ 1 ∘ U)) := disjoint_right.2 (by
    rintro _ ⟨⟨b, θ⟩, rfl : b = 0, rfl⟩
    show Φ 1 (U (0, θ)) ∉ _
    rw [hΦa]
    exact ha θ)
  obtain ⟨r, s, hr, hs0, hrs⟩ := exists_thin_disjoint_range e.circleTube e₂.circleTube hd
  refine exists_diamond_of_disjoint (e.thin hr) (by rwa [circleCore_thinCircle T hr])
    (e₂.thin hs0) ?_ hrs
  rw [circleCore_thinCircle _ hs0]
  intro γ δ hγ hδ
  let γ' : C(Circle, A.space.carrier) := ⟨fun θ => (Φ 1).symm (γ θ), by fun_prop⟩
  have h1 := hs₁ γ' δ (fun θ ⟨p, hp, hpe⟩ => hγ θ ⟨p, hp, by
    show Φ 1 (U p) = γ θ
    rw [hpe]
    exact (Φ 1).apply_symm_apply _⟩) hδ
  have h2 := ((hΦ.homotopic_id 1).comp (.refl γ')).symm
  rw [ContinuousMap.id_comp, show ContinuousMap.comp (⟨Φ 1, (Φ 1).continuous⟩ :
    C(A.space.carrier, A.space.carrier)) γ' = γ from ContinuousMap.ext fun θ =>
      (Φ 1).apply_symm_apply _] at h2
  exact ((ContinuousMap.Homotopic.refl A.map).comp h2.symm).trans h1

end FurtherTheorems.StableTheory

end
