/-
Coordinate patches of the surface of a filling inside a handle chart.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Value
import Canon.Lemmas.Lasagna.TwoHandle.Moves
import Canon.Lemmas.Lasagna.Transport.Pushforward

/-!
# Patches of surfaces in handle charts

Away from the balls the surface of a filling without boundary link is, inside the chart of a
handle, covered by injectively immersed open sets of the plane.  In such a patch `f` transversality
to the disc `w = const` says that the differential of the first coordinate of `f` is surjective.

## Main definitions

* `Lasagna.HandleChart.handlePart`: the points of a handle domain whose image lies in a set.
* `Lasagna.HandleChart.TransverseAt`: transversality to one disc `w = const` of one handle.
* `Lasagna.HandleChart.IsPatch`: patches.

## Main results

* `Lasagna.HandleChart.exists_isPatch`: patches exist about every point off the balls.
* `Lasagna.HandleChart.IsPatch.span_sup_eq_top_iff`: transversality read in a patch.
* `Lasagna.HandleChart.IsPatch.map`: patches of a moved surface.
* `Lasagna.HandleChart.isTransverse_shift_iff`: transversality to moved cocores.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

namespace Surface

variable [T2Space W]

/-- The two vectors of a positive basis of a surface have the same foot. -/
theorem proj_eq_of_mem_frames (S : Surface (𝓡∂ 4) W)
    {q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W} (hq : q ∈ S.frames) :
    q.2.proj = q.1.proj := by
  obtain ⟨T, _, _, _, _, _, oT, j, ν, -, -, -, -, -, -, -, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  rfl

/-- At every point of a surface there is a positive basis of it. -/
theorem exists_mem_frames (S : Surface (𝓡∂ 4) W) {x : W} (hx : x ∈ S.carrier) :
    ∃ q ∈ S.frames, q.1.proj = x := by
  obtain ⟨T, _, _, _, _, _, oT, j, ν, -, -, -, -, -, -, hc, -, hf, -⟩ := S.exists_parametrization'
  rw [hc] at hx
  obtain ⟨s, rfl⟩ := hx
  let b₁ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    (b₁ : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oT.toFun s))
  rw [hf]
  exact ⟨_, ⟨s, b, Module.Basis.orientation_adjustToOrientation _ _, rfl⟩, rfl⟩

/-- The carrier of a surface is compact. -/
theorem isCompact_carrier' (S : Surface (𝓡∂ 4) W) : IsCompact S.carrier := by
  obtain ⟨T, _, _, _, _, _, oT, j, ν, hj, -, -, -, -, -, hc, -, -, -⟩ := S.exists_parametrization'
  rw [hc]
  exact isCompact_range hj.continuous

end Surface

/-- The span of the values of a composite of linear maps. -/
theorem span_range_apply_apply {E F V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup V] [Module ℝ V] (D : E →ₗ[ℝ] F) (A : V →ₗ[ℝ] E) :
    Submodule.span ℝ (range fun v => D (A v)) = (LinearMap.range A).map D := by
  rw [← LinearMap.range_comp, show (range fun v => D (A v)) = (LinearMap.range (D.comp A) : Set F)
    from (LinearMap.coe_range (D.comp A)).symm, Submodule.span_eq]

namespace HandleChart

variable {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} (H : HandleChart o g η T)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The domain of a handle chart is open. -/
theorem isOpen_domain : IsOpen handleDomain :=
  isOpen_ball.prod isOpen_ball

/-- A handle chart is injective on its domain. -/
theorem injOn_apply (i : Fin m) : InjOn (H i) handleDomain := fun x hx y hy e =>
  (H.injective' i i x hx y hy e).2

/-- A handle chart is smooth on its domain. -/
theorem contMDiffOn_apply (i : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (H i) handleDomain := fun x hx =>
  (H.isLocalDiffeomorphAt' i x hx).contMDiffAt.contMDiffWithinAt

/-- A handle chart maps open sets to open sets. -/
theorem isOpen_image (i : Fin m) {S : Set (ℂ × ℂ)} (hS : IsOpen S) (hSd : S ⊆ handleDomain) :
    IsOpen (H i '' S) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt hS fun x hx =>
    H.isLocalDiffeomorphAt' i x (hSd hx)

/-- The differential of a handle chart is bijective. -/
theorem bijective_mfderiv (i : Fin m) {x : ℂ × ℂ} (hx : x ∈ handleDomain) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) x) := by
  rw [← (H.isLocalDiffeomorphAt' i x hx).mfderivToContinuousLinearEquiv_coe (by simp)]
  exact ((H.isLocalDiffeomorphAt' i x hx).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The points of the domain of the `i`-th chart which lie over the set `C`. -/
def handlePart (i : Fin m) (C : Set W) : Set (ℂ × ℂ) :=
  {x | x ∈ handleDomain ∧ H i x ∈ C}

/-- A surface with positive bases `P` is transverse to the disc `w = const` of the `i`-th
handle: at every common point the two planes span the tangent space. -/
def TransverseAt (i : Fin m) (w : ℂ)
    (P : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)) : Prop :=
  ∀ p ∈ P, ∀ z : ℂ, ‖z‖ < 1 → p.1.proj = H i (w, z) →
    Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4))) ⊔
      Submodule.span ℝ (range fun v : ℂ =>
        ((H.push i (w, z) (0, v)).snd : EuclideanSpace ℝ (Fin 4))) = ⊤

/-- Transversality to moved cocores is transversality to the discs over their positions. -/
theorem isTransverse_shift_iff (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (hA : ∀ i w, 1 ≤ ‖w‖ → A i w = w) {ι : Type} {B : ι → Set W}
    {P : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)} :
    (H.shift A hA).IsTransverse B P ↔
      (∀ j i, ∀ z : ℂ, ‖z‖ < 1 → H i (A i 0, z) ∉ B j) ∧
        ∀ i, H.TransverseAt i (A i 0) P := by
  have hmem : ∀ i (z : ℂ), ‖z‖ < 1 → ((A i 0, z) : ℂ × ℂ) ∈ handleDomain := fun i z hz =>
    ⟨mem_ball_zero_iff.2 ((norm_apply_lt_one (A i) (hA i) (by simp)).trans one_lt_two),
      mem_ball_zero_iff.2 hz⟩
  have hcoc : (H.shift A hA).cocores =
      ⋃ i, (fun z : ℂ => H i (A i 0, z)) '' ball 0 1 := rfl
  have hpush : ∀ i (z : ℂ), ‖z‖ < 1 → ∀ v : ℂ,
      ((((H.shift A hA).push i (0, z) (0, v)).snd : EuclideanSpace ℝ (Fin 4))) =
        (H.push i (A i 0, z) (0, v)).snd := fun i z hz v => by
    have hA' : ContDiff ℝ ∞ (A i) := contMDiff_iff_contDiff.1 (A i).contMDiff
    let P : ℂ × ℂ → ℂ × ℂ := fun q => (A i q.1, q.2)
    have hP : HasFDerivAt P ((fderiv ℝ (A i) 0).prodMap (ContinuousLinearMap.id ℝ ℂ)) (0, z) :=
      HasFDerivAt.prodMap (p := ((0 : ℂ), z)) ((hA'.differentiable (by simp) 0).hasFDerivAt)
        (hasFDerivAt_id z)
    show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ P) (0, z) (0, v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (A i 0, z) (0, v)
    rw [mfderiv_comp ((0 : ℂ), z)
      ((H.isLocalDiffeomorphAt' i (P (0, z)) (hmem i z hz)).mdifferentiableAt (by simp))
      hP.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hP.fderiv]
    show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (A i 0, z)
      (((fderiv ℝ (A i) 0).prodMap (ContinuousLinearMap.id ℝ ℂ)) ((0 : ℂ), v)) = _
    rw [show ((fderiv ℝ (A i) 0).prodMap (ContinuousLinearMap.id ℝ ℂ)) ((0 : ℂ), v) = (0, v) by
      simp]
  unfold IsTransverse TransverseAt
  rw [hcoc]
  refine and_congr ?_ ⟨fun h i p hp z hz e => ?_, fun h p hp i z hz e => ?_⟩
  · refine ⟨fun h j i z hz hm => (Set.disjoint_left.1 (h j) hm)
      (mem_iUnion.2 ⟨i, z, mem_ball_zero_iff.2 hz, rfl⟩), fun h j => Set.disjoint_left.2 ?_⟩
    rintro _ hm hc
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hc
    exact h j i z (mem_ball_zero_iff.1 hz) hm
  · have := h p hp i z hz e
    simpa only [hpush i z hz] using this
  · have := h i p hp z hz e
    simpa only [hpush i z hz] using this

variable [T2Space W]

/-- A patch of the surface `S` in the `i`-th chart: an injective immersion `f` of an open set of
the plane whose image is open in the part of the surface in the handle, such that the positive bases span the
image of its differential. -/
structure IsPatch (i : Fin m) (S : Surface (𝓡∂ 4) W) (O : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℂ × ℂ) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen O
  /-- The patch is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ f O
  /-- The patch is injective. -/
  injOn : InjOn f O
  /-- The patch is an immersion. -/
  injective_fderiv : ∀ p ∈ O, Injective (fderiv ℝ f p)
  /-- The patch lies in the domain. -/
  mapsTo : MapsTo f O handleDomain
  /-- Open sets of parameters go to open sets of that part. -/
  exists_open : ∀ O' ⊆ O, IsOpen O' →
    ∃ Ω : Set (ℂ × ℂ), IsOpen Ω ∧ f '' O' = Ω ∩ H.handlePart i S.carrier
  /-- The planes of the surface are the images of the differential. -/
  span_eq : ∀ q ∈ S.frames, ∀ p ∈ O, q.1.proj = H i (f p) →
    Submodule.span ℝ ({q.1.snd, q.2.snd} : Set (EuclideanSpace ℝ (Fin 4))) =
      Submodule.span ℝ (range fun v : ℝ × ℝ =>
        ((H.push i (f p) (fderiv ℝ f p v)).snd : EuclideanSpace ℝ (Fin 4)))

variable {H} {i : Fin m} {S S' : Surface (𝓡∂ 4) W} {O : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℂ × ℂ}

/-- The points of a patch lie on the surface. -/
theorem IsPatch.apply_mem (h : H.IsPatch i S O f) {p : ℝ × ℝ} (hp : p ∈ O) :
    H i (f p) ∈ S.carrier := by
  obtain ⟨Ω, -, e⟩ := h.exists_open O subset_rfl h.isOpen
  exact (e.subset ⟨p, hp, rfl⟩).2.2

/-- A patch may be restricted to an open subset. -/
theorem IsPatch.mono (h : H.IsPatch i S O f) {O' : Set (ℝ × ℝ)} (hO' : IsOpen O') (hs : O' ⊆ O) :
    H.IsPatch i S O' f where
  isOpen := hO'
  contDiffOn := h.contDiffOn.mono hs
  injOn := h.injOn.mono hs
  injective_fderiv p hp := h.injective_fderiv p (hs hp)
  mapsTo := h.mapsTo.mono_left hs
  exists_open O'' hs' := h.exists_open O'' (hs'.trans hs)
  span_eq q hq p hp := h.span_eq q hq p (hs hp)

/-- In a patch the surface is transverse to the disc `w = const` at a point exactly if the first
coordinate of the patch has surjective differential there. -/
theorem IsPatch.span_sup_eq_top_iff (h : H.IsPatch i S O f)
    {q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W} (hq : q ∈ S.frames) {p : ℝ × ℝ}
    (hp : p ∈ O) (e : q.1.proj = H i (f p)) :
    Submodule.span ℝ ({q.1.snd, q.2.snd} : Set (EuclideanSpace ℝ (Fin 4))) ⊔
        Submodule.span ℝ (range fun v : ℂ =>
          ((H.push i (f p) (0, v)).snd : EuclideanSpace ℝ (Fin 4))) = ⊤ ↔
      Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1 := by
  let D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (f p)
  have hD : Bijective D := H.bijective_mfderiv i (h.mapsTo hp)
  rw [h.span_eq q hq p hp e]
  change Submodule.span ℝ (range fun v => (D : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      ((fderiv ℝ f p : ℝ × ℝ →ₗ[ℝ] ℂ × ℂ) v)) ⊔
    Submodule.span ℝ (range fun v => (D : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (LinearMap.inr ℝ ℂ ℂ v)) = ⊤ ↔ _
  rw [span_range_apply_apply, span_range_apply_apply, ← Submodule.map_sup]
  have htop : ∀ V : Submodule ℝ (ℂ × ℂ),
      V.map (D : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = ⊤ ↔ V = ⊤ := fun V => by
    refine ⟨fun hV => Submodule.eq_top_iff'.2 fun x => ?_, fun hV => ?_⟩
    · obtain ⟨y, hy, hxy⟩ : D x ∈ V.map (D : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
        hV ▸ Submodule.mem_top
      exact hD.1 hxy ▸ hy
    · rw [hV, Submodule.map_top]
      exact LinearMap.range_eq_top.2 hD.2
  rw [htop, Submodule.eq_top_iff']
  refine ⟨fun hV w => ?_, fun hs x => ?_⟩
  · obtain ⟨a, ⟨v, rfl⟩, b, ⟨u, rfl⟩, hab⟩ := Submodule.mem_sup.1 (hV (w, 0))
    exact ⟨v, by simpa using congrArg Prod.fst hab⟩
  · obtain ⟨v, hv⟩ := hs x.1
    refine Submodule.mem_sup.2 ⟨_, LinearMap.mem_range_self _ v, _,
      LinearMap.mem_range_self _ (x.2 - (fderiv ℝ f p v).2), ?_⟩
    refine Prod.ext ?_ ?_
    · simpa using hv
    · simp

/-- **Patches exist**: about every point of the surface of a filling with no
boundary link which is off the balls. -/
theorem exists_isPatch {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) {x : ℂ × ℂ} (hx : x ∈ handleDomain)
    (hc : H i x ∈ F.surface.carrier) (hball : ∀ j, H i x ∉ (F.ball j).image) :
    ∃ O f, H.IsPatch i F.surface O f ∧ x ∈ f '' O := by
  obtain ⟨S₀, _, _, _, _, _, oS, j, ν, hj, hinj, hdj, -, -, -, hcar, hbdy, hfr, -⟩ :=
    F.surface.exists_parametrization'
  have hemb : Topology.IsEmbedding j := (hj.continuous.isClosedEmbedding hinj).isEmbedding
  obtain ⟨s₀, hs₀⟩ := hcar.subset hc
  have hint : (𝓡∂ 2).IsInteriorPoint s₀ := by
    by_contra hn
    have hb : H i x ∈ F.surface.boundary := by
      rw [hbdy, ← hs₀]
      exact mem_image_of_mem j
        (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint s₀).2 hn)
    rw [F.boundary_eq'] at hb
    rcases hb with hb | hb
    · simp [OrientedFramedLink.empty, OrientedFramedLink.carrier] at hb
    · obtain ⟨k, p, -, hp⟩ := mem_iUnion.1 hb
      exact hball k (hp ▸ mem_image_of_mem _ (sphere_subset_closedBall p.2))
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let φ := extChartAt (𝓡∂ 2) s₀
  have hI : interior φ.target ⊆ interior (range (𝓡∂ 2)) :=
    interior_mono (extChartAt_target_subset_range s₀)
  let κ : ℝ × ℝ → S₀ := fun p => φ.symm (e p)
  let inv : W → ℂ × ℂ := invFunOn (H i) handleDomain
  let O : Set (ℝ × ℝ) := {p | e p ∈ interior φ.target ∧ j (κ p) ∈ H i '' handleDomain}
  let f : ℝ × ℝ → ℂ × ℂ := fun p => inv (j (κ p))
  have hTo : IsOpen (e ⁻¹' interior φ.target) := isOpen_interior.preimage e.continuous
  have hκ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ κ (e ⁻¹' interior φ.target) :=
    (contMDiffOn_extChartAt_symm s₀).comp e.contDiff.contMDiff.contMDiffOn
      fun p hp => (interior_subset (hp : e p ∈ interior φ.target) : e p ∈ φ.target)
  have hO : IsOpen O := (hj.continuous.comp_continuousOn hκ.continuousOn).isOpen_inter_preimage
    hTo (H.isOpen_image i isOpen_domain subset_rfl)
  have hfd : ∀ p ∈ O, f p ∈ handleDomain ∧ H i (f p) = j (κ p) := fun p hp =>
    invFunOn_pos hp.2
  have hinvs : ∀ y ∈ H i '' handleDomain, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ inv y := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_domain (H.injOn_apply i) hz
      (H.isLocalDiffeomorphAt' i z hz)).contMDiffAt
  have hfs : ∀ p ∈ O, ContDiffAt ℝ ∞ f p := fun p hp =>
    contMDiffAt_iff_contDiffAt.1 ((hinvs _ hp.2).comp p
      ((hj.contMDiffAt).comp p (hκ.contMDiffAt (hTo.mem_nhds hp.1))))
  have hchain : ∀ p ∈ O, ∀ v : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (f p) (fderiv ℝ f p v) =
        mfderiv (𝓡∂ 2) (𝓡∂ 4) j (κ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) κ p v) := fun p hp v => by
    have he : (H i ∘ f) =ᶠ[nhds p] (j ∘ κ) :=
      Filter.eventually_of_mem (hO.mem_nhds hp) fun p' hp' => (hfd p' hp').2
    have h1 := mfderiv_comp_apply p
      ((H.isLocalDiffeomorphAt' i _ (hfd p hp).1).mdifferentiableAt (by simp))
      ((hfs p hp).differentiableAt (by simp)).mdifferentiableAt v
    have h2 := mfderiv_comp_apply p (hj.mdifferentiableAt (by simp))
      ((hκ.contMDiffAt (hTo.mem_nhds hp.1)).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h1
    exact h1.symm.trans ((DFunLike.congr_fun he.mfderiv_eq v).trans h2)
  have hκd : ∀ p ∈ O, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) κ p) := fun p hp => by
    have ht : e p ∈ φ.target := interior_subset hp.1
    have hr : range (𝓡∂ 2) ∈ nhds (e p) := mem_interior_iff_mem_nhds.1 (hI hp.1)
    obtain ⟨M, hM⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡∂ 2) (x := s₀) ht
    rw [mfderivWithin_of_mem_nhds hr] at hM
    have h2 : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) κ p v = M (e v) := fun v => by
      show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (φ.symm ∘ e) p v = _
      rw [mfderiv_comp_apply p (((contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (n := ∞) s₀).contMDiffAt
          (mem_interior_iff_mem_nhds.1 hp.1)).mdifferentiableAt (by simp))
        e.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, e.fderiv, ← hM]
      rfl
    have : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) κ p) = ⇑M ∘ ⇑e := funext h2
    rw [this]
    exact M.bijective.comp e.bijective
  have hκinj : ∀ p ∈ O, ∀ p' ∈ O, κ p = κ p' → p = p' := fun p hp p' hp' h =>
    e.injective (φ.symm.injOn (interior_subset hp.1) (interior_subset hp'.1) h)
  have hκs : ∀ p ∈ O, κ p ∈ φ.source ∧ φ (κ p) = e p := fun p hp =>
    ⟨φ.map_target (interior_subset hp.1), φ.right_inv (interior_subset hp.1)⟩
  refine ⟨O, f, ⟨hO, fun p hp => (hfs p hp).contDiffWithinAt, fun p hp p' hp' h => ?_,
    fun p hp => ?_, fun p hp => (hfd p hp).1, fun O' hs hO' => ?_, fun q hq p hp hqe => ?_⟩, ?_⟩
  · exact hκinj p hp p' hp' (hinj (by rw [← (hfd p hp).2, h, (hfd p' hp').2]))
  · intro v v' h
    have := congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (f p)) h
    rw [hchain p hp, hchain p hp] at this
    exact (hκd p hp).1 (hdj _ this)
  · have hU : IsOpen (φ.source ∩ φ ⁻¹' (e '' O')) :=
      (continuousOn_extChartAt s₀).isOpen_inter_preimage (isOpen_extChartAt_source s₀)
        (e.toHomeomorph.isOpenMap _ hO')
    obtain ⟨G, hG, hGU⟩ := hemb.isInducing.isOpen_iff.1 hU
    refine ⟨handleDomain ∩ H i ⁻¹' G,
      (H.contMDiffOn_apply i).continuousOn.isOpen_inter_preimage isOpen_domain hG,
      Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := hfd p (hs hp)
      have hk : κ p ∈ φ.source ∩ φ ⁻¹' (e '' O') :=
        ⟨(hκs p (hs hp)).1, p, hp, ((hκs p (hs hp)).2).symm⟩
      rw [← hGU] at hk
      exact ⟨⟨h1, show H i (f p) ∈ G by rw [h2]; exact hk⟩, h1,
        by rw [hcar, h2]; exact mem_range_self _⟩
    · rintro y ⟨⟨hy, hyG⟩, -, hyc⟩
      obtain ⟨s, hs'⟩ := hcar.subset hyc
      have hsU : s ∈ φ.source ∩ φ ⁻¹' (e '' O') := by
        rw [← hGU, mem_preimage, hs']
        exact hyG
      obtain ⟨hsrc, p, hp, hpe⟩ := hsU
      have hκp : κ p = s := by
        show φ.symm (e p) = s
        rw [hpe]
        exact φ.left_inv hsrc
      exact ⟨p, hp, H.injOn_apply i (hfd p (hs hp)).1 hy
        (by rw [(hfd p (hs hp)).2, hκp, hs'])⟩
  · rw [hfr] at hq
    obtain ⟨s, b, -, rfl⟩ := hq
    have hs : s = κ p := hinj (hqe.trans (hfd p hp).2)
    subst hs
    let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv (𝓡∂ 2) (𝓡∂ 4) j (κ p)).toLinearMap
    have h1 : Submodule.span ℝ ({D (b 0), D (b 1)} : Set (EuclideanSpace ℝ (Fin 4))) =
        LinearMap.range D := by
      let b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
      show Submodule.span ℝ ({D (b' 0), D (b' 1)} : Set (EuclideanSpace ℝ (Fin 4))) = _
      rw [LinearMap.range_eq_map, ← b'.span_eq, Submodule.map_span, ← range_comp]
      congr 1
      ext y
      simp [Fin.exists_fin_two, eq_comm]
    refine h1.trans ?_
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, rfl⟩
      obtain ⟨v, hv⟩ := (hκd p hp).2 w
      refine Submodule.subset_span ⟨v, ?_⟩
      exact (hchain p hp v).trans (congrArg D hv)
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, (hchain p hp v).symm⟩
  · obtain ⟨p, hp⟩ : ∃ p, e p = φ s₀ := ⟨e.symm (φ s₀), e.apply_symm_apply _⟩
    have hκp : κ p = s₀ := by
      show φ.symm (e p) = s₀
      rw [hp]
      exact φ.left_inv (mem_extChartAt_source s₀)
    have hpO : p ∈ O := ⟨by rw [hp]; exact (𝓡∂ 2).isInteriorPoint_iff.1 hint,
      by rw [hκp, hs₀]; exact mem_image_of_mem _ hx⟩
    exact ⟨p, hpO, H.injOn_apply i (hfd p hpO).1 hx (by rw [(hfd p hpO).2, hκp, hs₀])⟩

/-- A diffeomorphism of `W` which reads in the chart as a stage of a family supported in the
domain carries patches to patches. -/
theorem IsPatch.map (h : H.IsPatch i S O f) {Θ : ℝ → ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hΘ : Manifold.IsSupportedFamily U Θ) (hU : U ⊆ handleDomain) (t : ℝ)
    {φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hφ : ∀ x ∈ handleDomain, φ (H i x) = H i (Θ t x))
    (hdφ : ∀ x ∈ handleDomain, ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push i x v) =
      H.push i (Θ t x) (fderiv ℝ (Θ t) x v))
    (hc : φ '' S.carrier = S'.carrier)
    (hf : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' S.frames =
      S'.frames) :
    H.IsPatch i S' O (Θ t ∘ f) := by
  have hm : ∀ x, Θ t x ∈ handleDomain ↔ x ∈ handleDomain := (hΘ.mono hU).mem_iff t
  have hd : ∀ p ∈ O, fderiv ℝ (Θ t ∘ f) p = (fderiv ℝ (Θ t) (f p)).comp (fderiv ℝ f p) :=
    fun p hp => fderiv_comp p ((hΘ.contDiff t).differentiable (by simp) _)
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨h.isOpen, (hΘ.contDiff t).comp_contDiffOn h.contDiffOn,
    (hΘ.bijective t).1.comp_injOn h.injOn, fun p hp => ?_, fun p hp => (hm _).2 (h.mapsTo hp),
    fun O' hs hO' => ?_, ?_⟩
  · rw [hd p hp]
    exact (hΘ.bijective_fderiv t _).1.comp (h.injective_fderiv p hp)
  · obtain ⟨Ω, hΩ, e⟩ := h.exists_open O' hs hO'
    refine ⟨Θ' t ⁻¹' Ω, hΩ.preimage (hΘ'.contDiff t).continuous, ?_⟩
    rw [image_comp, e]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, ⟨hyΩ, hyd, hyc⟩, rfl⟩
      refine ⟨?_, (hm y).2 hyd, ?_⟩
      · rw [mem_preimage, (hinv t y).1]
        exact hyΩ
      · rw [← hc, ← hφ y hyd]
        exact mem_image_of_mem _ hyc
    · rintro y ⟨hyΩ, hyd, hyc⟩
      have e' : Θ t (Θ' t y) = y := (hinv t y).2
      have hy' : Θ' t y ∈ handleDomain := (hm _).1 (by rw [e']; exact hyd)
      refine ⟨Θ' t y, ⟨hyΩ, hy', ?_⟩, e'⟩
      rw [← hc, ← e', ← hφ _ hy'] at hyc
      obtain ⟨z, hz, hze⟩ := hyc
      exact φ.injective hze ▸ hz
  · intro q hq p hp hqe
    rw [← hf] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    have hpr := S.proj_eq_of_mem_frames hq₀
    obtain ⟨⟨x, v₁⟩, ⟨x', v₂⟩⟩ := q₀
    cases (hpr : x' = x)
    have hx : x = H i (f p) := φ.injective (hqe.trans (hφ _ (h.mapsTo hp)).symm)
    have hspan := h.span_eq _ hq₀ p hp hx
    subst hx
    let D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) φ (H i (f p))).toLinearMap
    let w₁ : EuclideanSpace ℝ (Fin 4) := v₁
    let w₂ : EuclideanSpace ℝ (Fin 4) := v₂
    have hspan' : Submodule.span ℝ ({w₁, w₂} : Set (EuclideanSpace ℝ (Fin 4))) =
        Submodule.span ℝ (range fun v : ℝ × ℝ =>
          ((H.push i (f p) (fderiv ℝ f p v)).snd : EuclideanSpace ℝ (Fin 4))) := hspan
    show Submodule.span ℝ ({D w₁, D w₂} : Set (EuclideanSpace ℝ (Fin 4))) = _
    rw [← image_pair, ← Submodule.map_span, hspan', Submodule.map_span]
    refine congrArg _ ((range_comp D _).symm.trans (congrArg range (funext fun v => ?_)))
    show D _ = ((H.push i (Θ t (f p)) (fderiv ℝ (Θ t ∘ f) p v)).snd :
      EuclideanSpace ℝ (Fin 4))
    rw [hd p hp]
    exact congrArg (fun r : TangentBundle (𝓡∂ 4) W => (r.snd : EuclideanSpace ℝ (Fin 4)))
      (hdφ _ (h.mapsTo hp) (fderiv ℝ f p v))

end HandleChart

end Lasagna

end
