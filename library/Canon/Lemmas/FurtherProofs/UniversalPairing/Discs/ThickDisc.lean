/-
A disc of a closed manifold which lies properly in one side of a surface is thick.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Existence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Thick discs from discs of a closed manifold

A manifold bounded by a surface lies in a closed manifold.  Coordinates `ℂ × ℝ` of the closed
manifold, in which the bounded one is the solid cylinder near its middle disc, make up a thick disc.

## Main definitions

* `UniversalPairing.squeeze`: space as a slab.

## Main results

* `UniversalPairing.isLocalDiffeomorphAt_of_side`, `UniversalPairing.isLocalDiffeomorphAt_of_floor`:
  restrictions of local diffeomorphisms to one side of a surface, and to the surface.
* `UniversalPairing.exists_isThickDisc`: the thick disc.
-/

open Set Metric Filter Function Topology Manifold BordismB
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

section Side

variable {A X : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 3) A]
  [IsManifold (𝓡∂ 3) ∞ A] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {i : A → X}

/-- A map to one side of a surface which is there the restriction of a local diffeomorphism of
space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_side (hi : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ i) (hii : Injective i)
    (hib : ∀ a, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) i a)) {F : EuclideanSpace ℝ (Fin 3) → X}
    {x : EuclideanHalfSpace 3} (hF : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x.1)
    {g : EuclideanHalfSpace 3 → A} (hg : ∀ᶠ y in 𝓝 x, i (g y) = F y.1)
    (hside : ∀ᶠ y in 𝓝 x.1, F y ∈ range i → 0 ≤ y 0)
    (hedge : ∀ᶠ y in 𝓝 x.1, F y ∈ i '' (𝓡∂ 3).boundary A → y 0 = 0) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ g x := by
  have hFd := hF.mdifferentiableAt (by simp)
  obtain ⟨Φ, hxΦ, hΦ⟩ := hF
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1
    ((hside.and hedge).and (Φ.open_source.mem_nhds hxΦ))
  -- the part of `A` near the image, with the local inverse as a map to the half space
  let V : TopologicalSpace.Opens A := ⟨i ⁻¹' (Φ '' W),
    (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo fun y hy => (hW y hy).2).preimage
      hi.continuous⟩
  have hV : ∀ a ∈ V, Φ.symm (i a) ∈ W ∧ Φ (Φ.symm (i a)) = i a ∧ i a ∈ Φ.target := by
    rintro a ⟨y, hy, hya⟩
    have h : Φ.symm (i a) = y := by
      rw [← hya]
      exact Φ.toOpenPartialHomeomorph.left_inv (hW y hy).2
    exact ⟨h ▸ hy, by rw [h, hya], hya ▸ Φ.toOpenPartialHomeomorph.map_source (hW y hy).2⟩
  have hFV : ∀ a ∈ V, F (Φ.symm (i a)) = i a := fun a ha => by
    rw [hΦ (hW _ (hV a ha).1).2, (hV a ha).2.1]
  let G : V → EuclideanHalfSpace 3 := fun a =>
    ⟨Φ.symm (i a), (hW _ (hV a a.2).1).1.1 ⟨a, (hFV a a.2).symm⟩⟩
  have hval := isLocalDiffeomorph_subtype_val (I := 𝓡∂ 3) (n := ∞) V
  have h1 : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ((𝓡∂ 3) ∘ G) := fun a =>
    ((Φ.symm.contMDiffOn_toFun).contMDiffAt (Φ.open_target.mem_nhds (hV a a.2).2.2)).comp a
      (f := i ∘ Subtype.val) ((hi a).comp a (hval.contMDiff a))
  have hG : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ G :=
    (((𝓡∂ 3).contMDiffOn_symm (n := ∞)).comp_contMDiff h1 fun v => ⟨G v, rfl⟩).congr
      fun v => ((𝓡∂ 3).left_inv (G v)).symm
  have hx : i (g x) = F x.1 := hg.self_of_nhds
  let a₀ : V := ⟨g x, x.1, hxW, by rw [hx, hΦ hxΦ]⟩
  have hGa : G a₀ = x := Subtype.ext (by
    change Φ.symm (i (g x)) = x.1
    rw [hx, hΦ hxΦ]
    exact Φ.toOpenPartialHomeomorph.left_inv hxΦ)
  have hb : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) G a₀) := by
    have h2 : F ∘ ((𝓡∂ 3) ∘ G) = i ∘ Subtype.val := funext fun a => hFV a a.2
    have h3 := mfderiv_comp a₀ (I'' := 𝓡 3) (g := F) (f := (𝓡∂ 3) ∘ G) (by
      change MDifferentiableAt (𝓡 3) (𝓡 3) F (G a₀).1
      rwa [hGa]) ((h1 a₀).mdifferentiableAt (by simp))
    rw [h2, mfderiv_comp a₀ ((hi _).mdifferentiableAt (by simp))
      ((hval a₀).mdifferentiableAt (by simp)),
      mfderiv_comp a₀ ((𝓡∂ 3).contMDiff (n := ∞) (G a₀) |>.mdifferentiableAt (by simp))
      ((hG a₀).mdifferentiableAt (by simp))] at h3
    have hd : Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) G a₀) := fun v w hvw =>
      ((hval a₀).mfderivToContinuousLinearEquiv (by simp)).injective ((hib a₀).1
        ((DFunLike.congr_fun h3 v).trans ((congrArg (fun u => mfderiv (𝓡 3) (𝓡 3) F (G a₀).1
          (mfderiv (𝓡∂ 3) (𝓡 3) (𝓡∂ 3) (G a₀) u)) hvw).trans (DFunLike.congr_fun h3 w).symm)))
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 3) (𝓡∂ 3) G a₀
    exact ⟨hd, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hd⟩
  have hGl : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ G a₀ := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hG hb (.of_forall fun a ha => ?_)
    rw [mem_boundary_euclideanHalfSpace_iff]
    exact (hW _ (hV a a.2).1).1.2 ⟨a, ((hval a).isBoundaryPoint_iff (by simp)).1 ha,
      (hFV a a.2).symm⟩
  have h2 := hGl.localInverse_isLocalDiffeomorphAt
  rw [hGa] at h2
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ 3) A h2 (hval _)) ?_
  filter_upwards [hg, hGa ▸ hGl.localInverse_eventuallyEq_right] with y hy hy'
  refine hii ?_
  rw [hy, comp_apply, ← hFV _ (hGl.localInverse y).2]
  exact congrArg (fun z : EuclideanHalfSpace 3 => F z.1) hy'

end Side

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S}

/-- A map to the surface which is on the boundary plane the restriction of a local diffeomorphism
of the half space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_floor {g : EuclideanHalfSpace 3 → A.carrier}
    {v : EuclideanSpace ℝ (Fin 2)} (hg : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ g (floor v))
    {c : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hc : ∀ᶠ w in 𝓝 v, A.boundaryMap (c w) = g (floor w)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c v := by
  obtain ⟨Φ, hvΦ, hΦ⟩ := hg
  have hcv : A.boundaryMap (c v) = g (floor v) := hc.self_of_nhds
  let π : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x.1 1, x.1 2]
  have hπ : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ π := by
    have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
        (!₂[x 1, x 2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    exact h.contMDiff.comp (𝓡∂ 3).contMDiff
  have hπf : ∀ w, π (floor w) = w := fun w => by
    ext i
    fin_cases i <;> rfl
  let h : S.carrier → EuclideanSpace ℝ (Fin 2) := fun p => π (Φ.symm (A.boundaryMap p))
  have hmem : A.boundaryMap (c v) ∈ Φ.target := by
    rw [hcv, hΦ hvΦ]
    exact Φ.toOpenPartialHomeomorph.map_source hvΦ
  have hU : ∀ᶠ p in 𝓝 (c v), A.boundaryMap p ∈ Φ.target :=
    A.contMDiff_boundaryMap.continuous.continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds hmem)
  have hs : ∀ p, A.boundaryMap p ∈ Φ.target → ContMDiffAt (𝓡 2) (𝓡 2) ∞ h p := fun p hp =>
    (hπ _).comp p ((Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hp)).comp p
      (A.contMDiff_boundaryMap p))
  have hΦs : ∀ x ∈ Φ.target, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Φ.symm x := fun x hx =>
    ⟨Φ.symm, hx, fun _ _ => rfl⟩
  have hfl : ∀ p, A.boundaryMap p ∈ Φ.target → floor (h p) = Φ.symm (A.boundaryMap p) := by
    intro p hp
    obtain ⟨w, hw⟩ := exists_floor_eq ((mem_boundary_euclideanHalfSpace_iff _).1
      (((hΦs _ hp).isBoundaryPoint_iff (by simp)).1
        (A.isBoundary_boundaryMap.2.2.1.subset ⟨p, rfl⟩)))
    change floor (π (Φ.symm (A.boundaryMap p))) = _
    rw [← hw, hπf]
  have hhl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h (c v) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (hU.mono hs) ?_
    have h1 : floor ∘ h =ᶠ[𝓝 (c v)] Φ.symm ∘ A.boundaryMap := hU.mono hfl
    have h2 := h1.mfderiv_eq (I := 𝓡 2) (I' := 𝓡∂ 3)
    rw [mfderiv_comp (c v) (contMDiff_floor.mdifferentiableAt (by simp))
      ((hs _ hmem).mdifferentiableAt (by simp)),
      mfderiv_comp (c v) ((hΦs _ hmem).mdifferentiableAt (by simp))
        (A.contMDiff_boundaryMap.mdifferentiableAt (by simp))] at h2
    have hd : Injective (mfderiv (𝓡 2) (𝓡 2) h (c v)) := fun u w huw =>
      A.isBoundary_boundaryMap.2.2.2.1 (c v)
        (((hΦs _ hmem).mfderivToContinuousLinearEquiv (by simp)).injective
          ((DFunLike.congr_fun h2 u).symm.trans ((congrArg _ huw).trans (DFunLike.congr_fun h2 w))))
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) h (c v)
    exact ⟨hd, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hd⟩
  have hfloor : ContinuousAt floor v := contMDiff_floor.continuous.continuousAt
  have hhc : ∀ᶠ w in 𝓝 v, h (c w) = w := by
    filter_upwards [hc, hfloor.preimage_mem_nhds (Φ.open_source.mem_nhds hvΦ)] with w hw hw'
    change π (Φ.symm (A.boundaryMap (c w))) = w
    rw [hw, hΦ hw', show Φ.symm (Φ (floor w)) = floor w from
      Φ.toOpenPartialHomeomorph.left_inv hw', hπf]
  have hcont : ContinuousAt c v := by
    rw [A.isBoundary_boundaryMap.2.1.continuousAt_iff]
    refine ContinuousAt.congr (f := Φ ∘ floor)
      ((Φ.toOpenPartialHomeomorph.continuousAt hvΦ).comp hfloor) ?_
    filter_upwards [hc, hfloor.preimage_mem_nhds (Φ.open_source.mem_nhds hvΦ)] with w hw hw'
    rw [comp_apply, comp_apply, hw, hΦ hw']
  have h3 := hhl.localInverse_isLocalDiffeomorphAt
  rw [hhc.self_of_nhds] at h3
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
  filter_upwards [hhc, hcont.eventually hhl.localInverse_eventuallyEq_left] with w hw hw'
  rwa [comp_apply, hw] at hw'

/-- Space as a slab: the heights are squeezed to an interval. -/
def squeeze (τ : ℝ) : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
  (OpenPartialHomeomorph.refl ℂ).prod (OpenPartialHomeomorph.univBall 0 τ)

theorem squeeze_apply {τ : ℝ} (hτ : 0 < τ) (q : ℂ × ℝ) :
    squeeze τ q = (q.1, τ * (q.2 / √(1 + q.2 ^ 2))) := by
  refine Prod.ext rfl ?_
  change OpenPartialHomeomorph.univBall 0 τ q.2 = _
  rw [OpenPartialHomeomorph.univBall, dif_pos hτ]
  change τ • OpenPartialHomeomorph.univUnitBall q.2 + 0 = _
  rw [OpenPartialHomeomorph.univUnitBall_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul, smul_eq_mul,
    add_zero, inv_mul_eq_div]

theorem squeeze_source (τ : ℝ) : (squeeze τ).source = univ := by
  simp [squeeze]

theorem squeeze_target {τ : ℝ} (hτ : 0 < τ) : (squeeze τ).target = univ ×ˢ Ioo (-τ) τ := by
  simp [squeeze, OpenPartialHomeomorph.univBall_target _ hτ, Real.ball_eq_Ioo]

/-- The squeeze is smooth, with smooth inverse. -/
theorem isLocalDiffeomorphAt_squeeze {τ : ℝ} (hτ : 0 < τ) (q : ℂ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (squeeze τ) q := by
  refine isLocalDiffeomorphAt_of_symm_contMDiffOn _ ?_ ?_ (squeeze_source τ ▸ mem_univ q)
  · exact (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp
      contDiff_snd)).contMDiff.contMDiffOn
  · rw [squeeze_target hτ]
    refine ContDiffOn.contMDiffOn ?_
    exact contDiff_fst.contDiffOn.prodMk (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp
      contDiff_snd.contDiffOn fun p hp => by rw [Real.ball_eq_Ioo]; simpa using hp.2)

section Disc

variable {X : ClosedOrientedManifold 3} {i : A.carrier → X.carrier} {Θ : ℂ × ℝ → X.carrier}
  {ρ τ : ℝ}

/-- **A disc of a closed manifold with its edge on the surface is thick.** -/
theorem exists_isThickDisc {o : Manifold.Orientation (𝓡 3) X.carrier}
    (hi : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ i) (hii : Injective i) (hio : A.orientation.Preserves o i)
    (hρ : 1 < ρ) (hτ : 0 < τ)
    (hΘ : ∀ p ∈ ball (0 : ℂ) ρ ×ˢ Ioo (-τ) τ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ p)
    (hΘi : InjOn Θ (ball 0 ρ ×ˢ Ioo (-τ) τ))
    (hside : ∀ p ∈ ball (0 : ℂ) ρ ×ˢ Ioo (-τ) τ, Θ p ∈ range i ↔ ‖p.1‖ ≤ 1)
    (hedge : ∀ p ∈ ball (0 : ℂ) ρ ×ˢ Ioo (-τ) τ, Θ p ∈ range (i ∘ A.boundaryMap) ↔ ‖p.1‖ = 1)
    {k : Circle × ℝ → S.carrier}
    (hk : ∀ u t, i (A.boundaryMap (k (u, t))) = Θ (u, τ * (t / √(1 + t ^ 2)))) :
    IsBand k ∧ ∃ d, IsThickDisc A k d := by
  have hemb : IsEmbedding i := (hi.continuous.isClosedEmbedding hii).isEmbedding
  have hbemb : IsEmbedding A.boundaryMap := A.isBoundary_boundaryMap.2.1
  have hib : ∀ a, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) i a) := fun a => by
    obtain ⟨B, hB, -⟩ := hio a
    exact (funext hB : ⇑B = _) ▸ B.bijective
  -- the squeezed disc
  let T : ℂ × ℝ → X.carrier := fun q => Θ (squeeze τ q)
  have hmem : ∀ q : ℂ × ℝ, q.1 ∈ ball (0 : ℂ) ρ → squeeze τ q ∈ ball (0 : ℂ) ρ ×ˢ Ioo (-τ) τ :=
    fun q hq => ⟨hq, ((squeeze_target hτ).subset
      ((squeeze τ).map_source (squeeze_source τ ▸ mem_univ q))).2⟩
  have hT : ∀ q : ℂ × ℝ, q.1 ∈ ball (0 : ℂ) ρ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ T q := fun q hq =>
    IsLocalDiffeomorphAt.comp (𝓡 3) X.carrier (isLocalDiffeomorphAt_squeeze hτ q) (hΘ _ (hmem q hq))
  have hTi : InjOn T {q | q.1 ∈ ball (0 : ℂ) ρ} := fun p hp q hq h =>
    (squeeze τ).injOn (squeeze_source τ ▸ mem_univ p) (squeeze_source τ ▸ mem_univ q)
      (hΘi (hmem p hp) (hmem q hq) h)
  have hD : ∀ z : Disc, (z : ℂ) ∈ ball (0 : ℂ) ρ := fun z => closedBall_subset_ball hρ z.2
  have hex : ∀ q : Disc × ℝ, ∃ a, i a = T (q.1, q.2) := fun q =>
    (hside _ (hmem (q.1, q.2) (hD q.1))).2 (mem_closedBall_zero_iff.1 q.1.2)
  choose d hd using hex
  have hside' : ∀ q : ℂ × ℝ, q.1 ∈ ball (0 : ℂ) ρ → T q ∈ range i → ‖q.1‖ ≤ 1 := fun q hq h =>
    (hside _ (hmem q hq)).1 h
  have hedge' : ∀ q : ℂ × ℝ, q.1 ∈ ball (0 : ℂ) ρ → T q ∈ range (i ∘ A.boundaryMap) → ‖q.1‖ = 1 :=
    fun q hq h => (hedge _ (hmem q hq)).1 h
  have hdi : Injective d := fun p q h => by
    have h1 := hTi (hD p.1) (hD q.1) (((hd p).symm.trans (congrArg i h)).trans (hd q))
    exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  let c : Disc × ℝ → ℂ × ℝ := Prod.map Subtype.val id
  have hc : IsInducing c := IsInducing.subtypeVal.prodMap .id
  have hdc : Continuous d := by
    rw [hemb.continuous_iff, show i ∘ d = T ∘ c from funext hd]
    exact continuous_iff_continuousAt.2 fun q =>
      (hT (c q) (hD q.1)).contMDiffAt.continuousAt.comp hc.continuous.continuousAt
  have hdo : IsOpenMap d := by
    intro U hU
    obtain ⟨O, hO, rfl⟩ := hc.isOpen_iff.1 hU
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    have h1 : T '' (O ∩ {p | p.1 ∈ ball (0 : ℂ) ρ}) ∈ 𝓝 (i (d q)) := by
      rw [hd]
      exact (hT (c q) (hD q.1)).map_nhds_eq' ▸
        image_mem_map ((hO.inter (isOpen_ball.preimage continuous_fst)).mem_nhds ⟨hq, hD q.1⟩)
    filter_upwards [hi.continuous.continuousAt.preimage_mem_nhds h1] with a ha
    obtain ⟨p, ⟨hp, hpρ⟩, hpa⟩ := ha
    refine ⟨(⟨p.1, mem_closedBall_zero_iff.2 (hside' p hpρ (hpa ▸ mem_range_self a))⟩, p.2), hp, ?_⟩
    exact hii ((hd _).trans hpa)
  have hrim : ∀ u t, d (rimPoint u, t) = A.boundaryMap (k (u, t)) := fun u t => hii (by
    rw [hd, hk]
    exact congrArg Θ (squeeze_apply hτ _))
  have hdl : ∀ b x, x ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (d ∘ halfPolar b) x := by
    intro b x hx
    have hs := isLocalDiffeomorphAt_spherical b (norm_add_pos hx)
    have hxρ : (spherical b x.1).1 ∈ ball (0 : ℂ) ρ := hD (halfPolar b x).1
    have hev : ∀ᶠ y in 𝓝 x.1, (spherical b y).1 ∈ ball (0 : ℂ) ρ ∧ 0 < ‖y‖ + y 0 :=
      eventually_and.2 ⟨hs.contMDiffAt.continuousAt.fst.preimage_mem_nhds
        (isOpen_ball.mem_nhds hxρ), (isOpen_lt continuous_const (by fun_prop)).mem_nhds
          (norm_add_pos hx)⟩
    refine isLocalDiffeomorphAt_of_side hi hii hib (F := T ∘ spherical b)
      (IsLocalDiffeomorphAt.comp (𝓡 3) X.carrier hs (hT _ hxρ)) (.of_forall fun y => hd _) ?_ ?_
    · filter_upwards [hev] with y hy h
      have h1 : 0 ≤ 1 - ‖(spherical b y).1‖ ^ 2 :=
        sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hside' _ hy.1 h))
      linarith [(one_add_norm_sq_spherical (b := b) hy.2).2, mul_nonneg h1 hy.2.le]
    · filter_upwards [hev] with y hy h
      rw [← A.isBoundary_boundaryMap.2.2.1, ← range_comp] at h
      have h1 := hedge' _ hy.1 h
      have h2 := (one_add_norm_sq_spherical (b := b) hy.2).2
      rw [h1] at h2
      linarith
  have hthick : IsThickDisc A k d :=
    ⟨.of_continuous_injective_isOpenMap hdc hdi hdo, hrim, fun q ⟨p, hp⟩ =>
      hedge' (c q) (hD q.1) ⟨p, (congrArg i hp).trans (hd q)⟩, hdl⟩
  -- the annulus of the rims
  let r : Circle × ℝ → Disc × ℝ := Prod.map rimPoint id
  have hr : IsInducing r := by
    refine IsInducing.prodMap ?_ .id
    exact (IsInducing.of_comp_iff (f := rimPoint) IsInducing.subtypeVal).1 IsInducing.subtypeVal
  have hri : Injective r := by
    rintro ⟨u, s⟩ ⟨v, t⟩ h
    exact Prod.ext (Subtype.ext (congrArg (fun q : Disc × ℝ => (q.1 : ℂ)) h)) (Prod.ext_iff.1 h).2
  have hkr : A.boundaryMap ∘ k = d ∘ r := funext fun q => (hrim q.1 q.2).symm
  have hkc : Continuous k := by
    rw [hbemb.continuous_iff, hkr]
    exact hdc.comp hr.continuous
  have hki : Injective k := .of_comp (f := A.boundaryMap) (hkr ▸ hdi.comp hri)
  have hko : IsOpenMap k := by
    intro U hU
    obtain ⟨O, hO, rfl⟩ := hr.isOpen_iff.1 hU
    have h : k '' (r ⁻¹' O) = A.boundaryMap ⁻¹' (d '' O) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨r q, hq, (congrFun hkr q).symm⟩
      · rintro ⟨q, hq, hqp⟩
        obtain ⟨u, hu⟩ := exists_rimPoint_eq (hthick.norm_eq q ⟨p, hqp.symm⟩)
        have hrq : r (u, q.2) = q := Prod.ext hu rfl
        refine ⟨(u, q.2), hrq ▸ hq, hbemb.injective ?_⟩
        rw [← hrim, ← hqp]
        exact congrArg d hrq
    rw [h]
    exact (hdo O hO).preimage hbemb.continuous
  refine ⟨⟨.of_continuous_injective_isOpenMap hkc hki hko, fun b v hv => ?_⟩, d, hthick⟩
  refine isLocalDiffeomorphAt_of_floor (hdl b (floor v) fun h => hv ?_) ?_
  · rw [← norm_eq_zero, ← norm_floor, h]
    exact norm_zero
  · filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    rw [comp_apply, comp_apply, halfPolar_floor b hw, hrim]

end Disc

end UniversalPairing
