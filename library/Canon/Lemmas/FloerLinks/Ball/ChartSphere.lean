/-
The boundary sphere of a parametrised ball.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.Lemmas.FoamCategories.Ball.UnitBallManifold
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# The boundary sphere of a parametrised ball

An oriented parametrisation of a ball carries the unit sphere onto the boundary, a vector
pointing outward comes from one with positive radial component, and a frame is positive exactly
when it comes from one of positive determinant.  So maps into the boundary lift smoothly to the
sphere.

## Main results

* `FloerLinks.Ball.isBoundaryPoint_iff_norm`: the boundary is the image of the sphere.
* `FloerLinks.Ball.inner_pos_of_isOutwardPointing`: outward vectors have positive radial
  component.
* `FloerLinks.Ball.isPositiveFrame_iff_det_pos`: positive frames.
* `FloerLinks.Ball.exists_lift`: smooth maps into the boundary lift smoothly to the sphere.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Metric Set Manifold Function

noncomputable section

namespace FloerLinks.Ball

open FoamCat

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The closed unit ball. -/
private abbrev B₄ : Set E₄ := closedBall 0 1

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {φ : E₄ → W}

/-- The differential of a parametrisation within the ball, read on the space. -/
abbrev ballDeriv (φ : E₄ → W) (z : E₄) : E₄ →L[ℝ] TangentSpace (𝓡∂ 4) (φ z) :=
  mfderivWithin (𝓡 4) (𝓡∂ 4) φ (closedBall 0 1) z

/-- The standard basis with determinant the standard one. -/
abbrev stdBasis : Basis (Fin 4) ℝ E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- The closed ball has unique derivatives within itself. -/
theorem uniqueMDiff_ball {z : E₄} (hz : z ∈ B₄) : UniqueMDiffWithinAt (𝓡 4) B₄ z :=
  uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [interior_closedBall]) z hz)

/-- The differential of a parametrisation is bijective, and it carries the standard basis to a
basis of the orientation. -/
theorem exists_ballEquiv (h : IsBallParametrization o φ) {z : E₄} (hz : z ∈ B₄) :
    ∃ D : E₄ ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) (φ z), (∀ v, D v = ballDeriv φ z v) ∧
      ((stdBasis.map D).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).orientation =
          o.toFun (φ z) := by
  obtain ⟨b, hb, hbo⟩ := h.2.2.2 z hz
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm
  let c : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (φ z)) := b.reindex σ.symm
  let D : E₄ ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) (φ z) := stdBasis.equiv c (Equiv.refl _)
  have hD : (D : E₄ →ₗ[ℝ] TangentSpace (𝓡∂ 4) (φ z)) = (ballDeriv φ z).toLinearMap := by
    refine stdBasis.ext fun i => ?_
    show D (stdBasis i) = ballDeriv φ z (stdBasis i)
    have hs : stdBasis i = EuclideanSpace.single i (1 : ℝ) := by
      rw [stdBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact ((stdBasis.equiv_apply i c (Equiv.refl _)).trans
      ((b.reindex_apply σ.symm i).trans (hb i))).trans (congrArg (ballDeriv φ z) hs.symm)
  refine ⟨D, fun v => LinearMap.congr_fun hD v, ?_⟩
  rw [← hbo]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [Basis.reindex_apply, Basis.map_apply, show D (stdBasis (σ.symm i)) = c (σ.symm i) from
    stdBasis.equiv_apply _ c (Equiv.refl _)]
  exact (b.reindex_apply σ.symm _).trans (congrArg b (σ.apply_symm_apply i))

/-- The differential of a parametrisation within the ball is bijective. -/
theorem bijective_ballDeriv (h : IsBallParametrization o φ) {z : E₄} (hz : z ∈ B₄) :
    Bijective (ballDeriv φ z) := by
  obtain ⟨D, hD, -⟩ := exists_ballEquiv h hz
  exact (funext hD : ⇑D = ⇑(ballDeriv φ z)) ▸ D.bijective

/-- A family of vectors is carried to a positive frame exactly when its determinant is
positive. -/
theorem isPositiveFrame_iff_det_pos (h : IsBallParametrization o φ) {z : E₄} (hz : z ∈ B₄)
    (w : Fin 4 → E₄) :
    IsPositiveFrame o (φ z) (fun i => ballDeriv φ z (w i)) ↔ 0 < stdBasis.det w := by
  obtain ⟨D, hD, hDo⟩ := exists_ballEquiv h hz
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm
  have hdet : ∀ v : Fin 4 → E₄,
      ((stdBasis.map D).reindex σ).det (fun j => D (v (σ.symm j))) = stdBasis.det v := fun v => by
    rw [Basis.det_reindex]
    simp [Function.comp_def, Basis.det_map]
  constructor
  · rintro ⟨b, hb, hbo⟩
    have hpos := (((stdBasis.map D).reindex σ).orientation_eq_iff_det_pos b).1 (hDo.trans hbo.symm)
    have e : (⇑b : _ → _) = fun j => D (w (σ.symm j)) := funext fun j => by
      refine Eq.trans ?_ ((hb (σ.symm j)).trans (hD _).symm)
      exact congrArg b (Fin.ext rfl)
    rwa [e, hdet] at hpos
  · intro hpos
    have hu := (stdBasis.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hpos.ne')
    let c : Basis (Fin 4) ℝ E₄ := Basis.mk hu.1 hu.2.ge
    refine ⟨(c.map D).reindex σ, fun i => ?_, ?_⟩
    · rw [Basis.reindex_apply, Basis.map_apply, hD]
      simp [c, σ]
    · rw [← hDo]
      refine ((((stdBasis.map D).reindex σ).orientation_eq_iff_det_pos _).2 ?_).symm
      have e : ⇑((c.map D).reindex σ) = fun j => D (w (σ.symm j)) := funext fun j => by
        simp [c]
      rwa [e, hdet]

/-- A parametrisation is differentiable within the ball. -/
theorem mdifferentiableWithinAt_ball (h : IsBallParametrization o φ) {z : E₄} (hz : z ∈ B₄) :
    MDifferentiableWithinAt (𝓡 4) (𝓡∂ 4) φ B₄ z :=
  (h.1 z hz).mdifferentiableWithinAt (by simp)

/-- The parametrisation read on the unit ball as a manifold. -/
theorem contMDiff_comp_val (h : IsBallParametrization o φ) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (φ ∘ UnitBall.val) :=
  h.1.comp_contMDiff UnitBall.contMDiff_val fun p => mem_closedBall_zero_iff.2
    (UnitBall.norm_val_le p)

/-- The differential of the parametrisation on the ball as a manifold. -/
theorem mfderiv_comp_val (h : IsBallParametrization o φ) (p : UnitBall.Pt) :
    ⇑(mfderiv (𝓡∂ 4) (𝓡∂ 4) (φ ∘ UnitBall.val) p) =
      ⇑(ballDeriv φ (UnitBall.val p)) ∘ ⇑(UnitBall.dVal p) := by
  have hp : UnitBall.val p ∈ B₄ := mem_closedBall_zero_iff.2 (UnitBall.norm_val_le p)
  have hm : MapsTo UnitBall.val univ B₄ := fun q _ =>
    mem_closedBall_zero_iff.2 (UnitBall.norm_val_le q)
  have hc := HasMFDerivWithinAt.comp p ((mdifferentiableWithinAt_ball h hp).hasMFDerivWithinAt)
    ((UnitBall.contMDiff_val p).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
    (s := univ) (fun q hq => hm hq)
  rw [hasMFDerivWithinAt_univ] at hc
  rw [hc.mfderiv]
  rfl

/-- The parametrisation on the ball as a manifold has bijective differentials. -/
theorem bijective_mfderiv_comp_val (h : IsBallParametrization o φ) (p : UnitBall.Pt) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (φ ∘ UnitBall.val) p) := by
  rw [mfderiv_comp_val h p]
  exact (bijective_ballDeriv h (mem_closedBall_zero_iff.2 (UnitBall.norm_val_le p))).comp
    (UnitBall.bijective_mfderiv_val p)

variable [T2Space W]

/-- A parametrisation is a homeomorphism of the unit ball onto the space. -/
theorem isHomeomorph_comp_val (h : IsBallParametrization o φ) :
    IsHomeomorph (φ ∘ UnitBall.val) := by
  have hc : Continuous (φ ∘ UnitBall.val) := (contMDiff_comp_val h).continuous
  refine (isHomeomorph_iff_continuous_bijective).2 ⟨hc, fun p q e => UnitBall.val_injective
    (h.2.1 (mem_closedBall_zero_iff.2 (UnitBall.norm_val_le p))
      (mem_closedBall_zero_iff.2 (UnitBall.norm_val_le q)) e), fun y => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.2.2.1.ge (mem_univ y)
  exact ⟨UnitBall.retract x, by
    show φ (UnitBall.val (UnitBall.retract x)) = φ x
    rw [UnitBall.coe_retract (mem_closedBall_zero_iff.1 hx)]⟩

/-- The boundary is the image of the unit sphere. -/
theorem isBoundaryPoint_iff_norm (h : IsBallParametrization o φ) {z : E₄} (hz : z ∈ B₄) :
    (𝓡∂ 4).IsBoundaryPoint (φ z) ↔ ‖z‖ = 1 := by
  constructor
  · intro hb
    refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun hlt => ?_)
    have hn : B₄ ∈ 𝓝 z := Filter.mem_of_superset
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) ball_subset_closedBall
    obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing hb
    obtain ⟨a, ha⟩ := (bijective_ballDeriv h hz).2 ν
    refine hν.notMem_range_mfderiv (I := 𝓡 4) BoundarylessManifold.isInteriorPoint
      ((mdifferentiableWithinAt_ball h hz).mdifferentiableAt hn) ⟨a, ?_⟩
    rw [← mfderivWithin_of_mem_nhds hn]
    exact ha
  · intro hz1
    refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint (φ z)).resolve_left fun hi => ?_
    set p := UnitBall.retract z with hp
    have hpz : UnitBall.val p = z := UnitBall.coe_retract hz1.le
    have hpb : (𝓡∂ 4).IsBoundaryPoint p :=
      (UnitBall.isBoundaryPoint_iff p).2 (by rw [hpz]; exact hz1)
    have hop := (isHomeomorph_comp_val h).isOpenMap
    have key := Manifold.HalfSpace.eventually_mem_image_of_isBoundaryPoint (k := ∞)
      (C := (∅ : Set UnitBall.Pt)) (by simp) (contMDiff_comp_val h).continuous
      (((contMDiff_comp_val h) p).of_le (by simp)) (bijective_mfderiv_comp_val h p)
      (show (𝓡∂ 4).IsInteriorPoint ((φ ∘ UnitBall.val) p) by
        rw [comp_apply, hpz]; exact hi) isCompact_empty
      (fun V hV => by rw [empty_union]; exact hop.image_mem_nhds hV)
    simpa using key.self_of_nhds hpb

/-- An outward vector at the image of a point of the sphere comes from one with positive radial
component. -/
theorem inner_pos_of_isOutwardPointing (h : IsBallParametrization o φ) {z a : E₄}
    (hz : ‖z‖ = 1) (ha : IsOutwardPointing (𝓡∂ 4) (φ z) (ballDeriv φ z a)) :
    0 < ⟪z, a⟫ := by
  have hzB : z ∈ B₄ := mem_closedBall_zero_iff.2 hz.le
  obtain ⟨p, rfl⟩ : ∃ p : UnitBall.Pt, UnitBall.val p = z :=
    ⟨UnitBall.retract z, UnitBall.coe_retract hz.le⟩
  have hpb : (𝓡∂ 4).IsBoundaryPoint p := (UnitBall.isBoundaryPoint_iff p).2 hz
  obtain ⟨ν, hν⟩ := (UnitBall.bijective_mfderiv_val p).2 a
  have hν' : UnitBall.dVal p ν = a := hν
  have hrad := (UnitBall.isOutwardPointing_radial hz).map_mfderiv
    (((contMDiff_comp_val h) p).mdifferentiableAt (by simp)) (bijective_mfderiv_comp_val h p)
    ((isBoundaryPoint_iff_norm h hzB).2 hz)
  refine UnitBall.inner_pos_of_isOutwardPointing (p := p) (ν := ν) ?_ |>.trans_eq (by rw [hν'])
  refine (isOutwardPointing_iff_apply_zero_neg p ν).2 ⟨hpb, lt_of_not_ge fun h0 => ?_⟩
  -- otherwise `ν - s • radial` points inward for every `s > 0`, and so does its image
  let L : TangentSpace (𝓡∂ 4) p →L[ℝ] TangentSpace (𝓡∂ 4) ((φ ∘ UnitBall.val) p) :=
    mfderiv (𝓡∂ 4) (𝓡∂ 4) (φ ∘ UnitBall.val) p
  let ℓ : TangentSpace (𝓡∂ 4) ((φ ∘ UnitBall.val) p) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 4)).toLinearMap
  have hκ := UnitBall.radial_zero_neg hz
  have hr : ℓ (L (UnitBall.radial p)) < 0 :=
    ((isOutwardPointing_iff_apply_zero_neg _ _).1 hrad).2
  have e : L ν = ballDeriv φ (UnitBall.val p) a := by
    show mfderiv (𝓡∂ 4) (𝓡∂ 4) (φ ∘ UnitBall.val) p ν = _
    rw [mfderiv_comp_val h p]
    show ballDeriv φ (UnitBall.val p) (UnitBall.dVal p ν) = _
    rw [hν']
  have hout : ℓ (L ν) < 0 := by
    rw [e]
    exact ((isOutwardPointing_iff_apply_zero_neg _ _).1 ha).2
  set s : ℝ := ℓ (L ν) / (2 * ℓ (L (UnitBall.radial p))) with hs
  have hs0 : 0 < s := div_pos_of_neg_of_neg hout (by linarith)
  have hin : IsOutwardPointing (𝓡∂ 4) p (s • UnitBall.radial p - ν) := by
    refine (isOutwardPointing_iff_apply_zero_neg p _).2 ⟨hpb, ?_⟩
    show s * (@id E₄ (UnitBall.radial p)) 0 - (@id E₄ ν) 0 < 0
    have := mul_neg_of_pos_of_neg hs0 hκ
    have h0' : 0 ≤ (@id E₄ ν) 0 := h0
    linarith [this, h0']
  have := ((isOutwardPointing_iff_apply_zero_neg _ _).1 (hin.map_mfderiv
    (((contMDiff_comp_val h) p).mdifferentiableAt (by simp)) (bijective_mfderiv_comp_val h p)
    ((isBoundaryPoint_iff_norm h hzB).2 hz))).2
  have hlt : ℓ (L (s • UnitBall.radial p - ν)) < 0 := this
  rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, hs,
    div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_assoc, div_self hr.ne, mul_one] at hlt
  linarith

/-- A parametrisation on the sphere is a smooth embedding onto the boundary. -/
theorem sphereEmbedding (h : IsBallParametrization o φ) :
    ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (fun y : sphere (0 : E₄) 1 => φ y) ∧
      Topology.IsEmbedding (fun y : sphere (0 : E₄) 1 => φ y) ∧
      (∀ y, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (fun y : sphere (0 : E₄) 1 => φ y) y)) ∧
      range (fun y : sphere (0 : E₄) 1 => φ y) = (𝓡∂ 4).boundary W := by
  have hB : ∀ y : sphere (0 : E₄) 1, (y : E₄) ∈ B₄ := fun y => sphere_subset_closedBall y.2
  have hs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (fun y : sphere (0 : E₄) 1 => φ y) :=
    h.1.comp_contMDiff (contMDiff_coe_sphere (n := 3) (m := ∞)) hB
  refine ⟨hs, (hs.continuous.isClosedEmbedding fun y y' e =>
    Subtype.ext (h.2.1 (hB y) (hB y') e)).isEmbedding, fun y v w hvw => ?_, ?_⟩
  · have hc := HasMFDerivWithinAt.comp y ((mdifferentiableWithinAt_ball h (hB y)).hasMFDerivWithinAt)
      ((contMDiff_coe_sphere (n := 3) (m := ∞) y).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
      (s := univ) (fun q _ => hB q)
    rw [hasMFDerivWithinAt_univ] at hc
    have e : mfderiv (𝓡 3) (𝓡∂ 4) (fun y : sphere (0 : E₄) 1 => φ y) y = _ := hc.mfderiv
    rw [e] at hvw
    exact injective_mfderiv_coe_sphere y ((bijective_ballDeriv h (hB y)).1 hvw)
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, rfl⟩
      exact (isBoundaryPoint_iff_norm h (hB y)).2 (norm_eq_of_mem_sphere y)
    · obtain ⟨z, hz, rfl⟩ := h.2.2.1.ge (mem_univ x)
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 ((isBoundaryPoint_iff_norm h hz).1 hx)⟩, rfl⟩

/-- A smooth map into the boundary lifts smoothly to the sphere. -/
theorem exists_lift (h : IsBallParametrization o φ) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {HT : Type*} [TopologicalSpace HT] {J : ModelWithCorners ℝ G HT}
    {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] {g : T → W}
    (hg : ContMDiff J (𝓡∂ 4) ∞ g) (hb : ∀ t, g t ∈ (𝓡∂ 4).boundary W) :
    ∃ f : T → sphere (0 : E₄) 1, ContMDiff J (𝓡 3) ∞ f ∧ ∀ t, φ (f t) = g t := by
  obtain ⟨hs, he, hd, hr⟩ := sphereEmbedding h
  choose f hf using fun t => (hr.ge (hb t) : g t ∈ range fun y : sphere (0 : E₄) 1 => φ y)
  exact ⟨f, fun t => Manifold.contMDiffAt_of_immersion_comp hs he.isInducing (hd _)
    ((hg t).congr_of_eventuallyEq (Filter.Eventually.of_forall hf)), hf⟩

end FloerLinks.Ball
