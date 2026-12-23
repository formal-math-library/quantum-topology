/-
The closed unit ball of four-space as a manifold with boundary cut out of the space.
-/
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.SpinBoundary
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere

/-!
# The unit ball of `ℝ⁴`

The closed unit ball of `ℝ⁴` with the smooth structure cut out by `0 ≤ 1 - ‖x‖²`, oriented by its
inclusion, and the retraction of the space onto it.

## Main definitions

* `FoamCat.UnitBall.Pt`: the points of the ball.
* `FoamCat.UnitBall.retract`: the radial retraction onto the ball.
* `FoamCat.UnitBall.orientation`: the standard orientation.
-/

open Set Metric Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FoamCat.UnitBall

/-- The points of the closed unit ball of `ℝ⁴`. -/
def Pt : Type := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

instance : TopologicalSpace Pt :=
  inferInstanceAs (TopologicalSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))

instance : T2Space Pt :=
  inferInstanceAs (T2Space (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))

instance : CompactSpace Pt :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The inclusion in the space. -/
@[coe] def val (x : Pt) : EuclideanSpace ℝ (Fin 4) := Subtype.val x

instance : CoeOut Pt (EuclideanSpace ℝ (Fin 4)) := ⟨val⟩

/-- A point of the ball has norm at most one. -/
theorem norm_val_le (x : Pt) : ‖val x‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (Subtype.property (p := fun y => y ∈ closedBall 0 1) x)

/-- Points with the same image in the space are equal. -/
theorem val_injective : Function.Injective val :=
  fun _ _ h => Subtype.ext h

/-- The ball has domain charts, and the boundary coordinate vanishes exactly on the sphere. -/
theorem exists_chart (x : Pt) :
    ∃ c : DomainChart (𝓡∂ 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (x : EuclideanSpace ℝ (Fin 4)) ∈ c.source ∧
        (0 < c.coord x 0 ↔ 0 < 1 - ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2) := by
  refine exists_domainChart_sublevel (m := 3) (F := Fin 0 → ℝ) (Φ := fun _ => 0)
    (H := fun y => 1 - ‖y‖ ^ 2) contDiff_const (fun y _ => fun z => ⟨0, Subsingleton.elim _ _⟩)
    (contDiff_const.sub (contDiff_norm_sq ℝ)) (fun y => ?_) (fun y _ hy => ?_) (by simp) x
  · rw [mem_closedBall_zero_iff, sub_nonneg, sq_le_one_iff₀ (norm_nonneg y)]
    exact (and_iff_right (Subsingleton.elim _ _)).symm
  · have hy1 : ‖y‖ ^ 2 = 1 := by linarith
    have hH : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) => ((0 : Fin 0 → ℝ), 1 - ‖z‖ ^ 2))
        ((0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 0 → ℝ)).prod (-(2 • innerSL ℝ y))) y :=
      (hasFDerivAt_const _ y).prodMk ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1)
    rw [hH.fderiv]
    intro z
    refine ⟨(-(z.2 / 2)) • y, Prod.ext (Subsingleton.elim _ _) ?_⟩
    simp [inner_smul_right, hy1]
    try ring

/-- Some chart at every point. -/
theorem exists_source (x : Pt) : ∃ c : DomainChart (𝓡∂ 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
    (x : EuclideanSpace ℝ (Fin 4)) ∈ c.source :=
  ⟨_, (exists_chart x).choose_spec.1⟩

instance chartedSpace : ChartedSpace (EuclideanHalfSpace 4) Pt :=
  DomainChart.chartedSpace exists_source

instance isManifold : IsManifold (𝓡∂ 4) ∞ Pt :=
  DomainChart.isManifold exists_source

/-- The inclusion is smooth. -/
theorem contMDiff_val :
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ val :=
  DomainChart.contMDiff_val exists_source

/-- The differential of the inclusion is bijective. -/
theorem bijective_mfderiv_val (x : Pt) :
    Function.Bijective
      (mfderiv (𝓡∂ 4) (𝓡 4) val x) := by
  have hi := DomainChart.injective_mfderiv_val exists_source x
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡∂ 4) (𝓡 4) val x
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩

/-- The differential of the inclusion, on the model space. -/
def dVal (x : Pt) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓡∂ 4) (𝓡 4) val x

/-- The standard orientation of the ball. -/
def orientation : Manifold.Orientation (𝓡∂ 4) Pt :=
  (Orientation.euclidean 4).comap Subtype.val (contMDiff_val.of_le (by simp)) bijective_mfderiv_val

/-- The boundary is the unit sphere. -/
theorem isBoundaryPoint_iff (x : Pt) :
    (𝓡∂ 4).IsBoundaryPoint x ↔ ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  obtain ⟨c, hc, hcx⟩ := exists_chart x
  refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).trans
    ((not_congr (DomainChart.isInteriorPoint_iff exists_source c x hc)).trans ?_)
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  have hx := norm_val_le x
  show ¬ (0 < c.coord x 0) ↔ _
  rw [hcx]
  constructor
  · intro h
    nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin 4))]
  · intro h
    simp [h]

/-- The radial retraction of the space onto the ball. -/
def retract (x : EuclideanSpace ℝ (Fin 4)) : Pt :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : (0 : ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
    exact le_max_right _ _⟩

/-- The retraction fixes the ball. -/
theorem coe_retract {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    (retract x : EuclideanSpace ℝ (Fin 4)) = x := by
  show (max 1 ‖x‖)⁻¹ • x = x
  simp [max_eq_left hx]

/-- The retraction is continuous. -/
theorem continuous_retract : Continuous retract :=
  Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun _ =>
    ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))).smul continuous_id) _

/-- The retraction is smooth on the ball. -/
theorem contMDiffOn_retract :
    ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ retract (closedBall 0 1) := by
  intro x hx
  rw [contMDiffWithinAt_iff_target]
  refine ⟨continuous_retract.continuousWithinAt, ?_⟩
  set c := (exists_source (retract x)).choose
  have hxs : (retract x : EuclideanSpace ℝ (Fin 4)) ∈ c.source :=
    (exists_source (retract x)).choose_spec
  have hx1 : x ∈ c.source := by rwa [coe_retract (mem_closedBall_zero_iff.1 hx)] at hxs
  have h2 : ContMDiffWithinAt (𝓡 4) (𝓡 4) ∞ c.coord (closedBall 0 1) x :=
    ((c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hx1)).contMDiffAt).contMDiffWithinAt
  have he : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∈ c.source →
      (extChartAt (𝓡∂ 4) (retract x) ∘ retract) y = c.coord y := fun y hy hys => by
    have hy' := coe_retract (mem_closedBall_zero_iff.1 hy)
    show extChartAt (𝓡∂ 4) (retract x) (retract y) = c.coord y
    rw [show c.coord y = c.coord (retract y) by rw [hy']]
    exact c.chart_apply (retract x) (x := retract y)
      (show val (retract y) ∈ c.source by rw [hy']; exact hys)
  refine h2.congr_of_eventuallyEq ?_ (he x hx hx1)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (c.isOpen_source.mem_nhds hx1)] with y hy hys using he y hy hys

/-- On the ball the differential of the inclusion inverts that of the retraction. -/
theorem mfderiv_val_retract {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1)
    (v : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) (𝓡 4) val (retract x)
      (mfderivWithin (𝓡 4) (𝓡∂ 4) retract (closedBall 0 1) x v) = v := by
  have hu : UniqueMDiffWithinAt (𝓡 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_convex (convex_closedBall 0 1)
        ⟨0, mem_interior.2 ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self one_pos⟩⟩
        x (mem_closedBall_zero_iff.2 hx))
  have hc : MDifferentiableWithinAt (𝓡 4) (𝓡∂ 4) retract (closedBall 0 1) x :=
    (contMDiffOn_retract x (mem_closedBall_zero_iff.2 hx)).mdifferentiableWithinAt (by simp)
  have h := mfderiv_comp_mfderivWithin x ((contMDiff_val (retract x)).mdifferentiableAt (by simp))
    hc hu
  have e : mfderivWithin (𝓡 4) (𝓡 4) (val ∘ retract)
      (closedBall 0 1) x = mfderivWithin (𝓡 4) (𝓡 4) id (closedBall 0 1) x :=
    mfderivWithin_congr (fun y hy => coe_retract (mem_closedBall_zero_iff.1 hy))
      (coe_retract hx)
  rw [e, mfderivWithin_id hu] at h
  exact (DFunLike.congr_fun h v).symm

/-- The differential of the inclusion, as an equivalence. -/
def valEquiv (x : Pt) : TangentSpace (𝓡∂ 4) x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 4) (𝓡 4) val x).toLinearMap
    (bijective_mfderiv_val x)

/-- The retraction takes the standard basis to a positive basis at every point of the ball. -/
theorem exists_positive_basis {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
        (TangentSpace (𝓡∂ 4) (retract x)),
      (∀ i, b (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i) =
        mfderivWithin (𝓡 4) (𝓡∂ 4) retract (closedBall 0 1) x
          (EuclideanSpace.single i (1 : ℝ))) ∧
      b.orientation = orientation.toFun (retract x) := by
  let e := ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm))
  refine ⟨e.map (valEquiv (retract x)).symm, fun i => ?_, ?_⟩
  · rw [Basis.map_apply, LinearEquiv.symm_apply_eq]
    show _ = mfderiv (𝓡∂ 4) (𝓡 4) val (retract x) _
    rw [mfderiv_val_retract hx]
    simp [e]
    rfl
  · rw [Basis.orientation_map, Basis.orientation_reindex]
    rfl

/-- The tangent vector that the inclusion sends to the position vector. -/
def radial (p : Pt) : TangentSpace (𝓡∂ 4) p :=
  (valEquiv p).symm (p : EuclideanSpace ℝ (Fin 4))

/-- The inclusion sends the radial vector to the position vector. -/
theorem mfderiv_val_radial (p : Pt) :
    dVal p (radial p) = (p : EuclideanSpace ℝ (Fin 4)) :=
  (valEquiv p).apply_symm_apply _

/-- The derivative of `1 - ‖q‖²` is at least zero on every vector of the closed half-space. -/
theorem inner_mfderiv_val_nonpos {p : Pt} (hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1)
    {w : TangentSpace (𝓡∂ 4) p} (hw : 0 ≤ (@id (EuclideanSpace ℝ (Fin 4)) w) 0) :
    inner ℝ (p : EuclideanSpace ℝ (Fin 4)) (dVal p w) ≤ (0 : ℝ) := by
  have hn : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun y : EuclideanSpace ℝ (Fin 4) => 1 - ‖y‖ ^ 2)
      (p : EuclideanSpace ℝ (Fin 4)) (-(2 • innerSL ℝ (p : EuclideanSpace ℝ (Fin 4)))) :=
    (((hasStrictFDerivAt_norm_sq _).hasFDerivAt).const_sub 1).hasMFDerivAt
  have hg := hn.comp p ((contMDiff_val p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hmin : IsLocalMinOn (writtenInExtChartAt (𝓡∂ 4) 𝓘(ℝ, ℝ) p
      ((fun y : EuclideanSpace ℝ (Fin 4) => 1 - ‖y‖ ^ 2) ∘ val))
      (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) p p) := by
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id, extChartAt_to_inv, hp]
    have := norm_val_le ((extChartAt (𝓡∂ 4) p).symm z)
    nlinarith [norm_nonneg (((extChartAt (𝓡∂ 4) p).symm z : Pt) : EuclideanSpace ℝ (Fin 4))]
  have hz : (0 : ℝ) ≤ (extChartAt (𝓡∂ 4) p p) 0 := by
    have h : extChartAt (𝓡∂ 4) p p ∈ range (𝓡∂ 4) := mem_range_self _
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hcone : (@id (EuclideanSpace ℝ (Fin 4)) w) ∈
      posTangentConeAt (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) p p) := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    refine (𝓡∂ 4).convex_range.segment_subset (mem_range_self _) ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact add_nonneg hz hw
  have h := hmin.hasFDerivWithinAt_nonneg hg.2 hcone
  have h' : (0 : ℝ) ≤ -(2 • inner ℝ (p : EuclideanSpace ℝ (Fin 4)) (dVal p w)) := h
  rw [nsmul_eq_mul] at h'
  push_cast at h'
  linarith

/-- The coordinate `0` of the radial vector is negative. -/
theorem radial_zero_neg {p : Pt} (hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    (@id (EuclideanSpace ℝ (Fin 4)) (radial p)) 0 < 0 := by
  by_contra h
  have := inner_mfderiv_val_nonpos hp (not_lt.1 h)
  rw [mfderiv_val_radial, real_inner_self_eq_norm_sq, hp] at this
  norm_num at this

/-- The first coordinate of a point of the sphere is zero in its chart. -/
theorem extChartAt_zero {p : Pt} (hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    (extChartAt (𝓡∂ 4) p p) 0 = 0 := by
  have h := (ModelWithCorners.isBoundaryPoint_iff).1 ((isBoundaryPoint_iff p).2 hp)
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
  exact h.symm

/-- An outward vector has positive inner product with the position. -/
theorem inner_pos_of_isOutwardPointing {p : Pt} {ν : TangentSpace (𝓡∂ 4) p}
    (hν : IsOutwardPointing (𝓡∂ 4) p ν) :
    (0 : ℝ) < inner ℝ (p : EuclideanSpace ℝ (Fin 4)) (dVal p ν) := by
  have hp := (isBoundaryPoint_iff p).1 hν.1
  obtain ⟨ε, hε, h⟩ := hν.2
  have hν0 : (@id (EuclideanSpace ℝ (Fin 4)) ν) 0 < 0 := by
    have := h (ε / 2) (by positivity) (by linarith)
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at this
    have := this.out
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, extChartAt_zero hp] at this
    nlinarith
  set a : ℝ := (@id (EuclideanSpace ℝ (Fin 4)) ν) 0 /
    (@id (EuclideanSpace ℝ (Fin 4)) (radial p)) 0 with ha
  have hr := radial_zero_neg hp
  have hapos : 0 < a := div_pos_of_neg_of_neg hν0 hr
  have hw : (@id (EuclideanSpace ℝ (Fin 4)) (a • radial p - ν)) 0 = 0 := by
    show a * (@id (EuclideanSpace ℝ (Fin 4)) (radial p)) 0 -
      (@id (EuclideanSpace ℝ (Fin 4)) ν) 0 = 0
    rw [ha, div_mul_cancel₀ _ hr.ne, sub_self]
  have hle := inner_mfderiv_val_nonpos hp hw.ge
  have he : dVal p (a • radial p - ν) = a • (p : EuclideanSpace ℝ (Fin 4)) - dVal p ν := by
    erw [map_sub, map_smul, mfderiv_val_radial]
  rw [he, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp] at hle
  nlinarith

/-- The radial vector at a point of the sphere points outward. -/
theorem isOutwardPointing_radial {p : Pt} (hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    IsOutwardPointing (𝓡∂ 4) p (radial p) := by
  refine ⟨(isBoundaryPoint_iff p).2 hp, 1, one_pos, fun t ht _ => ?_⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rw [mem_ofPred_eq]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, extChartAt_zero hp]
  nlinarith [radial_zero_neg hp]

/-- The inverse stereographic projection into the boundary of the ball. -/
def chart (x : EuclideanSpace ℝ (Fin 3)) : Pt :=
  ⟨Knot.stereoInv x, sphere_subset_closedBall (Knot.stereoInv x).2⟩

/-- The chart is the retraction of the projection. -/
theorem retract_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    retract (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) = chart x :=
  Subtype.ext (coe_retract (mem_sphere_zero_iff_norm.1 (Knot.stereoInv x).2).le)

/-- The chart is smooth. -/
theorem contMDiff_chart : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ chart := fun x =>
  DomainChart.contMDiffAt_of_comp_val exists_source (𝓡 3) chart x
    Knot.contDiff_coe_stereoInv.contMDiff.contMDiffAt

/-- The chart followed by the inclusion has the differential of the projection. -/
theorem mfderiv_val_chart (x v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ 4) (𝓡 4) val (chart x)
      (mfderiv (𝓡 3) (𝓡∂ 4) chart x v) =
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) x v := by
  have h := mfderiv_comp x ((contMDiff_val (chart x)).mdifferentiableAt (by simp))
    ((contMDiff_chart x).mdifferentiableAt (by simp))
  rw [← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun h v).symm

/-- The chart is injective. -/
theorem chart_injective : Function.Injective chart := fun _ _ h =>
  Knot.stereoInv_injective (Subtype.ext (congrArg (fun q : Pt => (q : EuclideanSpace ℝ (Fin 4))) h))

/-- The chart is an immersion. -/
theorem mfderiv_chart_injective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) chart x) := fun v w h => by
  apply Knot.fderiv_coe_stereoInv_injective x
  refine ((mfderiv_val_chart x v).symm.trans ?_).trans (mfderiv_val_chart x w)
  exact congrArg _ h

/-- The position followed by the images of the coordinate vectors of `ℝ³` is positive. -/
theorem det_chart_frame_pos (x : EuclideanSpace ℝ (Fin 3)) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : (0 : ℝ) < inner ℝ (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) z) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons z fun i => fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single i (1 : ℝ))) := by
  set P : EuclideanSpace ℝ (Fin 4) := ↑(Knot.stereoInv x)
  set D := fderiv ℝ
    (fun y : EuclideanSpace ℝ (Fin 3) => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) x with hD
  set r : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun i => D (EuclideanSpace.single i (1 : ℝ))
  set g := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det.curryLeft
  have hP : inner ℝ P P = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (Knot.stereoInv x).2, one_pow]
  obtain ⟨u, hu⟩ := Knot.exists_fderiv_stereoInv_eq x (v := z - inner ℝ P z • P)
    (by rw [inner_sub_right, inner_smul_right, hP, mul_one, sub_self])
  have hr : ∀ i, g (r i) r = 0 := fun i =>
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det).map_eq_zero_of_eq _
      (by rw [Fin.cons_zero, Fin.cons_succ]) (Fin.succ_ne_zero i).symm
  have hu' : D u = ∑ i, u i • r i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
    simp [r]
  obtain ⟨J, hJ, hdet⟩ := Knot.det_stereoInv_frame x
  have hz' : z = inner ℝ P z • P + D u := by rw [hu]; abel
  let G : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
    { toFun := fun w => g w r
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  have hg : g z r = inner ℝ P z * g P r := by
    show G z = inner ℝ P z * G P
    have hr' : ∀ i, G (r i) = 0 := hr
    conv_lhs => rw [hz', map_add, map_smul, hu', map_sum]
    simp only [map_smul, hr', mul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul]
  have hgP : g P r = J := by
    rw [show g P r = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Matrix.vecCons P r) from rfl,
      Basis.det_apply, ← Matrix.det_transpose]
    have h := hdet (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1)
    rw [show (Matrix.of ![(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp,
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)).ofLp,
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp]) = (1 : Matrix (Fin 3) (Fin 3) ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.det_one, mul_one] at h
    rw [← h]
    congr 1
    ext i j
    fin_cases i <;> simp [Basis.toMatrix_apply, r, P, D]
  show 0 < g z r
  rw [hg, hgP]
  exact mul_pos hz hJ

/-- An outward vector followed by the images of the coordinate vectors is a positive basis. -/
theorem exists_positive_chart_basis (x : EuclideanSpace ℝ (Fin 3))
    {ν : TangentSpace (𝓡∂ 4) (chart x)} (hν : IsOutwardPointing (𝓡∂ 4) (chart x) ν) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) (chart x)),
      (∀ i, b (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i) =
        (Fin.cons ν fun j => mfderiv (𝓡 3) (𝓡∂ 4) chart x (EuclideanSpace.single j (1 : ℝ)) :
          Fin 4 → TangentSpace (𝓡∂ 4) (chart x)) i) ∧
      b.orientation = orientation.toFun (chart x) := by
  have hpos := det_chart_frame_pos x (z := dVal (chart x) ν)
    (inner_pos_of_isOutwardPointing hν)
  set v : Fin 4 → EuclideanSpace ℝ (Fin 4) := Fin.cons (dVal (chart x) ν) fun i => fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single i (1 : ℝ)) with hv
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb := (e.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hpos.ne')
  let c := Basis.mk hb.1 hb.2.ge
  have hc : c.orientation = e.orientation :=
    ((e.orientation_eq_iff_det_pos c).2 (by rwa [Basis.coe_mk])).symm
  refine ⟨(c.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).map
    (valEquiv (chart x)).symm, fun i => ?_, ?_⟩
  · rw [Basis.map_apply, LinearEquiv.symm_apply_eq, Basis.reindex_apply]
    simp only [c, Basis.coe_mk, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact (mfderiv_val_chart x _).symm
  · rw [Basis.orientation_map, Basis.orientation_reindex, hc]
    rfl

/-- The image of the chart is the sphere without the north pole. -/
theorem range_chart :
    range chart = (𝓡∂ 4).boundary Pt \ {retract (EuclideanSpace.single 3 1)} := by
  have hn : (retract (EuclideanSpace.single 3 1) : EuclideanSpace ℝ (Fin 4)) =
      EuclideanSpace.single 3 1 := coe_retract (by simp)
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(isBoundaryPoint_iff _).2 (mem_sphere_zero_iff_norm.1 (Knot.stereoInv x).2), fun h => ?_⟩
    refine Knot.stereoInv_apply_three_ne_one x ?_
    rw [show (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 from
      (congrArg Subtype.val (mem_singleton_iff.1 h)).trans hn]
    simp
  · rintro ⟨hb, hne⟩
    let y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨q.1, mem_sphere_zero_iff_norm.2 ((isBoundaryPoint_iff q).1 hb)⟩
    have hy : y ≠ Knot.spherePole := fun h => hne (mem_singleton_iff.2 (Subtype.ext
      ((congrArg Subtype.val h).trans hn.symm)))
    exact ⟨Knot.stereoProj y, Subtype.ext
      (congrArg Subtype.val (Knot.stereoInv_stereoProj_of_ne_spherePole hy) :)⟩

/-- The retraction is injective on the ball. -/
theorem injOn_retract : InjOn retract (closedBall 0 1) := fun x hx y hy h => by
  rw [← coe_retract (mem_closedBall_zero_iff.1 hx), ← coe_retract (mem_closedBall_zero_iff.1 hy), h]

/-- The retraction takes the ball onto all points. -/
theorem image_retract : retract '' closedBall 0 1 = univ :=
  eq_univ_of_forall fun q =>
    ⟨q.1, q.2, Subtype.ext (coe_retract (mem_closedBall_zero_iff.1 q.2))⟩

/-- The link of `ℝ³` carried to the boundary sphere by the chart. -/
def link {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Knot.Link (𝓡∂ 4) Pt n :=
  K.map chart contMDiff_chart chart_injective mfderiv_chart_injective

/-- Its values. -/
theorem link_apply {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    link K i t = chart (K i t) :=
  rfl

/-- It lies in the boundary. -/
theorem link_subset_boundary {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (link K).carrier ⊆ (𝓡∂ 4).boundary Pt := by
  rw [link, Knot.Link.carrier_map]
  rintro _ ⟨x, -, rfl⟩
  exact (range_chart ▸ mem_range_self x : chart x ∈ (𝓡∂ 4).boundary Pt \ _).1

/-- It misses the north pole. -/
theorem pole_notMem_link {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    retract (EuclideanSpace.single 3 1) ∉ (link K).carrier := by
  rw [link, Knot.Link.carrier_map]
  rintro ⟨x, -, hx⟩
  exact (range_chart ▸ mem_range_self x :
    chart x ∈ (𝓡∂ 4).boundary Pt \ {retract (EuclideanSpace.single 3 1)}).2 hx

/-- The north pole is a boundary point. -/
theorem pole_mem_boundary : retract (EuclideanSpace.single 3 1) ∈ (𝓡∂ 4).boundary Pt :=
  (isBoundaryPoint_iff _).2 (by rw [coe_retract (by simp)]; simp)

/-- A basis of the orientation of the ball has positive determinant in the space. -/
theorem det_pos_of_positive_basis {p : Pt}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) p)}
    {v : Fin 4 → TangentSpace (𝓡∂ 4) p}
    (hv : ∀ i, b (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i) = v i)
    (ho : b.orientation = orientation.toFun p) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det fun i => dVal p (v i) := by
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let c := (b.map (valEquiv p)).reindex σ
  have hc : (fun i => dVal p (v i)) = ⇑c := funext fun i => by
    rw [← hv i]
    simp [c, σ]
    rfl
  have ho' : b.orientation =
      _root_.Orientation.map _ (valEquiv p).symm (e.reindex σ.symm).orientation := by
    rw [ho, Basis.orientation_reindex]
    rfl
  have he : c.orientation = e.orientation := by
    simp only [c, Basis.orientation_reindex, Basis.orientation_map, ho']
    simp only [← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    ext i
    simp [σ]
  rw [hc]
  exact (e.orientation_eq_iff_det_pos c).1 he.symm

/-- The reversed orientation differs. -/
theorem neg_orientation_ne (p : Pt) : (-orientation).toFun p ≠ orientation.toFun p :=
  Module.Ray.ne_neg_self _ |>.symm

end FoamCat.UnitBall

end
