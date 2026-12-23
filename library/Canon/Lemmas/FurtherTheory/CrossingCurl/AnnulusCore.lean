/-
The core of the annulus and a small circle inside it in the skein of the two relations.
-/
import Canon.Lemmas.Homfly.Annulus.CoreNotTrivial
import Canon.Lemmas.Homfly.CrossingCurlForms
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.Homfly.SkeinPush

/-!
# The core of the annulus is no contractible circle

A small flat circle inside the annulus bounds a disc there, so the circle relation gives it a
scalar in the closed skein, where the core circle is no multiple of the empty diagram. So in the
skein of the two relations the core is no combination of the empty diagram and the small circle.

## Main results

* `FurtherTheory.CrossingCurl.exists_smallCircle`: the small circle and this independence.
-/

noncomputable section

namespace FurtherTheory.CrossingCurl

open Set Homfly Metric
open scoped ContDiff

/-- The map of space that shrinks by ten about the origin and moves it onto the point `3 / 2` of
the plane. -/
def coreChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2, 0, 0] + (1 / 10 : ℝ) • p

/-- The points with horizontal coordinates at most `3` go into the thickened annulus. -/
theorem coreChart_mem {p : EuclideanSpace ℝ (Fin 3)} (h₀ : |p 0| ≤ 3) (h₁ : |p 1| ≤ 3) :
    coreChart p ∈ thickening Annulus.region := by
  rw [Annulus.mem_thickening_region, Annulus.norm_shadow]
  obtain ⟨a, b⟩ := abs_le.1 h₀
  obtain ⟨c, d⟩ := abs_le.1 h₁
  have e₀ : coreChart p 0 = 3 / 2 + p 0 / 10 := by simp [coreChart]; ring
  have e₁ : coreChart p 1 = p 1 / 10 := by simp [coreChart]; ring
  rw [e₀, e₁, Real.lt_sqrt zero_le_one, Real.sqrt_lt' two_pos]
  constructor <;> nlinarith

/-- The shrinking map is an oriented cube over the annulus. -/
theorem isChartIn_coreChart : IsChartIn (thickening Annulus.region) coreChart := by
  refine ⟨⟨(contDiff_const.add (contDiff_id.const_smul _)).contMDiff,
    fun p => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_,
    fun p _ q _ h => ?_⟩, ?_⟩
  · have e : fderiv ℝ coreChart p = (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ _ :=
      (((hasFDerivAt_id p).const_smul (1 / 10 : ℝ)).const_add _).fderiv
    rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp
  · simpa [coreChart] using h
  · rintro _ ⟨p, hp, rfl⟩
    exact coreChart_mem (hp 0) (hp 1)

/-- It embeds the thickened disc of radius `2` into the thickened annulus. -/
theorem isEmbeddingFamily_coreChart :
    IsEmbeddingFamily (fun _ : Fin 1 => ball (0 : ℂ) 2) Annulus.region (fun _ => coreChart) := by
  refine ⟨fun _ => (contDiff_const.add (contDiff_id.const_smul _)).contDiffOn,
    fun _ p _ => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_,
    fun i j p _ q _ h => ⟨Subsingleton.elim _ _, by simpa [coreChart] using h⟩,
    fun _ p hp => ?_⟩
  · have e : fderiv ℝ coreChart p = (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ _ :=
      (((hasFDerivAt_id p).const_smul (1 / 10 : ℝ)).const_add _).fderiv
    rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp
  · have h : ‖shadow p‖ < 2 := mem_ball_zero_iff.1 (interior_subset hp)
    exact coreChart_mem ((Complex.abs_re_le_norm (shadow p)).trans (by linarith))
      ((Complex.abs_im_le_norm (shadow p)).trans (by linarith))

/-- The flat unit circle lies in the disc of radius `2`. -/
theorem isSurfaceTangle_circle_ball : IsSurfaceTangle (ball (0 : ℂ) 2) ∅ ∅ PlaneCircle.circle := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, -, -, a₈, a₉, a₁₀⟩ := PlaneCircle.isSurfaceTangle_circle
  refine ⟨a₁, a₂, a₃, a₄, a₅, fun i => i.elim0, fun j t => ?_, a₈, a₉, a₁₀⟩
  show shadow _ ∈ interior (ball (0 : ℂ) 2)
  rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
  refine lt_of_le_of_lt (le_of_eq ?_) one_lt_two
  show ‖shadow (Knot.unknotCurve (2 * Real.pi * t))‖ = 1
  simp [Annulus.norm_shadow, Knot.unknotCurve]

/-- A small circle inside the annulus, drawn in a chart there beside nothing; the core is no
combination of it and the empty diagram in the skein of the two relations over `ℚ` at `x = 1`,
`v = 2` and `z = 3 / 2`. -/
theorem exists_smallCircle :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (O : ClosedLink Annulus.region),
      IsChartIn (thickening Annulus.region) φ ∧ ShowsPicture φ trivialCircle O ∧
      AgreeOff φ (ClosedLink.empty Annulus.region) O ∧
      ∀ a b : ℚ,
        CrossingCurlSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ) Annulus.coreCircle ≠
          a • CrossingCurlSkein.mk 1 (Units.mk0 2 two_ne_zero) (3 / 2)
              (ClosedLink.empty Annulus.region) +
            b • CrossingCurlSkein.mk 1 (Units.mk0 2 two_ne_zero) (3 / 2) O := by
  let D : Fin 1 → FramedCurves := fun _ => PlaneCircle.circle
  let O : ClosedLink Annulus.region := ⟨pushUnion (fun _ => coreChart) D,
    isEmbeddingFamily_coreChart.isSurfaceTangle_pushUnion fun _ => isSurfaceTangle_circle_ball⟩
  have hO : O.1.points = pushPoints coreChart '' PlaneCircle.circle.points :=
    (isEmbeddingFamily_coreChart.points_pushUnion (D := D)
      fun _ => isSurfaceTangle_circle_ball).trans (by simp [D, iUnion_const])
  have hin : O.1.points ⊆ Prod.fst ⁻¹' (coreChart '' Skein.standardBall) := by
    rw [hO]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.1, PlaneCircle.mem_standardBall_of_mem_points hq, rfl⟩
  have he : (ClosedLink.empty Annulus.region).1.points = ∅ :=
    (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩
  have hs : ShowsPicture coreChart trivialCircle O := by
    show _ ∩ _ = _
    rw [inter_eq_left.2 hin, hO, PlaneCircle.points_circle]
    exact congrArg _ (inter_eq_left.2 fun q hq =>
      PlaneCircle.mem_standardBall_of_mem_points (PlaneCircle.points_circle.symm ▸ hq)).symm
  have ha : AgreeOff coreChart (ClosedLink.empty Annulus.region) O := by
    show _ \ _ = _ \ _
    rw [he, empty_sdiff, sdiff_eq_empty.2 hin]
  refine ⟨coreChart, O, isChartIn_coreChart, hs, ha, fun a b h => ?_⟩
  -- in the closed skein the small circle is `-1` times the empty diagram
  have hrel : (3 / 2 : ℚ) • ClosedSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2) O =
      (-(3 / 2) : ℚ) • ClosedSkein.mk 1 (Units.mk0 2 two_ne_zero) (3 / 2)
        (ClosedLink.empty Annulus.region) := by
    have hk : ((↑(Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚ) - (Units.mk0 2 two_ne_zero : ℚˣ)) •
          CrossingCurlSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2)
            (ClosedLink.empty Annulus.region) -
        (3 / 2 : ℚ) • CrossingCurlSkein.mk 1 (Units.mk0 2 two_ne_zero) (3 / 2) O ∈
        LinearMap.ker (CrossingCurlSkein.toClosedSkein Annulus.region (1 : ℚˣ)
          (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ)) := by
      rw [CrossingCurlSkein.ker_toClosedSkein]
      refine Submodule.subset_span ⟨coreChart, ClosedLink.empty _, O, isChartIn_coreChart, ?_,
        hs, ha, rfl⟩
      show _ ∩ _ = _
      rw [he]
      simp
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, CrossingCurlSkein.toClosedSkein_mk,
      CrossingCurlSkein.toClosedSkein_mk, sub_eq_zero] at hk
    rw [← hk]
    norm_num
  have h' := congrArg (CrossingCurlSkein.toClosedSkein Annulus.region (1 : ℚˣ)
    (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ)) h
  have hO' : ClosedSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ) O =
      (-1 : ℚ) • ClosedSkein.mk 1 (Units.mk0 2 two_ne_zero) (3 / 2)
        (ClosedLink.empty Annulus.region) :=
    smul_right_injective _ (show (3 / 2 : ℚ) ≠ 0 by norm_num)
      (hrel.trans (by simp only [smul_smul]; norm_num))
  rw [map_add, map_smul, map_smul, CrossingCurlSkein.toClosedSkein_mk,
    CrossingCurlSkein.toClosedSkein_mk, CrossingCurlSkein.toClosedSkein_mk, hO', smul_smul,
    ← add_smul] at h'
  exact Annulus.mk_coreCircle_ne_smul_empty _ h'

end FurtherTheory.CrossingCurl
