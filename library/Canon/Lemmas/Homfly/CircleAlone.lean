/-
A lone circle and a lone diagram in the skein of the crossing and curl relations.
-/
import Canon.Lemmas.FurtherTheory.CrossingCurl.AnnulusCore
import Canon.Lemmas.FurtherTheory.CrossingCurl.PlaneBasis

/-!
# The circle alone in the skein of the crossing and curl relations

Aiston and Morton define the skein of a planar surface over `ℤ[x^±1, v^±1, z^±1]` by the crossing
and curl relations and state two consequences for any diagram `D`: a null-homotopic circle beside
`D` counts `(v⁻¹ - v) / z`, and in the plane `D` is a multiple of the empty diagram.  Read literally, with no condition on `D`,
both fail: for the first `D` may be empty, for the second `D` may be one circle.

## Main results

* `Homfly.CrossingCurlSkein.not_forall_circle`: the first claim fails over every surface with an
  interior point.
* `Homfly.CrossingCurlSkein.not_forall_smul_empty`: the second claim fails.
-/

noncomputable section

namespace Homfly.CrossingCurlSkein

open Set Metric FurtherTheory.CrossingCurl

/-- The map of space that shrinks by `c` about the origin and moves it onto the point `w` of the
plane. -/
def diskChart (w : ℂ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w.re, w.im, 0] + c • p

/-- Its shadow. -/
theorem shadow_diskChart (w : ℂ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shadow (diskChart w c p) = w + c * shadow p := by
  apply Complex.ext <;> simp [shadow, diskChart]

/-- It is smooth, injective and keeps the orientation. -/
theorem diskChart_props (w : ℂ) {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ ⊤ (diskChart w c) ∧ Function.Injective (diskChart w c) ∧
      ∀ p, 0 < (fderiv ℝ (diskChart w c) p).det := by
  refine ⟨contDiff_const.add (contDiff_id.const_smul _), fun p q h => ?_, fun p => ?_⟩
  · simpa [diskChart, hc.ne'] using h
  · have e : fderiv ℝ (diskChart w c) p = c • ContinuousLinearMap.id ℝ _ :=
      (((hasFDerivAt_id p).const_smul c).const_add _).fderiv
    rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp [hc]

/-- Over a surface with an interior point there is a chart that shows nothing in the empty diagram
and a circle in another diagram, which agrees with it outside. -/
theorem exists_circle_alone {F : Set ℂ} (hF : (interior F).Nonempty) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (O : ClosedLink F),
      IsChartIn (thickening F) φ ∧ ShowsPicture φ ∅ (ClosedLink.empty F) ∧
      ShowsPicture φ trivialCircle O ∧ AgreeOff φ (ClosedLink.empty F) O ∧ O.1.points ≠ ∅ := by
  obtain ⟨w, hw⟩ := hF
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 isOpen_interior w hw
  obtain ⟨hsm, hinj, hdet⟩ := diskChart_props w (by positivity : 0 < r / 10)
  have hmem : ∀ p, ‖shadow p‖ ≤ 6 → diskChart w (r / 10) p ∈ thickening F := fun p hp => by
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [shadow_diskChart, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hE : IsEmbeddingFamily (fun _ : Fin 1 => ball (0 : ℂ) 2) F fun _ => diskChart w (r / 10) :=
    ⟨fun _ => (hsm.of_le le_top).contDiffOn,
      fun _ p _ => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet p),
      fun i j p _ q _ h => ⟨Subsingleton.elim _ _, hinj h⟩, fun _ p hp =>
        hmem p ((mem_ball_zero_iff.1 (interior_subset hp)).le.trans (by norm_num))⟩
  let D : Fin 1 → FramedCurves := fun _ => PlaneCircle.circle
  let O : ClosedLink F := ⟨pushUnion (fun _ => diskChart w (r / 10)) D,
    hE.isSurfaceTangle_pushUnion fun _ => isSurfaceTangle_circle_ball⟩
  have hO : O.1.points = pushPoints (diskChart w (r / 10)) '' PlaneCircle.circle.points :=
    (hE.points_pushUnion (D := D) fun _ => isSurfaceTangle_circle_ball).trans
      (by simp [D, iUnion_const])
  have hin : O.1.points ⊆ Prod.fst ⁻¹' (diskChart w (r / 10) '' Skein.standardBall) := by
    rw [hO]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.1, PlaneCircle.mem_standardBall_of_mem_points hq, rfl⟩
  have he : (ClosedLink.empty F).1.points = ∅ := (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩
  refine ⟨diskChart w (r / 10), O, ⟨⟨(hsm.of_le le_top).contMDiff,
    fun p => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet p), hinj.injOn⟩, ?_⟩,
    ?_, ?_, ?_, fun h => one_ne_zero ((AxisStrands.points_eq_empty_iff _).1 h).2⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hmem p ((Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (hp 0) (hp 1)).trans (by norm_num)))
  · show _ ∩ _ = _
    rw [he]
    simp
  · show _ ∩ _ = _
    rw [inter_eq_left.2 hin, hO, PlaneCircle.points_circle]
    exact congrArg _ (inter_eq_left.2 fun q hq =>
      PlaneCircle.mem_standardBall_of_mem_points (PlaneCircle.points_circle.symm ▸ hq)).symm
  · show _ \ _ = _ \ _
    rw [he, empty_sdiff, sdiff_eq_empty.2 hin]

/-- Where `v⁻¹ ≠ v`, a link with a point is not `(v⁻¹ - v) / z` times the empty diagram. -/
theorem mk_ne_smul_empty {R : Type*} [CommRing R] {x v z : Rˣ} (hv : (↑v⁻¹ : R) ≠ v) {F : Set ℂ}
    {O : ClosedLink F} (hO : O.1.points ≠ ∅) :
    mk x v (z : R) O ≠ (↑z⁻¹ * ((↑v⁻¹ : R) - v)) • mk x v z (ClosedLink.empty F) := fun h => by
  have h' := congrArg (emptyCoefficient F x v (z : R)) h
  rw [map_smul, emptyCoefficient_mk, emptyCoefficient_mk, if_neg hO,
    if_pos ((AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩), smul_eq_mul, mul_one] at h'
  exact hv (sub_eq_zero.1 ((Units.mul_right_eq_zero _).1 h'.symm))

/-- The variable `x` of `ℤ[x^±1, v^±1, z^±1]`. -/
abbrev varx : LaurentThreeˣ := monomialUnit (1, 0, 0)

/-- The variable `v` of `ℤ[x^±1, v^±1, z^±1]`. -/
abbrev varv : LaurentThreeˣ := monomialUnit (0, 1, 0)

/-- The variable `z` of `ℤ[x^±1, v^±1, z^±1]`. -/
abbrev varz : LaurentThreeˣ := monomialUnit (0, 0, 1)

/-- **The value of a circle is no consequence of the two relations.**  Over `ℤ[x^±1, v^±1, z^±1]`
and every surface with an interior point it is false that for any diagram `D` the diagram `D ⊔ O`
with a null-homotopic circle `O` is `(v⁻¹ - v) / z` times `D`: it fails for the empty one. -/
theorem not_forall_circle {F : Set ℂ} (hF : (interior F).Nonempty) :
    ¬ ∀ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (D D' : ClosedLink F),
      IsChartIn (thickening F) φ → ShowsPicture φ ∅ D → ShowsPicture φ trivialCircle D' →
      AgreeOff φ D D' → mk varx varv (varz : LaurentThree) D' =
        (↑varz⁻¹ * ((↑varv⁻¹ : LaurentThree) - varv)) • mk varx varv varz D := fun h => by
  obtain ⟨φ, O, h₁, h₂, h₃, h₄, hO⟩ := exists_circle_alone hF
  exact mk_ne_smul_empty (sub_ne_zero.1 isRegular_loop.ne_zero) hO (h φ _ O h₁ h₂ h₃ h₄)

/-- **A diagram of the plane need not be a multiple of the empty one** in the module of the two
relations over `ℤ[x^±1, v^±1, z^±1]`: one circle is not. -/
theorem not_forall_smul_empty : ¬ ∀ D : ClosedLink (univ : Set ℂ), ∃ c : LaurentThree,
    mk varx varv (varz : LaurentThree) D = c • mk varx varv varz (ClosedLink.empty univ) :=
  fun h => by
  obtain ⟨c, hc⟩ := h flatCircle
  obtain ⟨e, hE, hC⟩ := exists_planeBasis varx varv varz.isUnit
  have := congrArg e hc
  rw [map_smul, hE, hC] at this
  simpa using congrArg Prod.snd this

end Homfly.CrossingCurlSkein
