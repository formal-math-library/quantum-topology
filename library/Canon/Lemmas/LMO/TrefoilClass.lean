/-
The element `Ω_1` of the trefoil with framing one.
-/
import Canon.LMO.Universal
import Canon.Lemmas.Kontsevich.FinalDegreeTwo
import Canon.Lemmas.LMO.TruncatedUnit
import Canon.Lemmas.LMO.UnknotClass

/-!
# The element `Ω_1` of the trefoil with framing one

The term of degree two of the Kontsevich integral of the left-handed trefoil gives that of the
modified framed integral. So the class `[ι_1(Ž)]` of the trefoil with framing `1` is `-1 - 7θ/16`
for the theta graph `θ`, against `-1 + θ/16` for the unknot, and `Ω_1` of the trefoil is
`1 + θ/2`.

## Main results

* `LMO.iotaClass_framedTrefoil`: the class of the trefoil with framing `1`.
* `LMO.topPart_omega_framedTrefoil`: the part of degree one of its `Ω_1` is `θ/2`.
-/

open scoped Manifold

noncomputable section

namespace LMO

open ChordDiagram Kontsevich Knot

/-- The left-handed trefoil with framing `1`. -/
def framedTrefoil : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := leftTrefoil
  framing := fun _ => 1

/-- The modified integral of the trefoil is its final framed integral times `ν`. -/
theorem modifiedIntegral_framedTrefoil_eq_mul :
    modifiedIntegral framedTrefoil =
      finalFramedIntegral leftTrefoil (fun _ => 1) * Ring.inverse (framedIntegral hump 0) := by
  rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse (L := framedTrefoil) isMorse_leftTrefoil,
    mul_comm]
  rfl

/-- The term of degree two of the modified integral of the trefoil with framing `1`. -/
theorem modifiedIntegral_framedTrefoil_apply_two :
    (modifiedIntegral framedTrefoil 2 : Space ℂ 1) =
      (11 / 12 : ℂ) • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) -
        (19 / 24 : ℂ) • Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  have hν0 := inverse_framedIntegral_hump_apply_zero
  have hν1 := inverse_framedIntegral_hump_apply_one
  have hF : (framedIntegral leftTrefoil (fun _ => 1) 2 : Space ℂ 1) =
      (13 / 12 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) -
          Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) +
        (1 / 8 : ℂ) • Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
    rw [framedIntegral_eq_mul, Space.Completed.mul_apply_two, framedIntegral.expTheta_apply_zero,
      framedIntegral.expTheta_apply_one, framedIntegral.expTheta_apply_two, sq_of_oneChord]
    change unframedSection ℂ 1 (integral leftTrefoil 0) * _ +
      unframedSection ℂ 1 (integral leftTrefoil 1) * _ +
        unframedSection ℂ 1 (integral leftTrefoil 2) * 1 = _
    rw [integral_knot_apply_zero, integral_knot_apply_one, unframedSection_one, map_zero, zero_mul,
      add_zero, one_mul, mul_one, integral_leftTrefoil_apply_two, map_smul, unframedSection_cross,
      add_comm]
    congr 2
    norm_num
  rw [modifiedIntegral_framedTrefoil_eq_mul, finalFramedIntegral_eq_mul, numCritical_leftTrefoil,
    mul_assoc, ← pow_succ, show 6 / 2 + 1 = 2 + 2 from rfl, pow_add, pow_two]
  simp only [Space.Completed.mul_apply_two, Space.Completed.mul_apply_one,
    Space.Completed.mul_apply_zero, framedIntegral_apply_zero, hν0, hν1, hF,
    inverse_framedIntegral_hump_apply_two, mul_zero, add_zero, one_mul, mul_one]
  module

/-- The class `[ι_1(Ž)]` of the trefoil with framing `1`. -/
theorem iotaClass_framedTrefoil :
    omega.iotaClass ℂ 1 (modifiedIntegral framedTrefoil) =
      Jacobi.Space.Truncated.mk ℂ 1
        ((-1 : ℂ) • 1 + (-7 / 16 : ℂ) • Jacobi.Diagram.theta.cls ℂ) := by
  change Jacobi.Space.Truncated.mk ℂ 1 (∑ d ∈ Finset.range 3,
    iota.withLoop ℂ (-2 * ((1 : ℕ) : ℂ)) 1 1 (modifiedIntegral framedTrefoil d)) = _
  have ha : algebraMap ℚ ℂ (1 / 6) = (1 / 6 : ℂ) := by norm_num
  have hb : algebraMap ℚ ℂ (-1 / 3) = (-1 / 3 : ℂ) := by norm_num
  have h1 : (modifiedIntegral framedTrefoil 1 : Space ℂ 1) =
      (1 / 2 : ℂ) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
    rw [modifiedIntegral_framedTrefoil_eq_mul, finalFramedIntegral_mul_inverse_apply_one,
      Int.cast_one]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iota_eq_zero_of_mem_degree_zero ℂ _ 0 (modifiedIntegral framedTrefoil 0).2, h1,
    modifiedIntegral_framedTrefoil_apply_two, map_smul, map_sub, map_smul, map_smul,
    iota_one_theta, iota_one_side, iota_one_cross, ha, hb]
  congr 1
  push_cast
  module

/-- The part of degree one of `Ω_1` of the trefoil with framing `1` is half of the theta graph. -/
theorem topPart_omega_framedTrefoil :
    omegaSeries.topPart ℂ 1 (omega 1 framedTrefoil) =
      (1 / 2 : ℂ) • Jacobi.Diagram.theta.cls ℂ := by
  have hθ := theta_mem_trivalentPart_two
  have h : omega 1 framedTrefoil =
      Ring.inverse (omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot 1))) *
        omega.iotaClass ℂ 1 (modifiedIntegral framedTrefoil) := by
    have h : (0 : ℝ) < (framedTrefoil.framing 0 : ℝ) := Int.cast_pos.2 one_pos
    unfold omega
    rw [linkingMatrix_map_fin_one, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
      Fintype.card_subtype, Fintype.card_subtype]
    simp [h, not_lt.2 h.le]
  have h1 : omega 1 framedTrefoil = Jacobi.Space.Truncated.mk ℂ 1
      ((1 : ℂ) • 1 + (1 / 2 : ℂ) • Jacobi.Diagram.theta.cls ℂ) := by
    rw [h, Ring.inverse_mul_eq_iff_eq_mul _ _ _ (isUnit_iotaClass_unknot_of_sq_eq_one 1 (by simp)),
      iotaClass_framedTrefoil, iotaClass_unknot_of_sq_eq_one 1 (by simp),
      Jacobi.Space.Truncated.mk_add_mul_mk_add ℂ (by norm_num) _ _
        (Submodule.smul_mem _ _ hθ) (Submodule.smul_mem _ _ hθ)]
    congr 1
    push_cast
    module
  rw [h1, omegaSeries.topPart_mk, map_add, map_smul, map_smul,
    Jacobi.Space.vertexProj_of_mem_ne ℂ (by norm_num : (0 : ℕ) ≠ 2 * 1)
      (Jacobi.Space.one_mem_trivalentPart ℂ), smul_zero, zero_add,
    Jacobi.Space.vertexProj_of_mem ℂ (2 * 1) hθ]

end LMO

end
