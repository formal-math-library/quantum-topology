/-
The class `[ι_1(Ž(U_ε))]` of the unknot with framing `ε = ±1`, and parts of degree one.
-/
import Canon.LMO.Invariant
import Canon.Lemmas.LMO.Iota
import Canon.Lemmas.LMO.PairClosure
import Canon.Lemmas.Kontsevich.HumpDegreeTwo
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.FurtherNotions.ModifiedIntegral

/-!
# The class of the unknot with framing `±1` in `A(∅)/D_{>1}`

The normalisation of the elements `Ω_n` of Le, Murakami and Ohtsuki divides by the classes
`[ι_n(Ž(U_±))]` of the unknots with framings `1` and `-1`. For `n = 1` these classes are
`∓1 + θ/16`, where `θ` is the theta graph. The value needs the modified framed Kontsevich
integral of the hump up to its term of degree two, which is computed here from the term of degree
two of the framed integral of the hump with framing zero.

## Main results

* `Kontsevich.framedIntegral_hump_framing_apply_two`: the term of degree two of the framed
  integral of the hump with any framing number.
* `LMO.modifiedIntegral_unknot_apply_two`: the term of degree two of `Ž(U_ε)`.
* `LMO.iotaClass_unknot_of_sq_eq_one`: `[ι_1(Ž(U_ε))] = -ε + θ/16` for `ε = ±1`.
* `LMO.isUnit_iotaClass_unknot_of_sq_eq_one`: this class is invertible.
* `LMO.linkingMatrix_map_fin_one`: the real linking matrix of a framed knot is its framing.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The term of degree two of `exp (z Θ)` is `z² / 2 Θ²`. -/
theorem framedIntegral.expTheta_apply_two (z : ℂ) :
    (framedIntegral.expTheta z 2 : Space ℂ 1)
      = (z ^ 2 / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2 := by
  change (z ^ 2 / ((2 : ℕ).factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2
    = _
  rw [Nat.factorial_two, Nat.cast_ofNat]

/-- The diagram `Θ²` of two chords side by side is the square of the diagram `Θ` with one
chord. -/
theorem sq_of_oneChord :
    Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2
      = Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  rw [pow_two, Space.mul_eq_connectedSum, Space.connectedSum_of_mk_eq_of]
  congr 1
  decide

/-- The term of degree two of the framed integral of the hump with framing number `w`: that of
the framing zero, plus `w² / 8` times the diagram `Θ²` of two chords side by side. -/
theorem framedIntegral_hump_framing_apply_two (w : Fin 1 → ℤ) :
    (framedIntegral hump w 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
        + ((w 0 : ℂ) ^ 2 / 8) • Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  rw [framedIntegral_eq_mul, Space.Completed.mul_apply_two, framedIntegral.expTheta_apply_zero,
    framedIntegral.expTheta_apply_one, framedIntegral.expTheta_apply_two, sq_of_oneChord]
  change unframedSection ℂ 1 (integral hump 0) * _ + unframedSection ℂ 1 (integral hump 1) * _
    + unframedSection ℂ 1 (integral hump 2) * 1 = _
  rw [integral_knot_apply_zero, integral_knot_apply_one, unframedSection_one, map_zero, zero_mul,
    add_zero, one_mul, mul_one,
    integral_apply_two_of_eq_hump hump (fun _ => rfl) (fun _ _ => rfl), map_smul,
    unframedSection_cross, add_comm]
  congr 2
  ring

/-- The term of degree two of the inverse of the framed integral of the hump with framing zero:
`1/24` times the difference of the diagram `Θ²` of two chords side by side and the diagram of two
crossing chords. -/
theorem inverse_framedIntegral_hump_apply_two :
    (Ring.inverse (framedIntegral hump 0) 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  have h1 : (framedIntegral hump 0 1 : Space ℂ 1) = 0 := by
    rw [framedIntegral_apply_one]
    simp
  rw [Space.Completed.ringInverse_apply_two (framedIntegral_apply_zero hump 0) h1,
    framedIntegral_hump_apply_two, ← smul_neg, neg_sub]

end Kontsevich

namespace LMO

open ChordDiagram Kontsevich

/-- For the unknot with framing `ε`, drawn as the hump, the modified integral is the final framed
integral of the hump times the inverse of the framed integral of the hump with framing zero. -/
theorem modifiedIntegral_unknot_eq_mul (ε : ℤ) :
    modifiedIntegral (omega.unknot ε)
      = finalFramedIntegral hump (fun _ => ε) * Ring.inverse (framedIntegral hump 0) := by
  rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse (L := omega.unknot ε) Invariance.isMorse_hump,
    mul_comm]
  rfl

/-- The term of degree two of the modified integral of the unknot with framing `ε`, drawn as the
hump: `(ε² / 8 + 1 / 12) Θ² - 1 / 12 X`, where `Θ²` is the diagram of two chords side by side
and `X` the diagram of two crossing chords. -/
theorem modifiedIntegral_unknot_apply_two (ε : ℤ) :
    (modifiedIntegral (omega.unknot ε) 2 : Space ℂ 1)
      = ((ε : ℂ) ^ 2 / 8 + 1 / 12) • Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
        - (1 / 12 : ℂ) • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  have hν0 := inverse_framedIntegral_hump_apply_zero
  have hν1 := inverse_framedIntegral_hump_apply_one
  have hc : numCritical hump 0 / 2 = 2 := by
    rw [numCritical_of_height_eq_humpHeight hump rfl]
  have hsq : ((Ring.inverse (framedIntegral hump 0) ^ 2) 2 : Space ℂ 1)
      = (2 : ℂ) • (Ring.inverse (framedIntegral hump 0) 2 : Space ℂ 1) := by
    rw [pow_two, Space.Completed.mul_apply_two, hν0, hν1, mul_zero, add_zero, one_mul, mul_one,
      two_smul]
  have hF2 : (finalFramedIntegral hump (fun _ => ε) 2 : Space ℂ 1)
      = (2 : ℂ) • (Ring.inverse (framedIntegral hump 0) 2 : Space ℂ 1)
        + (framedIntegral hump (fun _ => ε) 2 : Space ℂ 1) := by
    rw [finalFramedIntegral_eq_mul, hc, Space.Completed.mul_apply_two, framedIntegral_apply_zero,
      Space.Completed.pow_apply_zero hν0, Space.Completed.pow_apply_one hν0, hν1, hsq, smul_zero,
      mul_zero, add_zero, one_mul, mul_one]
  rw [modifiedIntegral_unknot_eq_mul, Space.Completed.mul_apply_two,
    finalFramedIntegral_apply_zero, hF2, hν0, hν1, mul_zero, add_zero, one_mul, mul_one,
    framedIntegral_hump_framing_apply_two, inverse_framedIntegral_hump_apply_two]
  simp only [smul_add, smul_smul, add_smul, sub_eq_add_neg, smul_neg]
  module

/-- The term of degree one of the modified integral of the unknot with framing `ε`, drawn as the
hump, is `ε / 2` times the diagram `Θ` with one chord. -/
theorem modifiedIntegral_unknot_apply_one (ε : ℤ) :
    (modifiedIntegral (omega.unknot ε) 1 : Space ℂ 1)
      = ((ε : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [modifiedIntegral_unknot_eq_mul, finalFramedIntegral_mul_inverse_apply_one]

/-- The class `[ι_1(Ž(U_ε))]` of the unknot with framing `ε = ±1`, drawn as the hump: `-ε` times
the empty graph plus `1/16` times the theta graph. -/
theorem iotaClass_unknot_of_sq_eq_one (ε : ℤ) (hε : (ε : ℂ) ^ 2 = 1) :
    omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot ε))
      = Jacobi.Space.Truncated.mk ℂ 1
        ((-(ε : ℂ)) • 1 + (1 / 16 : ℂ) • Jacobi.Diagram.theta.cls ℂ) := by
  change Jacobi.Space.Truncated.mk ℂ 1
    (∑ d ∈ Finset.range 3,
      iota.withLoop ℂ (-2 * ((1 : ℕ) : ℂ)) 1 1 (modifiedIntegral (omega.unknot ε) d)) = _
  congr 1
  have ha : algebraMap ℚ ℂ (1 / 6) = (1 / 6 : ℂ) := by norm_num
  have hb : algebraMap ℚ ℂ (-1 / 3) = (-1 / 3 : ℂ) := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iota_eq_zero_of_mem_degree_zero ℂ _ 0 (modifiedIntegral (omega.unknot ε) 0).2,
    modifiedIntegral_unknot_apply_one, modifiedIntegral_unknot_apply_two, hε, map_smul, map_sub,
    map_smul, map_smul, iota_one_theta, iota_one_side, iota_one_cross, ha, hb, zero_add,
    smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 2 <;> norm_num

/-- The theta graph has two trivalent vertices. -/
theorem theta_mem_trivalentPart_two :
    Jacobi.Diagram.theta.cls ℂ ∈ Jacobi.Space.trivalentPart ℂ Empty 2 := by
  rw [Jacobi.Diagram.cls_fin]
  exact Jacobi.Space.of_mem_trivalentPart ℂ 2 _

/-- The class `[ι_1(Ž(U_ε))]` of the unknot with framing `ε = ±1` is invertible in
`A(∅)/D_{>1}`. -/
theorem isUnit_iotaClass_unknot_of_sq_eq_one (ε : ℤ) (hε : (ε : ℂ) ^ 2 = 1) :
    IsUnit (omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot ε))) := by
  rw [iotaClass_unknot_of_sq_eq_one ε hε]
  exact Jacobi.Space.Truncated.isUnit_mk_add ℂ (by norm_num)
    (by rw [neg_mul_neg, ← pow_two, hε]) (Submodule.smul_mem _ _ theta_mem_trivalentPart_two)

/-- The linking matrix of a framed knot, with real entries, is the diagonal matrix of its
framing. -/
theorem linkingMatrix_map_fin_one (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)
      = Matrix.diagonal fun _ => (L.framing 0 : ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  simp [Knot.Link.linkingMatrix, Knot.IntFramedLink.toSphere]

end LMO

end
