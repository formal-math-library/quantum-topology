/-
The isometries commuting with two rotations or parabolics in general position.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.Turnover.Traceless

/-!
# The centraliser of two isometries

If the traceless parts of two matrices of `SL(2, ℂ)` with nonzero traces span a plane on which
the form is nondegenerate, the only orientation preserving isometry commuting with both is the
identity.  So at most one other isometry commutes with both.

## Main results

* `Hyperbolic.Turnover.moebius_eq_one_of_commute`.
* `Hyperbolic.Turnover.eq_of_commute`: two nontrivial such isometries are equal.
-/

open Matrix Complex
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

namespace Turnover

open UpperHalfSpace

/-- A traceless matrix commuting with a nondegenerate pair vanishes. -/
theorem eq_zero_of_commute_pair {A B G : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.trace = 0)
    (hB : B.trace = 0) (hG : G.trace = 0) (h : dot A B ^ 2 ≠ dot A A * dot B B)
    (hGA : G * A = A * G) (hGB : G * B = B * G) : G = 0 := by
  have a0 := congrFun (congrFun hGA 0) 0
  have a1 := congrFun (congrFun hGA 0) 1
  have a2 := congrFun (congrFun hGA 1) 0
  have b0 := congrFun (congrFun hGB 0) 0
  have b1 := congrFun (congrFun hGB 0) 1
  have b2 := congrFun (congrFun hGB 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, apply_one_one hA, apply_one_one hB,
    apply_one_one hG] at a0 a1 a2 b0 b1 b2
  rw [dot_eq hA hB, dot_eq hA hA, dot_eq hB hB] at h
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set p := B 0 0
  set q := B 0 1
  set r := B 1 0
  set x := G 0 0
  set y := G 0 1
  set z := G 1 0
  have hd : (b * r - c * q) ^ 2 + 4 * (a * q - b * p) * (c * p - a * r) ≠ 0 := fun e =>
    h (by linear_combination (1 / 4 : ℂ) * e)
  have k : ∀ v, (b * r - c * q) * v = 0 → (a * q - b * p) * v = 0 → (c * p - a * r) * v = 0 →
      v = 0 := fun v h1 h2 h3 => by
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination (b * r - c * q) * h1 + 4 * (c * p - a * r) * h2
  have hx : x = 0 := by
    refine k x ?_ ?_ ?_
    · linear_combination (r / 2) * a1 + (q / 2) * a2 + a * b0
    · linear_combination (a / 2) * b1 - (p / 2) * a1
    · linear_combination (a / 2) * b2 - (p / 2) * a2
  have hy : y = 0 := by
    refine k y ?_ ?_ ?_
    · linear_combination b * b0 - q * a0
    · linear_combination (b / 2) * b1 - (q / 2) * a1
    · linear_combination p * a0 - a * b0 + (b / 2) * b2 - (q / 2) * a2 + (b * r - c * q) * hx
  have hz : z = 0 := by
    refine k z ?_ ?_ ?_
    · linear_combination c * b0 - r * a0
    · linear_combination (q / 2) * a2 - (b / 2) * b2 + (c * q - b * r) * hx
    · linear_combination (c / 2) * b2 - (r / 2) * a2
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hx
  · simpa using hy
  · simpa using hz
  · show G 1 1 = 0
    rw [apply_one_one hG]
    exact neg_eq_zero.2 hx

variable {MA MB : SL(2, ℂ)} {a b : ℂ}
  (ha : a ≠ 0) (hb : b ≠ 0) (hA : (MA : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * a)
  (hB : (MB : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * b)
  (hne : dot ((MA : Matrix (Fin 2) (Fin 2) ℂ) - a • 1) ((MB : Matrix (Fin 2) (Fin 2) ℂ) - b • 1) ^ 2
    ≠ dot ((MA : Matrix (Fin 2) (Fin 2) ℂ) - a • 1) ((MA : Matrix (Fin 2) (Fin 2) ℂ) - a • 1) *
      dot ((MB : Matrix (Fin 2) (Fin 2) ℂ) - b • 1) ((MB : Matrix (Fin 2) (Fin 2) ℂ) - b • 1))
include ha hb hA hB hne

/-- **An orientation preserving isometry commuting with both is the identity.** -/
theorem moebius_eq_one_of_commute {g : SL(2, ℂ)}
    (h1 : moebius g * moebius MA = moebius MA * moebius g)
    (h2 : moebius g * moebius MB = moebius MB * moebius g) : moebius g = 1 := by
  have hcomm : ∀ {M : SL(2, ℂ)} {k : ℂ}, k ≠ 0 →
      (M : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * k →
      moebius g * moebius M = moebius M * moebius g →
      (g : Matrix (Fin 2) (Fin 2) ℂ) * ((M : Matrix (Fin 2) (Fin 2) ℂ) - k • 1) =
        ((M : Matrix (Fin 2) (Fin 2) ℂ) - k • 1) * g := fun {M k} hk hM h => by
    rw [← map_mul, ← map_mul] at h
    rcases eq_or_eq_neg_of_forall_smul_eq (g * M) (M * g)
      (fun p => congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h) with e | e
    · simp only [SpecialLinearGroup.coe_mul] at e
      rw [mul_sub, sub_mul, e, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    · exfalso
      simp only [SpecialLinearGroup.coe_mul] at e
      have e2 := congrArg (fun Z => (((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * Z).trace) e
      have hi : ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      have hi' : (g : Matrix (Fin 2) (Fin 2) ℂ) * ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      simp only [mul_neg, trace_neg, ← mul_assoc, hi, one_mul] at e2
      rw [trace_mul_cycle, hi', one_mul, hM] at e2
      exact hk (by linear_combination e2 / 4)
  set x := ((g : Matrix (Fin 2) (Fin 2) ℂ).trace / 2) with hx
  set G := (g : Matrix (Fin 2) (Fin 2) ℂ) - x • 1 with hG
  have htG : G.trace = 0 := by
    rw [hG, hx, trace_sub, trace_smul, trace_one]
    simp
  have htA : ((MA : Matrix (Fin 2) (Fin 2) ℂ) - a • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, hA]
    simp [mul_comm]
  have htB : ((MB : Matrix (Fin 2) (Fin 2) ℂ) - b • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, hB]
    simp [mul_comm]
  have hG0 : G = 0 := eq_zero_of_commute_pair htA htB htG hne
    (by rw [hG, sub_mul _ (x • 1), mul_sub _ _ (x • 1), hcomm ha hA h1, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one])
    (by rw [hG, sub_mul _ (x • 1), mul_sub _ _ (x • 1), hcomm hb hB h2, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one])
  have hgx : (g : Matrix (Fin 2) (Fin 2) ℂ) = x • 1 := sub_eq_zero.1 hG0
  have hd := g.det_coe
  rw [hgx, det_smul, det_one, mul_one, Fintype.card_fin] at hd
  refine (moebius_eq_one_iff g).2 ?_
  rcases sq_eq_one_iff.1 hd with e | e
  · exact Or.inl (Subtype.ext (by simpa [e] using hgx))
  · exact Or.inr (Subtype.ext (by simpa [e] using hgx))

/-- **At most one other isometry commutes with both.** -/
theorem eq_of_commute {Λ Λ' : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : Λ * moebius MA = moebius MA * Λ ∧ Λ * moebius MB = moebius MB * Λ)
    (h' : Λ' * moebius MA = moebius MA * Λ' ∧ Λ' * moebius MB = moebius MB * Λ')
    (hΛ : Λ ≠ 1) (hΛ' : Λ' ≠ 1) : Λ = Λ' := by
  obtain ⟨g, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection Λ
  · exact absurd (moebius_eq_one_of_commute ha hb hA hB hne h.1 h.2) hΛ
  obtain ⟨g', rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection Λ'
  · exact absurd (moebius_eq_one_of_commute ha hb hA hB hne h'.1 h'.2) hΛ'
  have e : moebius g * reflection * (moebius g' * reflection)⁻¹ = moebius (g * g'⁻¹) := by
    rw [_root_.mul_inv_rev, map_mul, map_inv, mul_assoc, ← mul_assoc reflection, mul_inv_cancel,
      one_mul]
  rw [← mul_inv_eq_one, e]
  refine moebius_eq_one_of_commute ha hb hA hB hne ?_ ?_ <;> rw [← e]
  · rw [mul_assoc, (Commute.inv_left h'.1).eq, ← mul_assoc, h.1, mul_assoc]
  · rw [mul_assoc, (Commute.inv_left h'.2).eq, ← mul_assoc, h.2, mul_assoc]

end Turnover

end Hyperbolic
