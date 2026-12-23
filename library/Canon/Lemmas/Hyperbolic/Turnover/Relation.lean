/-
The relation of three rotations with product plus or minus one.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.Turnover.Traceless

/-!
# The algebra of a turnover

A matrix of `SL(2, ℂ)` is written `c • 1 + A` with `A` traceless, so that `c² + ⟨A, A⟩ = 1`: for
a rotation by `2φ` one has `c = cos φ`, and for a parabolic `c = 1`.  If three of them have the
product `s = ±1`, then `⟨A, B⟩ = ca cb - s ce` and the third traceless part is a polynomial in the
first two.  So a single inequality decides `s = -1`, and with it all three products.

## Main results

* `Hyperbolic.Turnover.dot_eq_of_turnover`: the two formulas.
* `Hyperbolic.Turnover.eq_neg_one_of_dot_ne`: the sign.
* `Hyperbolic.Turnover.turnover_of_moebius`: the formulas for isometries.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

namespace Turnover

variable {A B E : Matrix (Fin 2) (Fin 2) ℂ} {ca cb ce s : ℂ}

/-- The inverse of `c + A` is `c - A`. -/
theorem add_mul_sub (hA : A.trace = 0) (h : ca ^ 2 + dot A A = 1) :
    (ca • 1 + A) * (ca • 1 - A) = 1 ∧ (ca • 1 - A) * (ca • 1 + A) = 1 := by
  rw [dot_eq hA hA] at h
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, apply_one_one hA] <;>
      first
        | linear_combination h
        | ring

/-- The three can be permuted cyclically. -/
theorem turnover_rotate (hA : A.trace = 0) (hAA : ca ^ 2 + dot A A = 1)
    (h : (ca • 1 + A) * (cb • 1 + B) * (ce • 1 + E) = s • 1) :
    (cb • 1 + B) * (ce • 1 + E) * (ca • 1 + A) = s • 1 := by
  calc (cb • 1 + B) * (ce • 1 + E) * (ca • 1 + A)
      = (ca • 1 - A) * ((ca • 1 + A) * (cb • 1 + B) * (ce • 1 + E)) * (ca • 1 + A) := by
        simp only [← mul_assoc, (add_mul_sub hA hAA).2, one_mul]
    _ = _ := by rw [h, mul_smul_comm, mul_one, smul_mul_assoc, (add_mul_sub hA hAA).2]

/-- **The products and the third axis of a turnover.** -/
theorem dot_eq_of_turnover (hA : A.trace = 0) (hB : B.trace = 0) (hE : E.trace = 0)
    (hEE : ce ^ 2 + dot E E = 1) (hs : s ^ 2 = 1)
    (h : (ca • 1 + A) * (cb • 1 + B) * (ce • 1 + E) = s • 1) :
    dot A B = ca * cb - s * ce ∧ E = (-s) • (ca • B + cb • A + cross A B) := by
  have h2 : (ca • 1 + A) * (cb • 1 + B) = s • (ce • 1 - E) := by
    calc (ca • 1 + A) * (cb • 1 + B)
        = (ca • 1 + A) * (cb • 1 + B) * ((ce • 1 + E) * (ce • 1 - E)) := by
          rw [(add_mul_sub hE hEE).1, mul_one]
      _ = _ := by rw [← mul_assoc, h, smul_mul_assoc, one_mul]
  have hd : dot A B = ca * cb - s * ce := by
    have := congrArg Matrix.trace h2
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, apply_one_one hA, apply_one_one hB,
      apply_one_one hE] at this
    rw [dot_eq hA hB]
    linear_combination -(1 / 2 : ℂ) * this
  refine ⟨hd, ?_⟩
  have h3 : s • E = -(ca • B + cb • A + cross A B) := by
    rw [cross, hd]
    linear_combination (norm := (simp [add_mul, mul_add, sub_smul, smul_sub, mul_smul,
      smul_comm cb ca (1 : Matrix (Fin 2) (Fin 2) ℂ)]; abel)) h2
  calc E = s • s • E := by rw [← mul_smul, ← sq, hs, one_smul]
    _ = _ := by rw [h3, smul_neg, neg_smul]

/-- **One inequality gives the sign `-1`.** -/
theorem eq_neg_one_of_dot_ne (hA : A.trace = 0) (hB : B.trace = 0) (hE : E.trace = 0)
    (hEE : ce ^ 2 + dot E E = 1) (hs : s = 1 ∨ s = -1)
    (h : (ca • 1 + A) * (cb • 1 + B) * (ce • 1 + E) = s • 1)
    (hne : dot A B ≠ ca * cb - ce) : s = -1 := by
  refine hs.resolve_left fun e => hne ?_
  have := (dot_eq_of_turnover hA hB hE hEE (by rcases hs with rfl | rfl <;> norm_num) h).1
  rwa [e, one_mul] at this

/-- **A turnover of isometries** whose first two axes are far apart. -/
theorem turnover_of_moebius {MA MB ME : SL(2, ℂ)} (hA : A.trace = 0) (hB : B.trace = 0)
    (hE : E.trace = 0) (hAA : ca ^ 2 + dot A A = 1) (hBB : cb ^ 2 + dot B B = 1)
    (hEE : ce ^ 2 + dot E E = 1) (hMA : (MA : Matrix (Fin 2) (Fin 2) ℂ) = ca • 1 + A)
    (hMB : (MB : Matrix (Fin 2) (Fin 2) ℂ) = cb • 1 + B)
    (hME : (ME : Matrix (Fin 2) (Fin 2) ℂ) = ce • 1 + E)
    (h : moebius (MA * MB * ME) = 1) (hne : dot A B ≠ ca * cb - ce) :
    dot A B = ca * cb + ce ∧ dot B E = cb * ce + ca ∧ dot E A = ce * ca + cb ∧
      E = ca • B + cb • A + cross A B := by
  have h1 : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (ca • 1 + A) * (cb • 1 + B) * (ce • 1 + E) = s • 1 := by
    rw [← hMA, ← hMB, ← hME, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul]
    rcases (moebius_eq_one_iff _).1 h with e | e
    · exact ⟨1, Or.inl rfl, by rw [e]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [e]; simp⟩
  obtain ⟨s, hs, hp⟩ := h1
  obtain rfl := eq_neg_one_of_dot_ne hA hB hE hEE hs hp hne
  have hs2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have hp2 := turnover_rotate hA hAA hp
  obtain ⟨d1, e1⟩ := dot_eq_of_turnover hA hB hE hEE hs2 hp
  obtain ⟨d2, -⟩ := dot_eq_of_turnover hB hE hA hAA hs2 hp2
  obtain ⟨d3, -⟩ := dot_eq_of_turnover hE hA hB hBB hs2 (turnover_rotate hB hBB hp2)
  exact ⟨by rw [d1]; ring, by rw [d2]; ring, by rw [d3]; ring, by simpa using e1⟩

end Turnover

end Hyperbolic
