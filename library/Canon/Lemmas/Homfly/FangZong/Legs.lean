/-
Disc and edge factors of the torus knot Lagrangian as factors of framed legs.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Disc and edge factors as framed legs

In the formula for the framed vertex a leg of winding `d` and framing `f` carries the factor
`∏_{k = 1}^{d-1} (d f + k) / (d - 1)!`, divided by the weight of the leg.  In the localisation on
the resolved conifold the disc of winding `μ` at the first fixed point is the leg of winding
`Q μ` on the axis of weight `Q` at framing `P / Q`, and equally that of winding `P μ` at framing
`Q / P`.  An edge of degree `d` with tangent weight `T` and normal weights `a + b = -T` is, up to
sign, the product of two legs of framings `a / T` and `b / T`.  For `a = P`, `b = Q` both legs
vanish when `P + Q` divides `d`.

## Main results

* `Homfly.TorusKnot.discFactor_eq_legFactor`: the disc is a leg.
* `Homfly.TorusKnot.edgeFactor_eq_legFactor_mul`: the edge is a product of two legs.
* `Homfly.TorusKnot.legFactor_eq_zero_iff_add_dvd`: the vanishing.
* `Homfly.TorusKnot.map_legFactor`: polynomiality in the framing.
* `Homfly.TorusKnot.exists_legFactor_eq_linear_mul`: a linear factor can be taken out.
-/

noncomputable section

open Finset

namespace Homfly.TorusKnot

section Ring

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The factor `∏_{k = 1}^{d-1} (d f + k) / (d - 1)!` of a leg of winding `d` at framing `f`. -/
def legFactor (f : R) (d : ℕ) : R :=
  algebraMap ℚ R (((d - 1).factorial : ℚ)⁻¹) * ∏ k ∈ Ico 1 d, ((d : R) * f + (k : R))

/-- The factor of a leg is a polynomial in the framing. -/
theorem map_legFactor {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (f : R) (d : ℕ) :
    φ (legFactor f d) = legFactor (φ f) d := by
  simp [legFactor, map_prod]

/-- A leg of winding `1` has the factor `1`. -/
theorem legFactor_one (f : R) : legFactor f 1 = 1 := by simp [legFactor]

/-- At framing `0` the factor is `1`. -/
theorem legFactor_zero_framing (d : ℕ) : legFactor (0 : R) d = 1 := by
  rcases d with _ | d
  · simp [legFactor]
  · simp only [legFactor, mul_zero, zero_add, Nat.add_sub_cancel]
    rw [← Nat.cast_prod, prod_Ico_id_eq_factorial, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.factorial_ne_zero), map_one]

/-- The framings `f` and `-1 - f` differ by a sign. -/
theorem legFactor_neg_one_sub (f : R) (d : ℕ) :
    legFactor (-1 - f) d = (-1) ^ (d - 1) * legFactor f d := by
  rw [legFactor, legFactor, ← mul_assoc, mul_comm ((-1 : R) ^ (d - 1)), mul_assoc]
  congr 1
  calc ∏ k ∈ Ico 1 d, ((d : R) * (-1 - f) + (k : R))
      = ∏ k ∈ Ico 1 d, -1 * ((d : R) * f + ((d - k : ℕ) : R)) := prod_congr rfl fun k hk => by
        rw [Nat.cast_sub (mem_Ico.1 hk).2.le]
        ring
    _ = (-1) ^ (d - 1) * ∏ k ∈ Ico 1 d, ((d : R) * f + ((d - k : ℕ) : R)) := by
        rw [prod_mul_distrib, prod_const, Nat.card_Ico]
    _ = _ := by
        congr 1
        refine prod_nbij' (d - ·) (d - ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
          intro k hk <;> simp only [mem_Ico] at hk ⊢ <;> omega

/-- A linear factor of a leg, with a cofactor that is one polynomial in the framing. -/
theorem exists_legFactor_eq_linear_mul {d k : ℕ} (hk : k ∈ Ico 1 d) :
    ∃ p : Polynomial ℚ, ∀ (S : Type*) [CommRing S] [Algebra ℚ S] (f : S),
      legFactor f d = ((d : S) * f + (k : S)) * Polynomial.aeval f p := by
  refine ⟨Polynomial.C (((d - 1).factorial : ℚ)⁻¹) *
    ∏ j ∈ (Ico 1 d).erase k, ((d : Polynomial ℚ) * Polynomial.X + (j : Polynomial ℚ)),
    fun S _ _ f => ?_⟩
  simp only [map_mul, map_prod, map_add, map_natCast, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [legFactor, ← mul_prod_erase _ _ hk]
  ring

end Ring

section Field

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The factor of a leg as a quotient. -/
theorem legFactor_eq_div (f : K) (d : ℕ) :
    legFactor f d = (∏ k ∈ Ico 1 d, ((d : K) * f + (k : K))) / ((d - 1).factorial : K) := by
  rw [legFactor, map_inv₀, map_natCast, inv_mul_eq_div]

/-- The zeros of the factor of a leg. -/
theorem legFactor_eq_zero_iff (f : K) (d : ℕ) :
    legFactor f d = 0 ↔ ∃ k ∈ Ico 1 d, (d : K) * f + (k : K) = 0 := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  rw [legFactor_eq_div, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
    prod_eq_zero_iff]

/-- The leg of framing `-P / (P + Q)` vanishes exactly at the windings divisible by `P + Q`. -/
theorem legFactor_eq_zero_iff_add_dvd {P Q d : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hd : 0 < d)
    (hcop : P.Coprime Q) :
    legFactor (-(P : K) / ((P + Q : ℕ) : K)) d = 0 ↔ P + Q ∣ d := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hS : ((P + Q : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ k : ℕ, (d : K) * (-(P : K) / ((P + Q : ℕ) : K)) + (k : K) = 0 ↔
      k * (P + Q) = d * P := fun k => by
    rw [← Nat.cast_inj (R := K), mul_div_assoc', div_add' _ _ _ hS, div_eq_zero_iff,
      or_iff_left hS, mul_neg, neg_add_eq_zero, eq_comm]
    simp only [Nat.cast_mul]
  rw [legFactor_eq_zero_iff]
  simp only [key, mem_Ico]
  constructor
  · rintro ⟨k, -, hk⟩
    have hc : (P + Q).Coprime P := Nat.coprime_self_add_left.2 hcop.symm
    exact hc.dvd_of_dvd_mul_right ⟨k, by rw [← hk, mul_comm]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨P * m, ⟨?_, ?_⟩, by ring⟩
    · have : 0 < m := Nat.pos_of_mul_pos_left hd
      exact Nat.mul_pos hP this
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_mul_pos_left hd)

/-- The quotient of factorials in the factor of a leg of rational framing. -/
theorem legFactor_div_mul_factorial {P Q μ : ℕ} (hQ : 0 < Q) (hμ : 0 < μ) :
    legFactor ((P : K) / Q) (Q * μ) * ((Q * μ - 1).factorial * (P * μ).factorial : ℕ) =
      ((P * μ + Q * μ - 1).factorial : ℕ) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hd : 0 < Q * μ := Nat.mul_pos hQ hμ
  have hf : ((Q * μ : ℕ) : K) * ((P : K) / Q) = ((P * μ : ℕ) : K) := by
    have : (Q : K) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
    push_cast
    field_simp
  rw [legFactor_eq_div, hf, Nat.cast_mul ((Q * μ - 1).factorial), ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
    ← prod_congr rfl fun k (_ : k ∈ Ico 1 (Q * μ)) => (Nat.cast_add (R := K) (P * μ) k),
    ← Nat.cast_prod, ← Nat.cast_mul, Nat.cast_inj, prod_Ico_eq_prod_range, mul_comm,
    prod_congr rfl fun k (_ : k ∈ range (Q * μ - 1)) => (add_assoc (P * μ) 1 k).symm,
    ← Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial]
  congr 1
  omega

/-- A disc is a leg on either of the two axes. -/
theorem legFactor_div_swap {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) :
    legFactor ((P : K) / Q) (Q * μ) / (Q : K) = legFactor ((Q : K) / P) (P * μ) / (P : K) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have h1 := legFactor_div_mul_factorial (K := K) (P := P) hQ hμ
  have h2 := legFactor_div_mul_factorial (K := K) (P := Q) hP hμ
  rw [add_comm (Q * μ) (P * μ), ← h1,
    ← Nat.mul_factorial_pred (Nat.mul_pos hQ hμ).ne',
    ← Nat.mul_factorial_pred (Nat.mul_pos hP hμ).ne'] at h2
  simp only [Nat.cast_mul] at h2
  have e1 : ((Q * μ - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have e2 : ((P * μ - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have eP : (P : K) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have eQ : (Q : K) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have eμ : (μ : K) ≠ 0 := Nat.cast_ne_zero.2 hμ.ne'
  rw [div_eq_div_iff eQ eP]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero e1 e2) eμ) ?_
  linear_combination -h2

/-- **The disc factor** `(-1)^((P+Q)μ-1) ∏_{m=1}^{Qμ-1} (Pμ+m) / (Qμ)!` is a leg of winding `Q μ`
at framing `P / Q`. -/
theorem discFactor_eq_legFactor {P Q μ : ℕ} (hQ : 0 < Q) (hμ : 0 < μ) :
    (-1 : K) ^ ((P + Q) * μ - 1) *
        (∏ m ∈ Ico 1 (Q * μ), (((P * μ : ℕ) : K) + (m : K))) / ((Q * μ).factorial : K) =
      (-1) ^ ((P + Q) * μ - 1) / ((Q * μ : ℕ) : K) * legFactor ((P : K) / Q) (Q * μ) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hd : 0 < Q * μ := Nat.mul_pos hQ hμ
  have hf : ((Q * μ : ℕ) : K) * ((P : K) / Q) = ((P * μ : ℕ) : K) := by
    have : (Q : K) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
    push_cast
    field_simp
  rw [legFactor_eq_div, hf, ← Nat.mul_factorial_pred hd.ne', Nat.cast_mul (Q * μ), div_mul_div_comm]

/-- **The edge factor**: the moving Euler classes of a cover of degree `d` of a line of tangent
weight `T` and normal weights `a`, `b` with `a + b + T = 0` give the product of two legs. -/
theorem edgeFactor_eq_legFactor_mul {T : K} (hT : T ≠ 0) (a b : K) {d : ℕ} (hd : 0 < d) :
    (∏ j ∈ Ico 1 d, (a + (j : K) * T / d) * (b + (j : K) * T / d)) /
        ((-1) ^ d * ((d.factorial : K)) ^ 2 * (T / d) ^ (2 * d)) =
      (-1) ^ (d + 1) * (legFactor (a / T) d / T) * (legFactor (b / T) d / -T) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hd' : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have key : ∀ c : K, ∏ j ∈ Ico 1 (n + 1), (((n + 1 : ℕ) : K) * (c / T) + (j : K)) =
      (((n + 1 : ℕ) : K) / T) ^ n * ∏ j ∈ Ico 1 (n + 1), (c + (j : K) * T / (n + 1 : ℕ)) :=
    fun c => by
      calc _ = ∏ j ∈ Ico 1 (n + 1),
            (((n + 1 : ℕ) : K) / T * (c + (j : K) * T / (n + 1 : ℕ))) :=
          prod_congr rfl fun j _ => by field_simp
        _ = _ := by rw [prod_mul_distrib, prod_const, Nat.card_Ico, Nat.add_sub_cancel]
  rw [legFactor_eq_div, legFactor_eq_div, key, key, Nat.add_sub_cancel, prod_mul_distrib,
    Nat.factorial_succ, Nat.cast_mul (n + 1)]
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hs : ((-1 : K) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hs0 : ((-1 : K) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  simp only [div_pow, pow_succ (-1 : K) (n + 1)]
  generalize (-1 : K) ^ (n + 1) = s at hs hs0 ⊢
  generalize ∏ x ∈ Ico 1 (n + 1), (a + (x : K) * T / (n + 1 : ℕ)) = A
  generalize ∏ x ∈ Ico 1 (n + 1), (b + (x : K) * T / (n + 1 : ℕ)) = B
  field_simp
  rw [show 2 * (n + 1) = n + n + 2 by ring, pow_add, pow_add, pow_add, pow_add]
  linear_combination -(A * B * T ^ n * T ^ n * T ^ 2 *
    ((n + 1 : ℕ) : K) ^ n * ((n + 1 : ℕ) : K) ^ n * ((n + 1 : ℕ) : K) ^ 2) * hs

end Field

end Homfly.TorusKnot

end
