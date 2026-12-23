/-
The generating functions along the first column of Young diagrams.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.GenStep
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Shifted
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.LinearCombination

/-!
# The generating functions along the first column

Along the antisymmetrisations `[1 ^ n]` the eigenvalues of the Jucys–Murphy element are the
contents of the boxes `(n, 0)`, so the recursion of the generating functions determines the
function at `[1 ^ n]`: a quadratic polynomial over the product of the three linear factors of the
steps to `[1 ^ (n + 1)]`, to `[1 ^ (n - 1)]` and to `[2, 1 ^ (n - 1)]`. The values of the
polynomial at these three points are the products that occur in the formulas of Tuba and Wenzl
for `Q_[1^n]` and `Q_[2,1^(n-2)]`, and this holds at every value of `q` and `r`, also at `q = ±1`
and at roots of unity.

* `TubaWenzl.Param.up`, `TubaWenzl.Param.down`: the eigenvalues of the steps along the column.
* `TubaWenzl.Param.colPoly`, `TubaWenzl.Param.colGen`: the polynomial and the function.
* `TubaWenzl.Param.colPoly_up`, `TubaWenzl.Param.colPoly_side`: the values at two of these
  points.
* `TubaWenzl.Param.colGen_recursion`: the recursion along a step down the column.
-/

namespace TubaWenzl

namespace Param

open Filter

variable {k : Type*} [Field k] (P : Param k)

/-- The content `c` has the eigenvalue `q ^ c * qz c`. -/
theorem content_eq (c : ℤ) : P.content c = (P.q : k) ^ c * P.qz c := by
  have hq := P.q.ne_zero
  rcases c with n | n
  · induction n with
    | zero => simp [content, qz, qInt]
    | succ n ih =>
      have e := P.qz_add 1 (n : ℤ)
      simp only [qz_one, zpow_one, mul_one] at e
      simp only [content, Int.ofNat_eq_natCast] at ih ⊢
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_comm (n : ℤ), e,
        zpow_add₀ hq, zpow_one, right]
      simp only [zpow_neg]
      field_simp
      ring
  · induction n with
    | zero => simp [content, below, qz, qInt]
    | succ n ih =>
      have e := P.qz_add (-1) (Int.negSucc n)
      have h1 : P.qz (-1) = -1 := by rw [qz_neg, qz_one]
      simp only [content] at ih ⊢
      rw [Function.iterate_succ_apply', ih, below,
        show Int.negSucc (n + 1) = -1 + Int.negSucc n by omega, e, h1, zpow_add₀ hq]
      simp only [zpow_neg, zpow_one]
      field_simp
      ring

/-- At the content `c` the value `1 + η u` is `q ^ (2 c)`. -/
theorem one_add_eta_content (c : ℤ) :
    1 + P.eta * P.content c = (P.q : k) ^ c * (P.q : k) ^ c := by
  have h := P.eta_mul_qz c
  rw [zpow_neg] at h
  rw [content_eq]
  have hc := zpow_ne_zero c P.q.ne_zero
  field_simp at h
  linear_combination h

/-- The conjugate of a content, by the shifted value. -/
theorem conj_content_shifted (c : ℤ) :
    P.conj (P.content c) = -((P.r : k)⁻¹ * (P.q : k) ^ (-c) * P.shifted c) := by
  have hc := zpow_ne_zero c P.q.ne_zero
  have hr := P.r.ne_zero
  have he := P.eta_mul_qz c
  have hs := P.skein
  rw [conj, one_add_eta_content, div_eq_iff (mul_ne_zero hc hc), content_eq, shifted]
  rw [zpow_neg] at he ⊢
  rw [eta] at he
  field_simp at he hs ⊢
  grobner

/-- The eigenvalue of the step from `[1 ^ n]` down the column. -/
def up (n : ℕ) : k := P.content (-n)

/-- The eigenvalue of the step from `[1 ^ n]` back to `[1 ^ (n - 1)]`. -/
def down (n : ℕ) : k := P.conj (P.content (1 - n))

/-- The step down the column, in closed form. -/
theorem up_eq (n : ℕ) : P.up n = -(((P.q : k) ^ (n : ℤ))⁻¹ * P.qz n) := by
  rw [up, content_eq, qz_neg, zpow_neg, mul_neg]

/-- The step back up the column, in closed form. -/
theorem down_eq (n : ℕ) : P.down n = -((P.r : k)⁻¹ * (P.d - 1)) -
    ((P.r : k)⁻¹) ^ 2 * ((P.q : k) ^ (n : ℤ) / P.q) *
      ((P.q : k) ^ (n : ℤ) - P.q * P.qz n) := by
  have hq := P.q.ne_zero
  have hr := P.r.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  have h := P.qz_add 1 (-n)
  rw [← sub_eq_add_neg, qz_neg, qz_one, zpow_one, neg_neg] at h
  rw [down, conj_content_shifted, shifted, neg_sub, zpow_sub₀ hq, zpow_sub₀ hq, zpow_one, h]
  field_simp
  ring

/-- The conjugate of a step down is the next step back. -/
theorem conj_up (n : ℕ) : P.conj (P.up n) = P.down (n + 1) := by
  rw [up, down, show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring]

/-- The next step down is one below the last. -/
theorem up_succ (n : ℕ) : P.up (n + 1) = P.below (P.up n) := by
  have hq := P.q.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  rw [up_eq, up_eq, below, Nat.cast_succ, qz_add, zpow_add₀ hq, zpow_one, qz_one]
  simp only [zpow_neg, zpow_one, mul_one]
  field_simp
  ring

/-- One right of the conjugate of a step down is the conjugate of the next. -/
theorem right_conj_up (n : ℕ) : P.right (P.conj (P.up n)) = P.conj (P.up (n + 1)) := by
  rw [up_succ, conj_below]
  rw [scale, up, one_add_eta_content]
  exact mul_ne_zero (zpow_ne_zero _ P.q.ne_zero) (zpow_ne_zero _ P.q.ne_zero)

/-- One below the conjugate of the next step down is the conjugate of this one. -/
theorem below_conj_up (n : ℕ) : P.below (P.conj (P.up (n + 1))) = P.conj (P.up n) := by
  have hq := P.q.ne_zero
  rw [← right_conj_up, below, right]
  field_simp
  ring

/-- The quadratic polynomial of the generating function at `[1 ^ n]`. -/
def colPoly (n : ℕ) (u : k) : k :=
  -((P.r : k)⁻¹ * ((P.q : k) ^ (n : ℤ))⁻¹ * ((P.shifted (-2 * n) + 1) * P.shifted (1 - n))) +
    (u - P.up n) * (P.d * (u + P.up n) +
      ((P.d - 1) * (P.q - P.q / ((P.q : k) ^ (n : ℤ)) ^ 2 -
            ((P.q : k) ^ (n : ℤ)) ^ 2 / (P.q * (P.r : k) ^ 2)) +
          (P.q * P.qz n / (P.q : k) ^ (n : ℤ) + (P.q : k) ^ (n : ℤ) / P.q * (P.r : k)⁻¹ *
            ((P.d - 1) / (P.q : k) ^ (n : ℤ) - P.qz n / P.r)) / P.r -
        P.d * (P.up n + P.down n + P.q)))

/-- The generating function at `[1 ^ n]`. -/
def colGen (n : ℕ) (u : k) : k :=
  P.colPoly n u / ((u - P.q) * (u - P.up n) * (u - P.down n))

/-- The product form of the generating function plus the shift. -/
def colProd (n : ℕ) (u : k) : k :=
  (P.r : k) * (P.loopDen u + (1 + P.eta * u) / P.r) * (u - P.right (P.up n)) *
      (u - P.below (P.conj 0)) * (u - P.conj (P.up n)) /
    ((1 + P.eta * u) * P.loopDen u * ((u - P.q) * (u - P.up n) * (u - P.down n)))

/-- The polynomial identity behind the recursion along the column, in independent variables. -/
private theorem series_identity {q r z n e η : k} (hq : q ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0)
    (hη : η = q - q⁻¹) (hn : z - z⁻¹ = η * n) (he : r - r⁻¹ = η * e) (u : k) :
    r * ((2 * u + η * u ^ 2 + r⁻¹ * e) + (1 + η * u) / r) * (u - (q - q ^ 2 * n / z)) *
        (u - (-q⁻¹ + (q ^ 2)⁻¹ * (-(r⁻¹ * e)))) * (u - (-(r⁻¹ * e) + z * n / r ^ 2)) -
      (r⁻¹ * (2 * u + η * u ^ 2 + r⁻¹ * e) - (1 + η * u) ^ 2) * ((u - q) * (u - -(z⁻¹ * n)) *
        (u - (-(r⁻¹ * e) - r⁻¹ ^ 2 * (z / q) * (z - q * n)))) =
      (1 + η * u) * (2 * u + η * u ^ 2 + r⁻¹ * e) *
        (-(r⁻¹ * z⁻¹ * ((z⁻¹ ^ 2 * e - r⁻¹ * (n * (z + z⁻¹)) + 1) *
            (q * z⁻¹ * e + r⁻¹ * (z - q * n)))) +
          (u - -(z⁻¹ * n)) * ((1 + e) * (u + -(z⁻¹ * n)) +
            (e * (q - q / z ^ 2 - z ^ 2 / (q * r ^ 2)) +
              (q * n / z + z / q * r⁻¹ * (e / z - n / r)) / r -
              (1 + e) * (-(z⁻¹ * n) + (-(r⁻¹ * e) - r⁻¹ ^ 2 * (z / q) * (z - q * n)) + q)))) := by
  by_cases h0 : η = 0
  · subst h0
    have hq2 : q = 1 ∨ q = -1 := by
      rw [← mul_self_eq_one_iff]
      field_simp at hη
      linear_combination -hη
    have hz2 : z = 1 ∨ z = -1 := by
      rw [← mul_self_eq_one_iff]
      rw [zero_mul] at hn
      field_simp at hn
      linear_combination hn
    have hr2 : r = 1 ∨ r = -1 := by
      rw [← mul_self_eq_one_iff]
      rw [zero_mul] at he
      field_simp at he
      linear_combination he
    rcases hq2 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> rcases hr2 with rfl | rfl <;>
      · simp only [inv_one, inv_neg, div_one, div_neg, one_pow, neg_sq]
        ring
  · have hn' : n = (z - z⁻¹) / η := by rw [hn, mul_div_cancel_left₀ _ h0]
    have he' : e = (r - r⁻¹) / η := by rw [he, mul_div_cancel_left₀ _ h0]
    subst hn' he'
    field_simp
    subst hη
    field_simp
    ring

/-- The recursion numerator factors through the column polynomial. -/
theorem colPoly_identity (n : ℕ) (u : k) :
    (P.r : k) * (P.loopDen u + (1 + P.eta * u) / P.r) * (u - P.right (P.up n)) *
        (u - P.below (P.conj 0)) * (u - P.conj (P.up n)) -
      ((P.r : k)⁻¹ * P.loopDen u - (1 + P.eta * u) ^ 2) *
        ((u - P.q) * (u - P.up n) * (u - P.down n)) =
      (1 + P.eta * u) * P.loopDen u * P.colPoly n u := by
  have hq := P.q.ne_zero
  have hr := P.r.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  have h1 := P.eta_mul_qz (n : ℤ)
  rw [zpow_neg] at h1
  have hs := P.skein
  rw [show (P.q : k) - (P.q : k)⁻¹ = P.eta from rfl] at hs
  have key := series_identity hq hr hz rfl h1.symm hs u
  have e0 : P.conj 0 = -((P.r : k)⁻¹ * (P.d - 1)) := by simp [conj]
  have e1 : P.right (P.up n) = P.q - (P.q : k) ^ 2 * P.qz n / (P.q : k) ^ (n : ℤ) := by
    rw [right, up_eq]
    ring
  have e2 : P.conj (P.up n) =
      -((P.r : k)⁻¹ * (P.d - 1)) + (P.q : k) ^ (n : ℤ) * P.qz n / (P.r : k) ^ 2 := by
    rw [up, conj_content_shifted, shifted, neg_neg, qz_neg, zpow_neg]
    field_simp
    ring
  have e3 : P.shifted (-2 * n) = ((P.q : k) ^ (n : ℤ))⁻¹ ^ 2 * (P.d - 1) -
      (P.r : k)⁻¹ * (P.qz n * ((P.q : k) ^ (n : ℤ) + ((P.q : k) ^ (n : ℤ))⁻¹)) := by
    rw [shifted, show (-2 : ℤ) * n = -(n + n : ℤ) by ring, qz_neg, qz_add, zpow_neg,
      zpow_neg, zpow_add₀ hq]
    field_simp
    ring
  have e4 : P.shifted (1 - n) = P.q * ((P.q : k) ^ (n : ℤ))⁻¹ * (P.d - 1) +
      (P.r : k)⁻¹ * ((P.q : k) ^ (n : ℤ) - P.q * P.qz n) := by
    rw [shifted, zpow_sub₀ hq, zpow_one, sub_eq_add_neg (1 : ℤ), qz_add, qz_neg, qz_one, neg_neg,
      zpow_one]
    ring
  rw [colPoly, e1, e2, e3, e4, below, e0, up_eq, down_eq, loopDen]
  rw [show 1 + (P.d - 1) = P.d by ring] at key
  exact key

/-- Off its poles the shifted generating function at `[1 ^ n]` is the column product. -/
theorem colGen_add_shift {n : ℕ} {u : k} (h1 : 1 + P.eta * u ≠ 0) (h2 : P.loopDen u ≠ 0)
    (h3 : (u - P.q) * (u - P.up n) * (u - P.down n) ≠ 0) :
    P.colGen n u + P.shift u = P.colProd n u := by
  have h2' : 2 * u + P.eta * u ^ 2 + (P.r : k)⁻¹ * (P.d - 1) ≠ 0 := h2
  rw [colGen, colProd, P.shift_eq, scale, div_sub_div _ _ h1 h2,
    div_add_div _ _ h3 (mul_ne_zero h1 h2), div_eq_div_iff (mul_ne_zero h3 (mul_ne_zero h1 h2))
      (mul_ne_zero (mul_ne_zero h1 h2) h3)]
  linear_combination (-((1 + P.eta * u) * P.loopDen u) *
    ((u - P.q) * (u - P.up n) * (u - P.down n))) * P.colPoly_identity n u

/-- All but finitely many `u` differ from a given scalar. -/
theorem eventually_ne_cofinite {K : Type*} [Field K] (a : K) : ∀ᶠ u in cofinite, u - a ≠ 0 := by
  simp [sub_ne_zero]

/-- The factor `1 + η u` is non-zero for all but finitely many `u`. -/
theorem eventually_one_add_eta_mul_ne_zero : ∀ᶠ u in cofinite, 1 + P.eta * u ≠ 0 := by
  rw [eventually_cofinite]
  refine (Set.finite_singleton (-P.eta⁻¹)).subset fun u hu => ?_
  simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hu
  have hη : P.eta ≠ 0 := fun h => one_ne_zero (by rw [h, zero_mul, add_zero] at hu; exact hu)
  rw [Set.mem_singleton_iff, ← mul_right_inj' hη, mul_neg, mul_inv_cancel₀ hη]
  linear_combination hu

/-- The loop denominator is non-zero for all but finitely many `u`. -/
theorem eventually_loopDen_ne_zero [CharZero k] : ∀ᶠ u in cofinite, P.loopDen u ≠ 0 := by
  rw [eventually_cofinite]
  by_cases hη : P.eta = 0
  · refine (Set.finite_singleton (-((P.r : k)⁻¹ * (P.d - 1)) / 2)).subset fun u hu => ?_
    simp only [ne_eq, not_not, Set.mem_ofPred_eq, loopDen, hη, zero_mul, add_zero] at hu
    rw [Set.mem_singleton_iff, eq_div_iff two_ne_zero]
    linear_combination hu
  · refine (Set.toFinite {((P.r : k)⁻¹ - 1) / P.eta, (-(P.r : k)⁻¹ - 1) / P.eta}).subset
      fun u hu => ?_
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hu
    have h := P.scale_sq u
    rw [hu, mul_zero, add_zero, scale, sq_eq_sq_iff_eq_or_eq_neg] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eq_div_iff hη]
    exact h.imp (fun h => by linear_combination h) (fun h => by linear_combination h)

/-- At the empty diagram the generating function is `d / u`. -/
theorem colGen_zero {u : k} (h : u - P.q ≠ 0) (hd : u - P.down 0 ≠ 0) :
    P.colGen 0 u = P.d / u := by
  have hp : P.colPoly 0 u = P.d * ((u - P.q) * (u - P.down 0)) := by
    have hd0 : P.down 0 = -((P.r : k)⁻¹ * (P.d - 1)) -
        (P.r : k)⁻¹ ^ 2 * (P.q : k)⁻¹ := by
      rw [down_eq]; simp
    have hu0 : P.up 0 = 0 := by simp [up_eq]
    have hE : P.shifted 1 = P.q * (P.d - 1) + (P.r : k)⁻¹ := by simp [shifted]
    simp only [colPoly, hu0, hd0, Nat.cast_zero, mul_zero, shifted_zero, sub_zero, hE, zpow_zero,
      qz_zero]
    have := P.r.ne_zero
    have := P.q.ne_zero
    field_simp
    ring
  rw [colGen, hp, show P.up 0 = 0 by simp [up_eq], sub_zero]
  by_cases hu : u = 0
  · simp [hu]
  · field_simp

/-- The generating functions obey the recursion along the steps down the column. -/
theorem colGen_recursion [CharZero k] (n : ℕ) :
    ∀ᶠ u in cofinite, P.colGen (n + 1) u + P.shift u =
      (P.colGen n u + P.shift u) * P.factor (P.up n) u := by
  filter_upwards [P.eventually_one_add_eta_mul_ne_zero, P.eventually_loopDen_ne_zero,
    eventually_ne_cofinite (P.q : k), eventually_ne_cofinite (P.up n),
    eventually_ne_cofinite (P.up (n + 1)), eventually_ne_cofinite (P.down n),
    eventually_ne_cofinite (P.conj (P.up n)), eventually_ne_cofinite (P.right (P.up n))]
    with u h1 h2 h3 h4 h5 h6 h7 h8
  have hd : P.down (n + 1) = P.conj (P.up n) := (P.conj_up n).symm
  rw [P.colGen_add_shift h1 h2 (mul_ne_zero (mul_ne_zero h3 h4) h6),
    P.colGen_add_shift h1 h2 (mul_ne_zero (mul_ne_zero h3 h5) (hd ▸ h7)), colProd, colProd, hd,
    factor, right_conj_up, ← up_succ,
    show P.below (P.conj (P.up n)) = P.down n by
      rw [down]
      rcases n with _ | m
      · rw [up, Nat.cast_zero, neg_zero, sub_zero]
        have h := P.conj_below (a := P.q) ?_
        · have e1 : P.content 1 = P.q := by simp [content, right]
          have e0 : P.content 0 = 0 := rfl
          have e2 : P.below P.q = 0 := by
            have := P.q.ne_zero
            rw [below]; field_simp; ring
          rw [e2] at h
          rw [e1, e0, h, below, right]
          have := P.q.ne_zero
          field_simp
          ring
        · rw [scale, eta]
          have := P.q.ne_zero
          field_simp
          simp [P.q.ne_zero]
      · rw [below_conj_up, up]
        congr 2
        push_cast
        ring,
    show P.right (P.up (n + 1)) = P.up n by
      have := P.q.ne_zero
      rw [up_succ, right, below]; field_simp; ring]
  field_simp

end Param

end TubaWenzl
