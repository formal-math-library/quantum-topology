/-
The quantum SU(2) invariants of the zero surgeries on connected sums of figure-eight knots.
-/
import Canon.Lemmas.Disproofs.LogarithmicGrowth.InvariantNorm
import Canon.Lemmas.FurtherProofs.FigureEightGrowth.Basic
import Canon.Lemmas.FurtherProofs.FigureEightSurgery.Proofs.Kirby

/-!
# The invariants of the zero surgeries on connected sums of figure-eight knots

At the root of unity `exp (2πi / (4 r))` the value of the surgery formula of `sl₂` on the connected
sum of `p` figure-eight knots with the framing `0`, divided by the one on the unknot, is
`(2 / r) ∑_{l < r} sin (π l / r) ^ 2 J_l ^ p`, where `J_l` is the coloured Jones value of the
figure-eight knot.

## Main results

* `FurtherProofs.FigureEight.eval_invert_normalized`: the coloured Jones values.
* `FurtherProofs.FigureEight.surgeryValue_sumWord_div`: the quotient.
-/

noncomputable section

namespace FurtherProofs.FigureEight

open QuantumGroup QuantumInvariant LaurentPolynomial ColoredJones CartanDatum
open scoped Real

variable {r : ℕ}

/-- The coloured Jones values of the figure-eight knot have the period `r` in the colour. -/
theorem jonesValue_add {l : ℕ} (hr : r ≠ 0) (hl : l ≠ 0) :
    jonesValue r (l + r) = jonesValue r l := by
  have hcos : Real.cos (2 * π * (l + r : ℕ) / r) = Real.cos (2 * π * l / r) := by
    rw [← Real.cos_add_two_pi (2 * π * l / r)]
    congr 1
    push_cast
    field_simp
  unfold jonesValue
  rw [Finset.sum_range_add, hcos, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => Finset.prod_eq_zero (i := l - 1)
    (Finset.mem_range.2 (by omega)) ?_
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hl), sub_self]

/-- The sum over four periods of the colours, without the zero. -/
theorem sum_range_four_mul (hr : r ≠ 0) (p : ℕ) :
    ∑ k ∈ Finset.range (4 * r), Real.sin (π * (k + 1 : ℕ) / r) ^ 2 * jonesValue r (k + 1) ^ p =
      4 * powerSum p r := by
  set g : ℕ → ℝ := fun l => Real.sin (π * l / r) ^ 2 * jonesValue r l ^ p with hg
  have hper : ∀ l, g (l + r) = g l := by
    intro l
    have h1 : Real.sin (π * (l + r : ℕ) / r) = -Real.sin (π * l / r) := by
      rw [← Real.sin_add_pi]
      congr 1
      push_cast
      field_simp
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp only [hg, h1]
      simp
    · simp only [hg, h1, jonesValue_add hr hl.ne', neg_sq]
  have hmul : ∀ n x : ℕ, g (n * r + x) = g x := by
    intro n x
    induction n with
    | zero => rw [zero_mul, zero_add]
    | succ n ih => rw [Nat.succ_mul, add_right_comm, hper, ih]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range (n * r), g k = n * powerSum p r := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_congr rfl fun x _ => hmul n x]
      push_cast
      rw [add_mul, one_mul]
      rfl
  have h1 := (Finset.sum_range_succ' g (4 * r)).symm.trans (Finset.sum_range_succ g (4 * r))
  have h2 := hmul 4 0
  rw [add_zero] at h2
  rw [h2] at h1
  exact (add_right_cancel h1).trans (by exact_mod_cast hsum 4)

section Eval

variable {u : ℂˣ}

/-- The powers of the root of unity of the level `r`. -/
theorem val_zpow (hr : r ≠ 0)
    (hu : (u : ℂ) = Complex.exp (2 * π * Complex.I / ((2 * (2 * r) : ℕ) : ℂ))) (n : ℤ) :
    ((u ^ n : ℂˣ) : ℂ) = Complex.exp ((π * n / (2 * r) : ℝ) * Complex.I) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  rw [Units.val_zpow_eq_zpow_val, hu, ← Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp

/-- The value of the quantum integer of a colour. -/
theorem sum_T_eq_qInt (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (T (2 * (2 * (j : ℤ) - k)) : ℤ[T;T⁻¹]) =
      qInt v ((k + 1 : ℕ) : ℤ) := by
  rw [← qInt_inv, qInt_natCast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [val_v_inv_zpow]
  congr 1
  push_cast
  ring

/-- The value of the coloured Jones polynomials of the figure-eight knot. -/
theorem eval_invert_normalized (hr : r ≠ 0)
    (hu : (u : ℂ) = Complex.exp (2 * π * Complex.I / ((2 * (2 * r) : ℕ) : ℂ))) (N : ℕ) :
    eval₂ (Int.castRingHom ℂ) u (invert (normalized N 3 knotWord)) = (jonesValue r N : ℂ) := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have h4 : ∀ n : ℕ, ((u ^ (4 * (n : ℤ)) : ℂˣ) : ℂ) + ((u ^ (-(4 * (n : ℤ))) : ℂˣ) : ℂ) =
      ((2 * Real.cos (2 * π * n / r) : ℝ) : ℂ) := by
    intro n
    rw [val_zpow hr hu, val_zpow hr hu, Complex.ofReal_mul, Complex.ofReal_cos,
      Complex.ofReal_ofNat, Complex.two_cos]
    congr 2
    · congr 2
      push_cast
      field_simp
      ring
    · rw [← neg_mul, ← Complex.ofReal_neg]
      congr 2
      push_cast
      field_simp
      ring
  rw [knotWord, normalized_figureEight_eq_sum, map_sum, map_sum, jonesValue, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_prod, map_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sub, ← h4, ← h4]
  simp only [map_sub, map_add, invert_T, eval₂_T, neg_neg]
  push_cast
  ring

end Eval

open WRT.Lie in
/-- **The quantum `SU(2)` invariants of the zero surgeries.**  At the level `r` the quotient of the
invariants of the zero surgery on the connected sum of `p` figure-eight knots and of `S¹ × S²` is
`2 / r` times the sum of the `p`-th powers of the coloured Jones values. -/
theorem surgeryValue_sumWord_div {ζ : ℂ} {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} (hr : 2 ≤ r)
    (hζ : ζ = Complex.exp (2 * π * Complex.I / ((2 * (2 * r) : ℕ) : ℂ)))
    (h : IsColourModule (typeA 1) ζ ρ col [0]) {p : ℕ} (hp : p ≠ 0) :
    IsValue.surgeryValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ [0]) (sumWord p) /
        IsValue.surgeryValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ [0])
          ([] : List (Fin (1 - 1) × Bool)) =
      ((2 / r * powerSum p r : ℝ) : ℂ) := by
  have hprim : IsPrimitiveRoot ζ (2 * (2 * r)) := hζ ▸ Complex.isPrimitiveRoot_exp _ (by omega)
  have h0 : ζ ≠ 0 := hprim.ne_zero (by omega)
  have hr0 : r ≠ 0 := by omega
  have hq' : IsPrimitiveRoot (ζ ^ 2) (2 * r) := hprim.pow (by omega) rfl
  have hne := Disproofs.zpow_sub_zpow_neg_ne_zero hr hq'
  set d := (ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ) with hd
  set D : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k)) with hD
  have hsum := Disproofs.sub_mul_sum_zpow hr hprim
  -- the invariant of `S¹ × S²`
  have hz₀ : IsValue.surgeryValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ [0])
      ([] : List (Fin (1 - 1) × Bool)) = ∑ k ∈ Finset.range (4 * r), D k ^ 2 := by
    rw [surgeryValue_unknot_typeA_one h0 h Disproofs.isFramedClosure_nil,
      Disproofs.orderOf_pow_four hr hprim, if_neg (lt_irrefl _), pow_zero, pow_zero, mul_one,
      div_one]
    simp only [zero_mul, zpow_zero, one_mul, hD]
  have hz₁ := Disproofs.mul_sum_sq hr hq' D hsum
  -- the invariant of the surgery
  have hz : IsValue.surgeryValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ [0])
      (sumWord p) = ∑ k ∈ Finset.range (4 * r), D k ^ 2 * (jonesValue r (k + 1) : ℂ) ^ p := by
    unfold IsValue.surgeryValue
    rw [(inertia_sumWord p).1, (inertia_sumWord p).2, pow_zero, pow_zero, mul_one, div_one,
      kirbyValue_sumWord h0 h hp, Disproofs.orderOf_pow_four hr hprim]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hDk : eval₂ (Int.castRingHom ℂ) (Units.mk0 ζ h0) (qInt v ((k + 1 : ℕ) : ℤ)) = D k := by
      rw [← sum_T_eq_qInt, map_sum]
      simp only [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, hD]
    rw [framed_sumWord, map_mul invert, map_pow invert, invert_qInt, sum_T_eq_qInt, map_mul,
      map_mul, map_pow, hDk, eval_invert_normalized hr0 (by exact hζ)]
    ring
  have hz₂ : d ^ 2 * ∑ k ∈ Finset.range (4 * r), D k ^ 2 * (jonesValue r (k + 1) : ℂ) ^ p =
      ((-(16 * powerSum p r) : ℝ) : ℂ) := by
    have hk : ∀ k : ℕ, d ^ 2 * (D k ^ 2 * (jonesValue r (k + 1) : ℂ) ^ p) =
        ((-4 * (Real.sin (π * (k + 1 : ℕ) / r) ^ 2 * jonesValue r (k + 1) ^ p) : ℝ) : ℂ) := by
      intro k
      have hexp : ∀ n : ℤ, (ζ ^ 2) ^ n = Complex.exp ((π * n / r : ℝ) * Complex.I) := by
        intro n
        have h1 := val_zpow (u := Units.mk0 ζ h0) hr0 (by exact hζ) (2 * n)
        rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_mul] at h1
        rw [← zpow_natCast ζ 2, Nat.cast_ofNat, h1]
        congr 3
        push_cast
        field_simp
      have hdk : d * D k = 2 * Real.sin (π * (k + 1 : ℕ) / r) * Complex.I := by
        have h2 : ((π * (-((k : ℤ) + 1) : ℤ) / r : ℝ) : ℂ) * Complex.I =
            -((π * (k + 1 : ℕ) / r : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hsum, hexp, hexp, h2, Complex.ofReal_sin, Complex.two_sin, mul_assoc, Complex.I_mul_I]
        push_cast
        ring
      rw [← mul_assoc, ← mul_pow, hdk, mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hk k, ← Complex.ofReal_sum,
      ← Finset.mul_sum, sum_range_four_mul hr0]
    congr 1
    ring
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr0
  have hz₃ : ∑ k ∈ Finset.range (4 * r), D k ^ 2 ≠ 0 := fun h => by
    rw [h, mul_zero, eq_comm, neg_eq_zero] at hz₁
    simp [hr0] at hz₁
  rw [hz, hz₀, div_eq_iff hz₃]
  refine mul_left_cancel₀ (pow_ne_zero 2 hne) ?_
  rw [hz₂, mul_left_comm, hz₁]
  push_cast
  field_simp
  ring

end FurtherProofs.FigureEight
