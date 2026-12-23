/-
The Kauffman bracket at `A = e ^ (-iπ / 12)` and the vectors fixed by the Burau matrix modulo 3.
-/
import Canon.Lemmas.BMW.TowerTrace
import Canon.Lemmas.BraidRep.GaussBraid
import Canon.Lemmas.BraidRep.GaussMarkov
import Canon.Lemmas.BraidRep.GaussRelations
import Canon.Lemmas.BraidRep.GaussTower
import Canon.Lemmas.BraidRep.WeilTrace
import Canon.Lemmas.LinkPoly.SkeinModels
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The Kauffman bracket at `A = e ^ (-iπ / 12)`

At `A = e ^ (-iπ / 12)`, where the Jones polynomial is taken at `t = e ^ (iπ / 3)`, a loop has the
value `δ = -A² - A⁻² = -√3`, and the Temperley–Lieb algebra acts on the functions on `(ℤ/3)ⁿ`:
the generator `i` acts by a multiple of the Gaussian operator `BraidRep.gaussOp χ (1 / 2) i` of
the standard character `χ` of `ℤ/3`, its inverse by a multiple of `BraidRep.gaussOp χ (-1 / 2) i`,
and the hook by `δ / 3` times the sum of the powers `BraidRep.sumPow χ i`.  These operators and
the traces divided by `3ⁿ` form a tower to which `BMWAlgebraB.apply_closureDiagram_of_tower`
applies, so the normalised bracket of the closure of a braid word is a trace of the operator of
the word.  The character formula `BraidRep.normSq_trace_gaussWord` then gives its modulus.

All the scalars are polynomials in `A`, and the identities between them follow from the fact
that `A` is a root of the cyclotomic polynomial `X ^ 8 - X ^ 4 + 1`.

## Main results

* `LinkPoly.normBracket_closureDiagram_of_cyclotomic`: the normalised bracket of a closed braid
  as a trace of Gaussian operators, for `A` a root of `X ^ 8 - X ^ 4 + 1` with `χ 1 = -A ^ 4`.
* `LinkPoly.three_mul_normSq_normBracket_closureDiagram`: at `A = e ^ (-iπ / 12)`, three times
  the square modulus of the normalised bracket of the closure of a braid is the number of vectors
  over `ℤ/3` fixed by the Burau matrix of the braid at `t = -1`.
-/

noncomputable section

namespace BraidRep

/-! ### The Gaussian operators for `p = 3` -/

/-- For `p = 3` a Gaussian operator is a combination of the identity and the sum of powers. -/
theorem gaussOp_three (χ : AddChar (ZMod 3) ℂ) (q : ZMod 3) {n : ℕ} (i : Fin (n - 1)) :
    gaussOp χ q i = (1 - χ q) • (1 : Module.End ℂ ((Fin n → ZMod 3) → ℂ)) + χ q • sumPow χ i := by
  have h0 : shiftClock χ i (0 : ZMod 3) = 1 := shiftClock_zero χ i
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h4 : q * (2 : ZMod 3) ^ 2 = q := by
    have : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [this, mul_one]
  unfold gaussOp sumPow
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h0, h4]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    AddChar.map_zero_eq_one, one_smul, one_pow, mul_one]
  module

/-- The product of a braid word in the scaled Gaussian operators for `p = 3` is a scalar times
the operator of the word. -/
theorem wordProd_smul_gaussOp_three (χ : AddChar (ZMod 3) ℂ) (c c' : ℂ) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    BMWAlgebraB.wordProd (fun i => c • gaussOp χ 2 i) (fun i => c' • gaussOp χ 1 i) w =
      (w.map fun a => bif a.2 then c else c').prod • gaussWord χ w := by
  induction w with
  | nil => simp [BMWAlgebraB.wordProd, gaussWord]
  | cons a w ih =>
    have h2 : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
    have h1 : (-2 : ZMod 3) = 1 := by decide
    unfold BMWAlgebraB.wordProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, gaussWord, h2, h1]
    cases a.2 <;> simp [smul_smul, mul_comm]

end BraidRep

namespace LinkPoly

open Braid Diagram BraidRep

/-- The square modulus of a product of numbers of the same square modulus. -/
theorem normSq_prod_map_bif {c c' : ℂ} {r : ℝ} (hc : Complex.normSq c = r)
    (hc' : Complex.normSq c' = r) {α : Type*} (w : List (α × Bool)) :
    Complex.normSq (w.map fun a => bif a.2 then c else c').prod = r ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.length_cons, pow_succ']
    cases a.2 <;> simp [hc, hc']


/-! ### The number `A = e ^ (-iπ / 12)` -/

/-- The standard character of `ℤ/3` takes the value `-A ^ 4` at `1` for `A = e ^ (-iπ / 12)`. -/
theorem stdAddChar_three_one {A : ℂ} (hA : A = Complex.exp (-(Real.pi / 12 : ℝ) * Complex.I)) :
    ZMod.stdAddChar (N := 3) 1 = -A ^ 4 := by
  have h1 : ((1 : ℤ) : ZMod 3) = 1 := Int.cast_one
  rw [← h1, ZMod.stdAddChar_coe, hA, ← Complex.exp_nat_mul, neg_eq_neg_one_mul (Complex.exp _),
    ← Complex.exp_pi_mul_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The number `A = e ^ (-iπ / 12)` is a root of the cyclotomic polynomial `X ^ 8 - X ^ 4 + 1`. -/
theorem pow_eight_sub_pow_four_add_one_eq_zero {A : ℂ}
    (hA : A = Complex.exp (-(Real.pi / 12 : ℝ) * Complex.I)) : A ^ 8 - A ^ 4 + 1 = 0 := by
  have hne : (ZMod.stdAddChar (N := 3)) ≠ 1 := by
    have h := ZMod.isPrimitive_stdAddChar 3 (one_ne_zero)
    rwa [AddChar.mulShift_one] at h
  have hsum := AddChar.sum_eq_zero_of_ne_one hne
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h2 : (2 : ZMod 3) = 1 + 1 := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    AddChar.map_zero_eq_one, h2, AddChar.map_add_eq_mul, stdAddChar_three_one hA] at hsum
  linear_combination hsum

/-! ### The tower of the Gaussian operators -/

/-- **The bracket of a closed braid at a primitive 24th root of unity as a trace.**  Let `A` be a
root of `X ^ 8 - X ^ 4 + 1` at which the standard character of `ℤ/3` takes the value `-A ^ 4`.
Then the normalised bracket of the closure diagram of a braid word on `n + 1` strands is
`δ ^ n / 3 ^ (n + 1)` times the trace of the product of the word in the operators
`κ • gaussOp χ 2 i` of the generators and `κ' • gaussOp χ 1 i` of their inverses, where
`δ = A ^ 6 - 2 A ^ 2`, `κ = (A + A ^ 5) / 3` and `κ' = (A ^ 3 - 2 A ^ 7) / 3`. -/
theorem normBracket_closureDiagram_of_cyclotomic (A : ℂˣ)
    (hΦ : (A : ℂ) ^ 8 - (A : ℂ) ^ 4 + 1 = 0)
    (hχ : ZMod.stdAddChar (N := 3) 1 = -(A : ℂ) ^ 4) {n : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool)) :
    normBracket A (closureDiagram w) =
      ((A : ℂ) ^ 6 - 2 * (A : ℂ) ^ 2) ^ n * (((3 : ℂ) ^ (n + 1))⁻¹ *
        LinearMap.trace ℂ _ (BMWAlgebraB.wordProd
          (fun i : Fin (n + 1 - 1) =>
            (((A : ℂ) + (A : ℂ) ^ 5) / 3) • gaussOp (ZMod.stdAddChar (N := 3)) 2 i)
          (fun i : Fin (n + 1 - 1) =>
            (((A : ℂ) ^ 3 - 2 * (A : ℂ) ^ 7) / 3) • gaussOp (ZMod.stdAddChar (N := 3)) 1 i)
          w)) := by
  set χ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar (N := 3)
  set κ : ℂ := ((A : ℂ) + (A : ℂ) ^ 5) / 3
  set κ' : ℂ := ((A : ℂ) ^ 3 - 2 * (A : ℂ) ^ 7) / 3
  set δ : ℂ := (A : ℂ) ^ 6 - 2 * (A : ℂ) ^ 2
  have hy : ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ) ^ 3 - (A : ℂ) ^ 7 := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-1 : ℂ) * hΦ)
  have hz : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    intro h0
    have h1 : ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) * (((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) *
        (2 + δ)) = 1 := by
      rw [hy]
      linear_combination ((A : ℂ) ^ 12 - 3 * (A : ℂ) ^ 8 + (A : ℂ) ^ 4 + 2 * (A : ℂ) ^ 2 - 1) * hΦ
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hδ : BMWAlgebraB.delta (-A ^ 3) (Units.mk0 _ hz) = δ := by
    unfold BMWAlgebraB.delta
    rw [val_inv_neg_pow_three, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val (Units.mk0 _ hz), Units.val_mk0]
    have h1 : -(A : ℂ) ^ 3 + -((A⁻¹ : ℂˣ) : ℂ) ^ 3 =
        (δ + 1) * ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) := by
      rw [hy]
      linear_combination ((A : ℂ) ^ 13 - 2 * (A : ℂ) ^ 9 + (A : ℂ) ^ 5 - (A : ℂ)) * hΦ
    rw [h1, mul_inv_cancel_right₀ hz]
    ring
  have hδ0 : BMWAlgebraB.delta (-A ^ 3) (Units.mk0 _ hz) ≠ 0 := by
    rw [hδ]
    intro h0
    have h3 : δ * δ = 3 := by
      linear_combination ((A : ℂ) ^ 4 - 3) * hΦ
    rw [h0, zero_mul] at h3
    norm_num at h3
  have hp : (3 : ℕ) ≠ 2 := by decide
  have hχp : (χ).IsPrimitive := ZMod.isPrimitive_stdAddChar 3
  have hχ2 : χ 2 = (A : ℂ) ^ 4 - 1 := by
    have h2 : (2 : ZMod 3) = 1 + 1 := by decide
    rw [h2, AddChar.map_add_eq_mul, hχ]
    linear_combination hΦ
  have hγ : ∑ k : ZMod 3, χ (2 * k ^ 2) = 2 * (A : ℂ) ^ 4 - 1 := by
    have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have h8 : (2 : ZMod 3) * 2 ^ 2 = 2 := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h8, zero_pow two_ne_zero, mul_zero, AddChar.map_zero_eq_one, one_pow, mul_one, hχ2]
    ring
  have hq2 : ((2 : ZMod 3) * 2) ^ 2 = 1 := by decide
  have hinv : ∀ (n : ℕ) (i : Fin (n - 1)),
      (κ • gaussOp χ 2 i) * (κ' • gaussOp χ 1 i) =
        (1 : Module.End ℂ ((Fin n → ZMod 3) → ℂ)) := by
    intro n i
    have h := gaussOp_mul_gaussOp_neg hp χ hχp (q := 2) (by decide) i
    have h1 : (-2 : ZMod 3) = 1 := by decide
    rw [h1] at h
    rw [smul_mul_smul_comm, h, smul_smul, Nat.cast_ofNat]
    have e : κ * κ' * 3 = 1 := by
      linear_combination ((-2 / 3) * (A : ℂ) ^ 4 - 1) * hΦ
    rw [e, one_smul]
  have hinv' : ∀ (n : ℕ) (i : Fin (n - 1)),
      (κ' • gaussOp χ 1 i) * (κ • gaussOp χ 2 i) =
        (1 : Module.End ℂ ((Fin n → ZMod 3) → ℂ)) := by
    intro n i
    have h := gaussOp_mul_gaussOp_neg hp χ hχp (q := 1) (by decide) i
    have h1 : (-1 : ZMod 3) = 2 := by decide
    rw [h1] at h
    rw [smul_mul_smul_comm, h, smul_smul, Nat.cast_ofNat]
    have e : κ' * κ * 3 = 1 := by
      linear_combination ((-2 / 3) * (A : ℂ) ^ 4 - 1) * hΦ
    rw [e, one_smul]
  have hskein : ∀ (n : ℕ) (i : Fin (n - 1)),
      κ • gaussOp χ 2 i + κ' • gaussOp χ 1 i =
        ((Units.mk0 _ hz : ℂˣ) : ℂ) •
          ((1 : Module.End ℂ ((Fin n → ZMod 3) → ℂ)) + (δ / 3) • sumPow χ i) := by
    intro n i
    rw [gaussOp_three, gaussOp_three, hχ, hχ2, Units.val_mk0, hy]
    have e1 : κ * (1 - ((A : ℂ) ^ 4 - 1)) + κ' * (1 - -(A : ℂ) ^ 4) =
        (A : ℂ) + ((A : ℂ) ^ 3 - (A : ℂ) ^ 7) := by
      linear_combination ((-2 / 3) * (A : ℂ) ^ 3 - (1 / 3) * (A : ℂ)) * hΦ
    have e2 : κ * ((A : ℂ) ^ 4 - 1) + κ' * (-(A : ℂ) ^ 4) =
        ((A : ℂ) + ((A : ℂ) ^ 3 - (A : ℂ) ^ 7)) * (δ / 3) := by
      linear_combination
        ((1 / 3) * (A : ℂ) ^ 5 + (2 / 3) * (A : ℂ) ^ 3 - (1 / 3) * (A : ℂ)) * hΦ
    calc _ = (κ * (1 - ((A : ℂ) ^ 4 - 1)) + κ' * (1 - -(A : ℂ) ^ 4)) •
          (1 : Module.End ℂ ((Fin n → ZMod 3) → ℂ)) +
          (κ * ((A : ℂ) ^ 4 - 1) + κ' * (-(A : ℂ) ^ 4)) • sumPow χ i := by
          module
      _ = _ := by
          rw [e1, e2]
          module
  have hbraid : ∀ (n : ℕ) (i j : Fin (n - 1)), j.val = i.val + 1 →
      (κ • gaussOp χ 2 i) * (κ • gaussOp χ 2 j) *
          (κ • gaussOp χ 2 i) =
        (κ • gaussOp χ 2 j) * (κ • gaussOp χ 2 i) *
          (κ • gaussOp χ 2 j) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      gaussOp_braid χ hq2 i j hij]
  have hfar : ∀ (n : ℕ) (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      (κ • gaussOp χ 2 i) * (κ • gaussOp χ 2 j) =
        (κ • gaussOp χ 2 j) * (κ • gaussOp χ 2 i) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, gaussOp_comm χ 2 2 i j hij]
  have heee : ∀ (n : ℕ) (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      ((δ / 3) • sumPow χ i) * ((δ / 3) • sumPow χ j) *
          ((δ / 3) • sumPow χ i) = (δ / 3) • sumPow χ i := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, sumPow_mul_sumPow_mul_sumPow χ hχp i j hij,
      smul_smul, Nat.cast_ofNat]
    congr 1
    linear_combination
      ((1 / 9) * (A : ℂ) ^ 10 - (5 / 9) * (A : ℂ) ^ 6 + (2 / 3) * (A : ℂ) ^ 2) * hΦ
  have hgge : ∀ (n : ℕ) (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      (κ • gaussOp χ 2 i) * (κ • gaussOp χ 2 j) *
          ((δ / 3) • sumPow χ i) =
        ((δ / 3) • sumPow χ j) * ((δ / 3) • sumPow χ i) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      gaussOp_mul_gaussOp_mul_sumPow χ hq2 i j hij, hγ, smul_smul]
    congr 1
    linear_combination
      ((2 / 27) * (A : ℂ) ^ 12 + (1 / 27) * (A : ℂ) ^ 8 - (10 / 27) * (A : ℂ) ^ 4) * hΦ
  have hegg : ∀ (n : ℕ) (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      ((δ / 3) • sumPow χ i) * (κ • gaussOp χ 2 j) *
          (κ • gaussOp χ 2 i) =
        ((δ / 3) • sumPow χ i) * ((δ / 3) • sumPow χ j) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      sumPow_mul_gaussOp_mul_gaussOp χ hq2 i j hij, hγ, smul_smul]
    congr 1
    linear_combination
      ((2 / 27) * (A : ℂ) ^ 12 + (1 / 27) * (A : ℂ) ^ 8 - (10 / 27) * (A : ℂ) ^ 4) * hΦ
  have hgE : ∀ (n : ℕ) (i : Fin (n - 1)),
      (κ • gaussOp χ 2 i) * ((δ / 3) • sumPow χ i) =
        (((-A ^ 3)⁻¹ : ℂˣ) : ℂ) • ((δ / 3) • sumPow χ i) := by
    intro n i
    rw [smul_mul_smul_comm, gaussOp_mul_sumPow, hγ, smul_smul, val_inv_neg_pow_three, hy,
      smul_smul]
    congr 1
    linear_combination ((-1 / 3) * (A : ℂ) ^ 19 + (4 / 3) * (A : ℂ) ^ 15 -
      (4 / 3) * (A : ℂ) ^ 11 - (1 / 9) * (A : ℂ) ^ 7 + (2 / 9) * (A : ℂ) ^ 3) * hΦ
  have hEg : ∀ (n : ℕ) (i : Fin (n - 1)),
      ((δ / 3) • sumPow χ i) * (κ • gaussOp χ 2 i) =
        (((-A ^ 3)⁻¹ : ℂˣ) : ℂ) • ((δ / 3) • sumPow χ i) := by
    intro n i
    rw [smul_mul_smul_comm, sumPow_mul_gaussOp, hγ, smul_smul, val_inv_neg_pow_three, hy,
      smul_smul]
    congr 1
    linear_combination ((-1 / 3) * (A : ℂ) ^ 19 + (4 / 3) * (A : ℂ) ^ 15 -
      (4 / 3) * (A : ℂ) ^ 11 - (1 / 9) * (A : ℂ) ^ 7 + (2 / 9) * (A : ℂ) ^ 3) * hΦ
  have hege : ∀ (n : ℕ) (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      ((δ / 3) • sumPow χ i) * (κ • gaussOp χ 2 j) *
          ((δ / 3) • sumPow χ i) =
        (((-A ^ 3 : ℂˣ)) : ℂ) • ((δ / 3) • sumPow χ i) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm,
      sumPow_mul_gaussOp_mul_sumPow χ hχp 2 i j hij, smul_smul, Nat.cast_ofNat,
      Units.val_neg, Units.val_pow_eq_pow_val, smul_smul]
    congr 1
    linear_combination ((1 / 9) * (A : ℂ) ^ 9 - (2 / 9) * (A : ℂ) ^ 5) * hΦ
  have htr : ∀ (n : ℕ) (x y : Module.End ℂ ((Fin n → ZMod 3) → ℂ)),
      (((3 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 3) → ℂ)) (x * y) =
        (((3 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 3) → ℂ)) (y * x) := by
    intro n x y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.trace_mul_comm]
  have hone : (((3 : ℂ) ^ 1)⁻¹ • LinearMap.trace ℂ ((Fin 1 → ZMod 3) → ℂ)) 1 = 1 := by
    have h := trace_weyl (n := 1) χ hχp 0 0
    rw [weyl_zero_zero, if_pos ⟨rfl, rfl⟩, Nat.cast_ofNat] at h
    rw [LinearMap.smul_apply, h, smul_eq_mul, inv_mul_cancel₀ (by norm_num)]
  have hιG : ∀ (n : ℕ) (i : Fin (n - 1)),
      addSite (κ • gaussOp χ 2 i) =
        κ • gaussOp χ 2 (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) := by
    intro n i
    rw [map_smul, addSite_gaussOp]
  have hιG' : ∀ (n : ℕ) (i : Fin (n - 1)),
      addSite (κ' • gaussOp χ 1 i) =
        κ' • gaussOp χ 1 (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) := by
    intro n i
    rw [map_smul, addSite_gaussOp]
  have htower : ∀ (n : ℕ) (x : Module.End ℂ ((Fin n → ZMod 3) → ℂ)),
      (((3 : ℂ) ^ (n + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1) → ZMod 3) → ℂ)) (addSite x) =
        (((3 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 3) → ℂ)) x := by
    intro n x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, trace_addSite, Nat.cast_ofNat, smul_eq_mul,
      smul_eq_mul, pow_succ]
    field_simp
  have hstab : ∀ (n : ℕ) (x : Module.End ℂ ((Fin (n + 1) → ZMod 3) → ℂ)),
      BMWAlgebraB.delta (-A ^ 3) (Units.mk0 _ hz) *
          (((3 : ℂ) ^ (n + 1 + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1 + 1) → ZMod 3) → ℂ))
            (addSite x * (κ • gaussOp χ 2 (Fin.last n : Fin (n + 1 + 1 - 1)))) =
        ((-A ^ 3 : ℂˣ) : ℂ) *
          (((3 : ℂ) ^ (n + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1) → ZMod 3) → ℂ)) x := by
    intro n x
    have e : δ * κ = -(A : ℂ) ^ 3 := by
      linear_combination ((1 / 3) * (A : ℂ) ^ 3) * hΦ
    have ht : LinearMap.trace ℂ ((Fin (n + 1 + 1) → ZMod 3) → ℂ)
        (addSite x * (κ • gaussOp χ 2 (Fin.last n : Fin (n + 1 + 1 - 1)))) =
        κ * (3 * LinearMap.trace ℂ ((Fin (n + 1) → ZMod 3) → ℂ) x) := by
      rw [mul_smul_comm, map_smul, trace_addSite_mul_gaussOp_last χ hχp, smul_eq_mul,
        Nat.cast_ofNat]
    rw [hδ, LinearMap.smul_apply, LinearMap.smul_apply, ht, smul_eq_mul, smul_eq_mul,
      Units.val_neg, Units.val_pow_eq_pow_val, ← e, pow_succ (3 : ℂ) (n + 1)]
    field_simp
  have hstab' : ∀ (n : ℕ) (x : Module.End ℂ ((Fin (n + 1) → ZMod 3) → ℂ)),
      BMWAlgebraB.delta (-A ^ 3) (Units.mk0 _ hz) *
          (((3 : ℂ) ^ (n + 1 + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1 + 1) → ZMod 3) → ℂ))
            (addSite x * (κ' • gaussOp χ 1 (Fin.last n : Fin (n + 1 + 1 - 1)))) =
        (((-A ^ 3)⁻¹ : ℂˣ) : ℂ) *
          (((3 : ℂ) ^ (n + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1) → ZMod 3) → ℂ)) x := by
    intro n x
    have e : δ * κ' = -((A : ℂ) ^ 3 - (A : ℂ) ^ 7) ^ 3 := by
      linear_combination
        (-(A : ℂ) ^ 13 + 2 * (A : ℂ) ^ 9 - (2 / 3) * (A : ℂ) ^ 5) * hΦ
    have ht : LinearMap.trace ℂ ((Fin (n + 1 + 1) → ZMod 3) → ℂ)
        (addSite x * (κ' • gaussOp χ 1 (Fin.last n : Fin (n + 1 + 1 - 1)))) =
        κ' * (3 * LinearMap.trace ℂ ((Fin (n + 1) → ZMod 3) → ℂ) x) := by
      rw [mul_smul_comm, map_smul, trace_addSite_mul_gaussOp_last χ hχp, smul_eq_mul,
        Nat.cast_ofNat]
    rw [hδ, LinearMap.smul_apply, LinearMap.smul_apply, ht, smul_eq_mul, smul_eq_mul,
      val_inv_neg_pow_three, hy, ← e, pow_succ (3 : ℂ) (n + 1)]
    field_simp
  have key := BMWAlgebraB.apply_closureDiagram_of_tower (K := ℂ) (a := -A ^ 3)
    (z := Units.mk0 _ hz) hδ0
    (fun n => Module.End ℂ ((Fin n → ZMod 3) → ℂ))
    (fun n i => κ • gaussOp χ 2 i)
    (fun n i => κ' • gaussOp χ 1 i)
    (fun n i => (δ / 3) • sumPow χ i)
    (fun n => ((3 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 3) → ℂ))
    (fun n => addSite)
    hinv hinv' hskein hbraid hfar heee hgge hegg hgE hEg hege htr hone hιG hιG' htower hstab
    hstab' (isKauffmanLambda_normBracket A) n w
  rw [key, hδ]
  rfl

/-- **The Jones polynomial at `t = e ^ (iπ / 3)`.**  At `A = e ^ (-iπ / 12)` the normalised
Kauffman bracket of the closure diagram of a braid word `w` satisfies `3 |⟨D⟩|² =` the number of
vectors over `ℤ/3` fixed by the Burau matrix of the braid at `t = -1`. -/
theorem three_mul_normSq_normBracket_closureDiagram (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (-(Real.pi / 12 : ℝ) * Complex.I)) {n : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool)) :
    3 * Complex.normSq (normBracket A (closureDiagram w)) =
      (Burau.numFixed 3 (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : ℝ) := by
  have hΦ := pow_eight_sub_pow_four_add_one_eq_zero hA
  have hnorm : ‖(A : ℂ)‖ = 1 := by
    rw [hA, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hd : Complex.normSq ((A : ℂ) ^ 6 - 2 * (A : ℂ) ^ 2) = 3 := by
    have h3 : ((A : ℂ) ^ 6 - 2 * (A : ℂ) ^ 2) ^ 2 = 3 := by
      linear_combination ((A : ℂ) ^ 4 - 3) * hΦ
    rw [Complex.normSq_eq_norm_sq, ← norm_pow, h3]
    norm_num
  have hk : Complex.normSq (((A : ℂ) + (A : ℂ) ^ 5) / 3) = 1 / 3 := by
    have e : ((A : ℂ) ^ 6 - 2 * (A : ℂ) ^ 2) * (((A : ℂ) + (A : ℂ) ^ 5) / 3) = -(A : ℂ) ^ 3 := by
      linear_combination ((1 / 3) * (A : ℂ) ^ 3) * hΦ
    have h := congrArg Complex.normSq e
    rw [map_mul, hd, Complex.normSq_neg, map_pow, Complex.normSq_eq_norm_sq (A : ℂ), hnorm] at h
    linarith
  have hk' : Complex.normSq (((A : ℂ) ^ 3 - 2 * (A : ℂ) ^ 7) / 3) = 1 / 3 := by
    have e : ((A : ℂ) ^ 6 - 2 * (A : ℂ) ^ 2) * (((A : ℂ) ^ 3 - 2 * (A : ℂ) ^ 7) / 3) *
        (A : ℂ) ^ 3 = -1 := by
      linear_combination ((-2 / 3) * (A : ℂ) ^ 8 + (A : ℂ) ^ 4 + 1) * hΦ
    have h := congrArg Complex.normSq e
    rw [map_mul, map_mul, hd, Complex.normSq_neg, map_pow, Complex.normSq_eq_norm_sq (A : ℂ),
      hnorm, map_one] at h
    linarith
  rw [normBracket_closureDiagram_of_cyclotomic A hΦ (stdAddChar_three_one hA) w,
    wordProd_smul_gaussOp_three, map_smul, smul_eq_mul, map_mul, map_mul, map_mul, map_pow,
    map_inv₀, map_pow, Complex.normSq_ofNat, normSq_prod_map_bif hk hk',
    normSq_trace_gaussWord (by decide) (ZMod.stdAddChar (N := 3))
      (ZMod.isPrimitive_stdAddChar 3) w, hd, Nat.cast_ofNat, mul_pow]
  have hL : ((1 : ℝ) / 3) ^ w.length * 3 ^ w.length = 1 := by
    rw [← mul_pow]
    norm_num
  field_simp
  linear_combination
    (3 * 3 ^ n * (Burau.numFixed 3 (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : ℝ)) * hL

end LinkPoly
