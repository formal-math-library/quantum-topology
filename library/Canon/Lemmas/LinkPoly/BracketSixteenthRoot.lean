/-
The Kauffman bracket at `A = e ^ (-iπ / 8)` and the vectors fixed by the Burau matrix modulo 2.
-/
import Canon.Lemmas.BMW.TowerTrace
import Canon.Lemmas.BraidRep.IsingOp
import Canon.Lemmas.BraidRep.IsingTrace
import Canon.Lemmas.LinkPoly.BracketTwelfthRoot
import Canon.Lemmas.LinkPoly.SkeinModels
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The Kauffman bracket at `A = e ^ (-iπ / 8)`

At `A = e ^ (-iπ / 8)`, where the Jones polynomial is taken at `t = i`, a loop has the value
`δ = -A² - A⁻² = -√2`, and the Temperley–Lieb algebra acts on the functions on `(ℤ/2)ⁿ`: the
generator `i` acts by a multiple of the Ising operator `BraidRep.isingOp χ (A ^ 4) i` of the
character `χ` of `ℤ/2`, its inverse by a multiple of `BraidRep.isingOp χ (-A ^ 4) i`, and the hook
by `δ / 2` times the sum of the powers `BraidRep.sumPow χ i`.  These operators and the traces
divided by `2ⁿ` form a tower to which `BMWAlgebraB.apply_closureDiagram_of_tower` applies, so the
normalised bracket of the closure of a braid word is a trace of the operator of the word.  The
character formula `BraidRep.normSq_trace_isingWord` then gives its modulus, when it is not zero.

All the scalars are polynomials in `A`, and the identities between them follow from
`A ^ 8 = -1`.

## Main results

* `LinkPoly.normBracket_closureDiagram_of_pow_eight`: the normalised bracket of a closed braid
  as a trace of Ising operators, for `A` with `A ^ 8 = -1`.
* `LinkPoly.normSq_normBracket_closureDiagram_eq_zero_or`: at `A = e ^ (-iπ / 8)`, the normalised
  bracket of the closure of a braid is zero, or twice its square modulus is the number of vectors
  over `ℤ/2` fixed by the Burau matrix of the braid at `t = -1`.
-/

noncomputable section

namespace LinkPoly

open Braid Diagram BraidRep

/-! ### The number `A = e ^ (-iπ / 8)` -/

/-- The standard character of `ℤ/2` takes the value `-1` at `1`. -/
theorem stdAddChar_two_one : ZMod.stdAddChar (N := 2) 1 = -1 := by
  have h1 : ((1 : ℤ) : ZMod 2) = 1 := Int.cast_one
  rw [← h1, ZMod.stdAddChar_coe, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- The number `A = e ^ (-iπ / 8)` satisfies `A ^ 8 = -1`. -/
theorem pow_eight_add_one_eq_zero {A : ℂ}
    (hA : A = Complex.exp (-(Real.pi / 8 : ℝ) * Complex.I)) : A ^ 8 + 1 = 0 := by
  have h : A ^ 8 = Complex.exp (-(Real.pi * Complex.I)) := by
    rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-! ### The tower of the Ising operators -/

/-- **The bracket of a closed braid at a primitive sixteenth root of unity as a trace.**  Let `A`
be a complex number with `A ^ 8 = -1` and let `χ` be the standard character of `ℤ/2`.  Then the
normalised bracket of the closure diagram of a braid word on `n + 1` strands is
`δ ^ n / 2 ^ (n + 1)` times the trace of the product of the word in the operators
`κ • isingOp χ (A ^ 4) i` of the generators and `κ' • isingOp χ (-A ^ 4) i` of their inverses,
where `δ = A ^ 6 - A ^ 2`, `κ = (A + A ^ 5) / 2` and `κ' = -(A ^ 3 + A ^ 7) / 2`. -/
theorem normBracket_closureDiagram_of_pow_eight (A : ℂˣ) (hΦ : (A : ℂ) ^ 8 + 1 = 0) {n : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool)) :
    normBracket A (closureDiagram w) =
      ((A : ℂ) ^ 6 - (A : ℂ) ^ 2) ^ n * (((2 : ℂ) ^ (n + 1))⁻¹ *
        LinearMap.trace ℂ _ (BMWAlgebraB.wordProd
          (fun i : Fin (n + 1 - 1) =>
            (((A : ℂ) + (A : ℂ) ^ 5) / 2) •
              isingOp (ZMod.stdAddChar (N := 2)) ((A : ℂ) ^ 4) i)
          (fun i : Fin (n + 1 - 1) =>
            (-((A : ℂ) ^ 3 + (A : ℂ) ^ 7) / 2) •
              isingOp (ZMod.stdAddChar (N := 2)) (-(A : ℂ) ^ 4) i)
          w)) := by
  set χ : AddChar (ZMod 2) ℂ := ZMod.stdAddChar (N := 2)
  set κ : ℂ := ((A : ℂ) + (A : ℂ) ^ 5) / 2
  set κ' : ℂ := -((A : ℂ) ^ 3 + (A : ℂ) ^ 7) / 2
  set δ : ℂ := (A : ℂ) ^ 6 - (A : ℂ) ^ 2
  set c : ℂ := (A : ℂ) ^ 4
  have hχ1 : χ 1 = -1 := stdAddChar_two_one
  have hχp : (χ).IsPrimitive := ZMod.isPrimitive_stdAddChar 2
  have hc : c * c = -1 := by linear_combination hΦ
  have hy : ((A⁻¹ : ℂˣ) : ℂ) = -(A : ℂ) ^ 7 := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-1 : ℂ) * hΦ)
  have hz : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    intro h0
    have h1 : ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) * (((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) *
        (2 + δ)) = 2 := by
      rw [hy]
      linear_combination ((A : ℂ) ^ 12 - (A : ℂ) ^ 8 - (A : ℂ) ^ 4 + 2 * (A : ℂ) ^ 2 - 2) * hΦ
    rw [h0, zero_mul] at h1
    norm_num at h1
  have hδ : BMWAlgebraB.delta (-A ^ 3) (Units.mk0 _ hz) = δ := by
    unfold BMWAlgebraB.delta
    rw [val_inv_neg_pow_three, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val (Units.mk0 _ hz), Units.val_mk0]
    have h1 : -(A : ℂ) ^ 3 + -((A⁻¹ : ℂˣ) : ℂ) ^ 3 =
        (δ + 1) * ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) := by
      rw [hy]
      linear_combination ((A : ℂ) ^ 13 - (A : ℂ)) * hΦ
    rw [h1, mul_inv_cancel_right₀ hz]
    ring
  have hδ2 : δ * δ = 2 := by
    linear_combination ((A : ℂ) ^ 4 - 2) * hΦ
  have hδ0 : BMWAlgebraB.delta (-A ^ 3) (Units.mk0 _ hz) ≠ 0 := by
    rw [hδ]
    intro h0
    rw [h0, zero_mul] at hδ2
    norm_num at hδ2
  have hinv : ∀ (n : ℕ) (i : Fin (n - 1)),
      (κ • isingOp χ c i) * (κ' • isingOp χ (-c) i) =
        (1 : Module.End ℂ ((Fin n → ZMod 2) → ℂ)) := by
    intro n i
    rw [smul_mul_smul_comm, isingOp_mul_isingOp_neg, smul_smul]
    have e : κ * κ' * (1 - c * c) = 1 := by
      linear_combination ((1 / 4) * (A : ℂ) ^ 12 + (1 / 2) * (A : ℂ) ^ 8 -
        (1 / 4) * (A : ℂ) ^ 4 - 1) * hΦ
    rw [e, one_smul]
  have hinv' : ∀ (n : ℕ) (i : Fin (n - 1)),
      (κ' • isingOp χ (-c) i) * (κ • isingOp χ c i) =
        (1 : Module.End ℂ ((Fin n → ZMod 2) → ℂ)) := by
    intro n i
    have h := isingOp_mul_isingOp_neg χ (-c) i
    rw [neg_neg] at h
    rw [smul_mul_smul_comm, h, smul_smul]
    have e : κ' * κ * (1 - -c * -c) = 1 := by
      linear_combination ((1 / 4) * (A : ℂ) ^ 12 + (1 / 2) * (A : ℂ) ^ 8 -
        (1 / 4) * (A : ℂ) ^ 4 - 1) * hΦ
    rw [e, one_smul]
  have hskein : ∀ (n : ℕ) (i : Fin (n - 1)),
      κ • isingOp χ c i + κ' • isingOp χ (-c) i =
        ((Units.mk0 _ hz : ℂˣ) : ℂ) •
          ((1 : Module.End ℂ ((Fin n → ZMod 2) → ℂ)) + (δ / 2) • sumPow χ i) := by
    intro n i
    rw [sumPow_two, isingOp, isingOp, Units.val_mk0, hy]
    have e1 : κ + κ' = ((A : ℂ) + -(A : ℂ) ^ 7) * (1 + δ / 2) := by
      linear_combination ((1 / 2) * (A : ℂ) ^ 5 - (1 / 2) * (A : ℂ)) * hΦ
    have e2 : κ * c + κ' * -c = ((A : ℂ) + -(A : ℂ) ^ 7) * (δ / 2) := by
      linear_combination ((1 / 2) * (A : ℂ) ^ 5 + (1 / 2) * (A : ℂ) ^ 3) * hΦ
    calc _ = (κ + κ') • (1 : Module.End ℂ ((Fin n → ZMod 2) → ℂ)) +
          (κ * c + κ' * -c) • shiftClock χ i 1 := by
          module
      _ = _ := by
          rw [e1, e2]
          module
  have hbraid : ∀ (n : ℕ) (i j : Fin (n - 1)), j.val = i.val + 1 →
      (κ • isingOp χ c i) * (κ • isingOp χ c j) * (κ • isingOp χ c i) =
        (κ • isingOp χ c j) * (κ • isingOp χ c i) * (κ • isingOp χ c j) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      isingOp_braid hχ1 hc i j hij]
  have hfar : ∀ (n : ℕ) (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      (κ • isingOp χ c i) * (κ • isingOp χ c j) =
        (κ • isingOp χ c j) * (κ • isingOp χ c i) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, isingOp_comm χ c c i j hij]
  have heee : ∀ (n : ℕ) (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      ((δ / 2) • sumPow χ i) * ((δ / 2) • sumPow χ j) *
          ((δ / 2) • sumPow χ i) = (δ / 2) • sumPow χ i := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, sumPow_mul_sumPow_mul_sumPow χ hχp i j hij,
      smul_smul, Nat.cast_ofNat]
    congr 1
    linear_combination
      ((1 / 4) * (A : ℂ) ^ 10 - (3 / 4) * (A : ℂ) ^ 6 + (1 / 2) * (A : ℂ) ^ 2) * hΦ
  have hgge : ∀ (n : ℕ) (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      (κ • isingOp χ c i) * (κ • isingOp χ c j) * ((δ / 2) • sumPow χ i) =
        ((δ / 2) • sumPow χ j) * ((δ / 2) • sumPow χ i) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      isingOp_mul_isingOp_mul_sumPow hχ1 hc i j hij, smul_smul]
    congr 1
    linear_combination
      ((1 / 8) * (A : ℂ) ^ 12 + (1 / 4) * (A : ℂ) ^ 8 - (3 / 8) * (A : ℂ) ^ 4) * hΦ
  have hegg : ∀ (n : ℕ) (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      ((δ / 2) • sumPow χ i) * (κ • isingOp χ c j) * (κ • isingOp χ c i) =
        ((δ / 2) • sumPow χ i) * ((δ / 2) • sumPow χ j) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      sumPow_mul_isingOp_mul_isingOp hχ1 hc i j hij, smul_smul]
    congr 1
    linear_combination
      ((1 / 8) * (A : ℂ) ^ 12 + (1 / 4) * (A : ℂ) ^ 8 - (3 / 8) * (A : ℂ) ^ 4) * hΦ
  have hgE : ∀ (n : ℕ) (i : Fin (n - 1)),
      (κ • isingOp χ c i) * ((δ / 2) • sumPow χ i) =
        (((-A ^ 3)⁻¹ : ℂˣ) : ℂ) • ((δ / 2) • sumPow χ i) := by
    intro n i
    rw [smul_mul_smul_comm, isingOp_mul_sumPow, smul_smul, val_inv_neg_pow_three, hy,
      smul_smul]
    congr 1
    linear_combination (-(1 / 2) * (A : ℂ) ^ 19 + (1 / 2) * (A : ℂ) ^ 15 + (1 / 2) * (A : ℂ) ^ 11 -
      (1 / 4) * (A : ℂ) ^ 7 - (1 / 4) * (A : ℂ) ^ 3) * hΦ
  have hEg : ∀ (n : ℕ) (i : Fin (n - 1)),
      ((δ / 2) • sumPow χ i) * (κ • isingOp χ c i) =
        (((-A ^ 3)⁻¹ : ℂˣ) : ℂ) • ((δ / 2) • sumPow χ i) := by
    intro n i
    rw [smul_mul_smul_comm, sumPow_mul_isingOp, smul_smul, val_inv_neg_pow_three, hy,
      smul_smul]
    congr 1
    linear_combination (-(1 / 2) * (A : ℂ) ^ 19 + (1 / 2) * (A : ℂ) ^ 15 + (1 / 2) * (A : ℂ) ^ 11 -
      (1 / 4) * (A : ℂ) ^ 7 - (1 / 4) * (A : ℂ) ^ 3) * hΦ
  have hege : ∀ (n : ℕ) (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      ((δ / 2) • sumPow χ i) * (κ • isingOp χ c j) * ((δ / 2) • sumPow χ i) =
        (((-A ^ 3 : ℂˣ)) : ℂ) • ((δ / 2) • sumPow χ i) := by
    intro n i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm,
      sumPow_mul_isingOp_mul_sumPow hχ1 c i j hij, smul_smul,
      Units.val_neg, Units.val_pow_eq_pow_val, smul_smul]
    congr 1
    linear_combination ((1 / 4) * (A : ℂ) ^ 9 - (1 / 4) * (A : ℂ) ^ 5) * hΦ
  have htr : ∀ (n : ℕ) (x y : Module.End ℂ ((Fin n → ZMod 2) → ℂ)),
      (((2 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 2) → ℂ)) (x * y) =
        (((2 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 2) → ℂ)) (y * x) := by
    intro n x y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.trace_mul_comm]
  have hone : (((2 : ℂ) ^ 1)⁻¹ • LinearMap.trace ℂ ((Fin 1 → ZMod 2) → ℂ)) 1 = 1 := by
    have h := trace_weyl (n := 1) χ hχp 0 0
    rw [weyl_zero_zero, if_pos ⟨rfl, rfl⟩, Nat.cast_ofNat] at h
    rw [LinearMap.smul_apply, h, smul_eq_mul, inv_mul_cancel₀ (by norm_num)]
  have hιG : ∀ (n : ℕ) (i : Fin (n - 1)),
      addSite (κ • isingOp χ c i) =
        κ • isingOp χ c (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) := by
    intro n i
    rw [map_smul, addSite_isingOp]
  have hιG' : ∀ (n : ℕ) (i : Fin (n - 1)),
      addSite (κ' • isingOp χ (-c) i) =
        κ' • isingOp χ (-c) (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) := by
    intro n i
    rw [map_smul, addSite_isingOp]
  have htower : ∀ (n : ℕ) (x : Module.End ℂ ((Fin n → ZMod 2) → ℂ)),
      (((2 : ℂ) ^ (n + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1) → ZMod 2) → ℂ)) (addSite x) =
        (((2 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 2) → ℂ)) x := by
    intro n x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, trace_addSite, Nat.cast_ofNat, smul_eq_mul,
      smul_eq_mul, pow_succ]
    field_simp
  have hstab : ∀ (n : ℕ) (x : Module.End ℂ ((Fin (n + 1) → ZMod 2) → ℂ)),
      BMWAlgebraB.delta (-A ^ 3) (Units.mk0 _ hz) *
          (((2 : ℂ) ^ (n + 1 + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1 + 1) → ZMod 2) → ℂ))
            (addSite x * (κ • isingOp χ c (Fin.last n : Fin (n + 1 + 1 - 1)))) =
        ((-A ^ 3 : ℂˣ) : ℂ) *
          (((2 : ℂ) ^ (n + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1) → ZMod 2) → ℂ)) x := by
    intro n x
    have e : δ * κ = -(A : ℂ) ^ 3 := by
      linear_combination ((1 / 2) * (A : ℂ) ^ 3) * hΦ
    have ht : LinearMap.trace ℂ ((Fin (n + 1 + 1) → ZMod 2) → ℂ)
        (addSite x * (κ • isingOp χ c (Fin.last n : Fin (n + 1 + 1 - 1)))) =
        κ * (2 * LinearMap.trace ℂ ((Fin (n + 1) → ZMod 2) → ℂ) x) := by
      rw [mul_smul_comm, map_smul, trace_addSite_mul_isingOp_last χ hχp, smul_eq_mul]
    rw [hδ, LinearMap.smul_apply, LinearMap.smul_apply, ht, smul_eq_mul, smul_eq_mul,
      Units.val_neg, Units.val_pow_eq_pow_val, ← e, pow_succ (2 : ℂ) (n + 1)]
    field_simp
  have hstab' : ∀ (n : ℕ) (x : Module.End ℂ ((Fin (n + 1) → ZMod 2) → ℂ)),
      BMWAlgebraB.delta (-A ^ 3) (Units.mk0 _ hz) *
          (((2 : ℂ) ^ (n + 1 + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1 + 1) → ZMod 2) → ℂ))
            (addSite x * (κ' • isingOp χ (-c) (Fin.last n : Fin (n + 1 + 1 - 1)))) =
        (((-A ^ 3)⁻¹ : ℂˣ) : ℂ) *
          (((2 : ℂ) ^ (n + 1))⁻¹ • LinearMap.trace ℂ ((Fin (n + 1) → ZMod 2) → ℂ)) x := by
    intro n x
    have e : δ * κ' = -(-(A : ℂ) ^ 7) ^ 3 := by
      linear_combination (-(A : ℂ) ^ 13 + (1 / 2) * (A : ℂ) ^ 5) * hΦ
    have ht : LinearMap.trace ℂ ((Fin (n + 1 + 1) → ZMod 2) → ℂ)
        (addSite x * (κ' • isingOp χ (-c) (Fin.last n : Fin (n + 1 + 1 - 1)))) =
        κ' * (2 * LinearMap.trace ℂ ((Fin (n + 1) → ZMod 2) → ℂ) x) := by
      rw [mul_smul_comm, map_smul, trace_addSite_mul_isingOp_last χ hχp, smul_eq_mul]
    rw [hδ, LinearMap.smul_apply, LinearMap.smul_apply, ht, smul_eq_mul, smul_eq_mul,
      val_inv_neg_pow_three, hy, ← e, pow_succ (2 : ℂ) (n + 1)]
    field_simp
  have key := BMWAlgebraB.apply_closureDiagram_of_tower (K := ℂ) (a := -A ^ 3)
    (z := Units.mk0 _ hz) hδ0
    (fun n => Module.End ℂ ((Fin n → ZMod 2) → ℂ))
    (fun n i => κ • isingOp χ c i)
    (fun n i => κ' • isingOp χ (-c) i)
    (fun n i => (δ / 2) • sumPow χ i)
    (fun n => ((2 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 2) → ℂ))
    (fun n => addSite)
    hinv hinv' hskein hbraid hfar heee hgge hegg hgE hEg hege htr hone hιG hιG' htower hstab
    hstab' (isKauffmanLambda_normBracket A) n w
  rw [key, hδ]
  rfl

/-- The number `A = e ^ (-iπ / 8)` satisfies `A ^ 4 = -i`. -/
theorem pow_four_eq_neg_I {A : ℂ} (hA : A = Complex.exp (-(Real.pi / 8 : ℝ) * Complex.I)) :
    A ^ 4 = -Complex.I := by
  have h : A ^ 4 = Complex.exp (-(Real.pi / 2 * Complex.I)) := by
    rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- **The Jones polynomial at `t = i`.**  At `A = e ^ (-iπ / 8)` the normalised Kauffman bracket
of the closure diagram of a braid word `w` is zero, or it satisfies `2 |⟨D⟩|² =` the number of
vectors over `ℤ/2` fixed by the Burau matrix of the braid at `t = -1`. -/
theorem normSq_normBracket_closureDiagram_eq_zero_or (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (-(Real.pi / 8 : ℝ) * Complex.I)) {n : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool)) :
    Complex.normSq (normBracket A (closureDiagram w)) = 0 ∨
      2 * Complex.normSq (normBracket A (closureDiagram w)) =
        (Burau.numFixed 2 (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : ℝ) := by
  have hΦ := pow_eight_add_one_eq_zero hA
  have hA4 := pow_four_eq_neg_I hA
  have hnorm : ‖(A : ℂ)‖ = 1 := by
    rw [hA, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hd : Complex.normSq ((A : ℂ) ^ 6 - (A : ℂ) ^ 2) = 2 := by
    have h2 : ((A : ℂ) ^ 6 - (A : ℂ) ^ 2) ^ 2 = 2 := by
      linear_combination ((A : ℂ) ^ 4 - 2) * hΦ
    rw [Complex.normSq_eq_norm_sq, ← norm_pow, h2]
    norm_num
  have hk : Complex.normSq (((A : ℂ) + (A : ℂ) ^ 5) / 2) = 1 / 2 := by
    have e : ((A : ℂ) ^ 6 - (A : ℂ) ^ 2) * (((A : ℂ) + (A : ℂ) ^ 5) / 2) = -(A : ℂ) ^ 3 := by
      linear_combination ((1 / 2) * (A : ℂ) ^ 3) * hΦ
    have h := congrArg Complex.normSq e
    rw [map_mul, hd, Complex.normSq_neg, map_pow, Complex.normSq_eq_norm_sq (A : ℂ), hnorm] at h
    linarith
  have hk' : Complex.normSq (-((A : ℂ) ^ 3 + (A : ℂ) ^ 7) / 2) = 1 / 2 := by
    have e : ((A : ℂ) ^ 6 - (A : ℂ) ^ 2) * (-((A : ℂ) ^ 3 + (A : ℂ) ^ 7) / 2) = (A : ℂ) ^ 5 := by
      linear_combination (-(1 / 2) * (A : ℂ) ^ 5) * hΦ
    have h := congrArg Complex.normSq e
    rw [map_mul, hd, map_pow, Complex.normSq_eq_norm_sq (A : ℂ), hnorm] at h
    linarith
  rw [normBracket_closureDiagram_of_pow_eight A hΦ w, hA4, neg_neg, wordProd_smul_isingOp,
    map_smul, smul_eq_mul, map_mul, map_mul, map_mul, map_pow, map_inv₀, map_pow,
    Complex.normSq_ofNat, normSq_prod_map_bif hk hk', hd]
  rcases normSq_trace_isingWord (ZMod.stdAddChar (N := 2)) (ZMod.isPrimitive_stdAddChar 2) w
    with h0 | h
  · left
    rw [h0, mul_zero, mul_zero, mul_zero]
  · right
    rw [h]
    have hL : ((1 : ℝ) / 2) ^ w.length * 2 ^ w.length = 1 := by
      rw [← mul_pow]
      norm_num
    have h4 : ((2 : ℝ) * 2) ^ (n + 1) = 2 * 2 ^ n * (2 * 2 ^ n) := by
      rw [mul_pow, pow_succ]
      ring
    rw [h4, pow_succ (2 : ℝ) n]
    field_simp
    rw [hL, one_mul]

end LinkPoly
