/-
Jones's value of the Kauffman polynomial at `a = 1`, `z = 2 cos (2π / 5)` on closed braids.
-/
import Canon.Lemmas.BMW.TowerTrace
import Canon.Lemmas.BraidRep.GaussBraid
import Canon.Lemmas.BraidRep.GaussMarkov
import Canon.Lemmas.BraidRep.GaussRelations
import Canon.Lemmas.BraidRep.GaussTower
import Canon.Lemmas.BraidRep.WeilTrace
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Kauffman polynomial at `a = 1`, `z = 2 cos (2π / 5)` on closed braids

At `a = 1`, `z = 2 cos (2π / 5)` the loop value of Kauffman's invariant `Λ` of regular isotopy is
`√5`, and `Λ` comes from the Gaussian representation of the braid groups on the functions on
`(ℤ/5)ⁿ`: for the character `χ k = e ^ (4πik / 5)` the operators `G i = gaussOp χ (1 / 2) i / √5`,
their inverses `gaussOp χ (-1 / 2) i / √5` and `E i = sumPow χ i / √5` satisfy the relations of
the Birman–Murakami–Wenzl algebras, and the traces divided by `5ⁿ` form a Markov trace.  By the
character formula of the Gaussian representation, `5 |Λ|²` of the closure of a braid is the
number of vectors over `ℤ/5` fixed by the Burau matrix of the braid at `t = -1`, which is the
number of Fox colourings modulo `5`.

## Main results

* `BraidRep.wordProd_smul_gaussOp`: the product of a braid word in multiples of the Gaussian
  operators.
* `BraidRep.gaussOp_three_add_gaussOp_two`, `BraidRep.sum_apply_mul_sq_zmod_five`: the skein
  relation and the Gauss sums over `ℤ/5`.
* `LinkPoly.fifthChar`: the character `k ↦ e ^ (4πik / 5)` of `ℤ/5`.
* `LinkPoly.five_mul_normSq_kauffmanLambda_closureDiagram`: `5 |Λ|²` on the closure diagram of a
  braid word is the number of fixed vectors of the Burau matrix at `t = -1` over `ℤ/5`.
-/

namespace BraidRep

variable {p : ℕ} {n : ℕ}

/-- The product of a braid word in the multiples by `c` of the Gaussian operators is the operator
of the word times a power of `c`. -/
theorem wordProd_smul_gaussOp [NeZero p] (χ : AddChar (ZMod p) ℂ) (c : ℂ)
    (w : List (Fin (n - 1) × Bool)) :
    BMWAlgebraB.wordProd (fun i => c • gaussOp χ 2⁻¹ i) (fun i => c • gaussOp χ (-2⁻¹) i)
      w = c ^ w.length • gaussWord χ w := by
  induction w with
  | nil => simp [BMWAlgebraB.wordProd, gaussWord]
  | cons x w ih =>
    rw [BMWAlgebraB.wordProd] at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, gaussWord, List.length_cons, pow_succ]
    rcases x with ⟨i, _ | _⟩ <;> simp [smul_smul]

/-- A sum over `ℤ/5`. -/
theorem sum_zmod_five {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    ∑ k : ZMod 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

/-- Over `ℤ/5` the Gaussian operators with the parameters `3 = 1 / 2` and `2 = -1 / 2` add up to
a combination of the identity and the sum of the powers. -/
theorem gaussOp_three_add_gaussOp_two (χ : AddChar (ZMod 5) ℂ) (i : Fin (n - 1)) :
    gaussOp χ 3 i + gaussOp χ 2 i =
      (2 - (χ 2 + χ 3)) • (1 : Module.End ℂ ((Fin n → ZMod 5) → ℂ)) +
        (χ 2 + χ 3) • sumPow χ i := by
  have hχ0 : χ 0 = 1 := AddChar.map_zero_eq_one χ
  rw [gaussOp, gaussOp, sumPow, sum_zmod_five, sum_zmod_five, sum_zmod_five,
    show (2 * 0 ^ 2 : ZMod 5) = 0 by decide, show (2 * 1 ^ 2 : ZMod 5) = 2 by decide,
    show (2 * 2 ^ 2 : ZMod 5) = 3 by decide, show (2 * 3 ^ 2 : ZMod 5) = 3 by decide,
    show (2 * 4 ^ 2 : ZMod 5) = 2 by decide, show (3 * 0 ^ 2 : ZMod 5) = 0 by decide,
    show (3 * 1 ^ 2 : ZMod 5) = 3 by decide, show (3 * 2 ^ 2 : ZMod 5) = 2 by decide,
    show (3 * 3 ^ 2 : ZMod 5) = 2 by decide, show (3 * 4 ^ 2 : ZMod 5) = 3 by decide,
    shiftClock_zero, hχ0]
  module

/-- Over `ℤ/5` the quadratic Gauss sums with the parameters `2` and `3`. -/
theorem sum_apply_mul_sq_zmod_five (χ : AddChar (ZMod 5) ℂ) {q : ZMod 5} (hq : q = 2 ∨ q = 3) :
    ∑ k : ZMod 5, χ (q * k ^ 2) = 1 + 2 * (χ 2 + χ 3) := by
  have h0 : χ 0 = 1 := AddChar.map_zero_eq_one _
  rcases hq with rfl | rfl
  · rw [sum_zmod_five, show (2 * 0 ^ 2 : ZMod 5) = 0 by decide,
      show (2 * 1 ^ 2 : ZMod 5) = 2 by decide, show (2 * 2 ^ 2 : ZMod 5) = 3 by decide,
      show (2 * 3 ^ 2 : ZMod 5) = 3 by decide, show (2 * 4 ^ 2 : ZMod 5) = 2 by decide, h0]
    ring
  · rw [sum_zmod_five, show (3 * 0 ^ 2 : ZMod 5) = 0 by decide,
      show (3 * 1 ^ 2 : ZMod 5) = 3 by decide, show (3 * 2 ^ 2 : ZMod 5) = 2 by decide,
      show (3 * 3 ^ 2 : ZMod 5) = 2 by decide, show (3 * 4 ^ 2 : ZMod 5) = 3 by decide, h0]
    ring

end BraidRep

namespace LinkPoly

open Braid Diagram BraidRep

/-- `cos (2π / 5) = (√5 - 1) / 4`. -/
theorem cos_two_mul_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * h5

/-- The character `k ↦ e ^ (4πik / 5)` of `ℤ/5`. -/
noncomputable def fifthChar : AddChar (ZMod 5) ℂ :=
  (ZMod.stdAddChar (N := 5)).mulShift 2

/-- The character `k ↦ e ^ (4πik / 5)` of `ℤ/5` is primitive. -/
theorem isPrimitive_fifthChar : fifthChar.IsPrimitive := by
  intro a ha
  rw [fifthChar, AddChar.mulShift_mulShift]
  refine ZMod.isPrimitive_stdAddChar 5 ?_
  revert a
  decide

/-- The values of the character `k ↦ e ^ (4πik / 5)` at `2` and `3` add up to
`2 cos (2π / 5)`. -/
theorem fifthChar_two_add_fifthChar_three :
    fifthChar 2 + fifthChar 3 = ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
  have h2 : fifthChar 2 = Complex.exp (-(2 * Real.pi / 5 : ℝ) * Complex.I) := by
    rw [fifthChar, AddChar.mulShift_apply, show (2 * 2 : ZMod 5) = ((-1 : ℤ) : ZMod 5) by decide,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  have h3 : fifthChar 3 = Complex.exp ((2 * Real.pi / 5 : ℝ) * Complex.I) := by
    rw [fifthChar, AddChar.mulShift_apply, show (2 * 3 : ZMod 5) = ((1 : ℤ) : ZMod 5) by decide,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [h2, h3, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

/-- **Jones's value of the Kauffman polynomial at `a = 1`, `z = 2 cos (2π / 5)`.**  Every
function `Λ` with the properties of Kauffman's invariant for these parameters satisfies, on the
closure diagram of a braid word `w`, `5 |Λ|² =` the number of vectors over `ℤ/5` fixed by the
Burau matrix of the braid at `t = -1`. -/
theorem five_mul_normSq_kauffmanLambda_closureDiagram {Λ : PD → ℂ}
    (hΛ : IsKauffmanLambda (1 : ℂˣ) ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) Λ) {n : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool)) :
    5 * Complex.normSq (Λ (closureDiagram w)) =
      (Burau.numFixed 5 (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : ℝ) := by
  have hm3 : (-3 : ZMod 5) = 2 := by decide
  have hm2 : (-2 : ZMod 5) = 3 := by decide
  have hq3 : ((2 * 3 : ZMod 5)) ^ 2 = 1 := by decide
  have h30 : (3 : ZMod 5) ≠ 0 := by decide
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have h23 : (2 * 3 : ZMod 5) = 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h3 : (2⁻¹ : ZMod 5) = 3 := inv_eq_of_mul_eq_one_right h23
  have h2 : (-2⁻¹ : ZMod 5) = 2 := by rw [h3, hm3]
  have hχ := isPrimitive_fifthChar
  have hr : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs : (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) = 5 := by
    rw [← Complex.ofReal_mul, hr]
    norm_cast
  have hs0 : (Real.sqrt 5 : ℂ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    norm_num at hs
  have hc : fifthChar 2 + fifthChar 3 = ((Real.sqrt 5 : ℂ) - 1) / 2 := by
    rw [fifthChar_two_add_fifthChar_three, cos_two_mul_pi_div_five]
    push_cast
    ring
  have hz : ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) = ((Real.sqrt 5 : ℂ) - 1) / 2 := by
    rw [← fifthChar_two_add_fifthChar_three, hc]
  have hz0 : ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) ≠ 0 := by
    rw [hz]
    intro h
    have h1 : (Real.sqrt 5 : ℂ) = 1 := by linear_combination 2 * h
    rw [h1] at hs
    norm_num at hs
  have hg : ∀ q : ZMod 5, q = 2 ∨ q = 3 →
      ∑ k : ZMod 5, fifthChar (q * k ^ 2) = (Real.sqrt 5 : ℂ) := by
    intro q hq
    rw [sum_apply_mul_sq_zmod_five fifthChar hq, hc]
    ring
  have hδ : BMWAlgebraB.delta (1 : ℂˣ) (Units.mk0 _ hz0) = (Real.sqrt 5 : ℂ) := by
    rw [BMWAlgebraB.delta, inv_one, Units.val_one, Units.val_inv_eq_inv_val, Units.val_mk0, hz]
    have h2 : (Real.sqrt 5 : ℂ) - 1 ≠ 0 := by
      intro h
      have h1 : (Real.sqrt 5 : ℂ) = 1 := by linear_combination h
      rw [h1] at hs
      norm_num at hs
    field_simp
    linear_combination -hs
  have h5 : ((5 : ℕ) : ℂ) = 5 := Nat.cast_ofNat
  have hsi : (Real.sqrt 5 : ℂ)⁻¹ * (Real.sqrt 5 : ℂ)⁻¹ * 5 = 1 := by
    field_simp
    linear_combination -hs
  have key := BMWAlgebraB.apply_closureDiagram_of_tower (K := ℂ) (a := 1)
    (z := Units.mk0 _ hz0) (by rw [hδ]; exact hs0)
    (fun n => Module.End ℂ ((Fin n → ZMod 5) → ℂ))
    (fun n i => (Real.sqrt 5 : ℂ)⁻¹ • gaussOp fifthChar 3 i)
    (fun n i => (Real.sqrt 5 : ℂ)⁻¹ • gaussOp fifthChar 2 i)
    (fun n i => (Real.sqrt 5 : ℂ)⁻¹ • sumPow fifthChar i)
    (fun n => ((5 : ℂ) ^ n)⁻¹ • LinearMap.trace ℂ ((Fin n → ZMod 5) → ℂ))
    (fun n => addSite)
    (fun n i => by
      have h := gaussOp_mul_gaussOp_neg (n := n) (by norm_num) fifthChar hχ
        h30 i
      rw [hm3, h5] at h
      rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul, hsi, one_smul])
    (fun n i => by
      have h := gaussOp_mul_gaussOp_neg (n := n) (by norm_num) fifthChar hχ
        h20 i
      rw [hm2, h5] at h
      rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul, hsi, one_smul])
    (fun n i => by
      rw [← smul_add, gaussOp_three_add_gaussOp_two, hc, Units.val_mk0, hz, smul_add, smul_smul,
        smul_smul, smul_add, smul_smul]
      congr 2
      · field_simp
        linear_combination -hs
      · ring)
    (fun n i j hij => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [gaussOp_braid fifthChar hq3 i j hij])
    (fun n i j hij => by
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        gaussOp_comm fifthChar 3 3 i j hij])
    (fun n i j hij => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
        sumPow_mul_sumPow_mul_sumPow fifthChar hχ i j hij, h5]
      congr 1
      linear_combination (Real.sqrt 5 : ℂ)⁻¹ * hsi)
    (fun n i j hij => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
        gaussOp_mul_gaussOp_mul_sumPow fifthChar hq3 i j hij,
        hg 3 (Or.inr rfl)]
      congr 1
      field_simp)
    (fun n i j hij => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
        sumPow_mul_gaussOp_mul_gaussOp fifthChar hq3 i j hij,
        hg 3 (Or.inr rfl)]
      congr 1
      field_simp)
    (fun n i => by
      rw [smul_mul_assoc, mul_smul_comm, gaussOp_mul_sumPow, hg 3 (Or.inr rfl), inv_one,
        Units.val_one, one_smul, smul_smul, smul_smul]
      congr 1
      field_simp)
    (fun n i => by
      rw [smul_mul_assoc, mul_smul_comm, sumPow_mul_gaussOp, hg 3 (Or.inr rfl), inv_one,
        Units.val_one, one_smul, smul_smul, smul_smul]
      congr 1
      field_simp)
    (fun n i j hij => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
        sumPow_mul_gaussOp_mul_sumPow fifthChar hχ 3 i j hij, h5, Units.val_one]
      congr 1
      linear_combination (Real.sqrt 5 : ℂ)⁻¹ * hsi)
    (fun n x y => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.trace_mul_comm])
    (by
      rw [LinearMap.smul_apply, LinearMap.trace_one]
      simp)
    (fun n i => by rw [map_smul, addSite_gaussOp])
    (fun n i => by rw [map_smul, addSite_gaussOp])
    (fun n x => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, trace_addSite, h5, smul_eq_mul,
        smul_eq_mul, pow_succ]
      field_simp)
    (fun n x => by
      rw [hδ, LinearMap.smul_apply, LinearMap.smul_apply, mul_smul_comm _ (addSite x), map_smul,
        trace_addSite_mul_gaussOp_last fifthChar hχ, h5, Units.val_one, one_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, pow_succ]
      field_simp)
    (fun n x => by
      rw [hδ, LinearMap.smul_apply, LinearMap.smul_apply, mul_smul_comm _ (addSite x), map_smul,
        trace_addSite_mul_gaussOp_last fifthChar hχ, h5, inv_one, Units.val_one, one_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_succ]
      field_simp)
    hΛ n w
  have hw : BMWAlgebraB.wordProd (fun i => (Real.sqrt 5 : ℂ)⁻¹ • gaussOp fifthChar 3 i)
      (fun i => (Real.sqrt 5 : ℂ)⁻¹ • gaussOp fifthChar 2 i) w =
      (Real.sqrt 5 : ℂ)⁻¹ ^ w.length • gaussWord fifthChar w := by
    have h := wordProd_smul_gaussOp fifthChar (Real.sqrt 5 : ℂ)⁻¹ w
    rwa [h3, hm3] at h
  have hW := normSq_trace_gaussWord (by norm_num) fifthChar hχ w
  have hn5 : Complex.normSq (5 : ℂ) = 5 * 5 := by
    rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_cast, Complex.normSq_ofReal]
  rw [key, hδ, hw, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    map_mul, map_pow, map_pow, map_inv₀, map_inv₀, map_pow, Complex.normSq_ofReal, hr, hn5, hW]
  rw [Nat.cast_ofNat, mul_pow, inv_pow, pow_succ]
  have hA : (5 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hB : (5 : ℝ) ^ w.length ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

end LinkPoly
