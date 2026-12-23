/-
The turn of a rectangle in the coordinates of its ends.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Fields
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Shift

/-!
# The turn in the coordinates of the ends

The turn carries the end `j` of the strip of the height `k` to the end `j + 1` of that of the dual
height.  Between the coordinates of the ends it is an affine map `z ↦ ± z + const` plus a multiple
of `log (1 - v)`, for a variable `v` that decays exponentially in the end, so its derivative, the
rate, tends to `± 1`.  Hence a term of order zero with limits in the ends, read with bounded
structures, turns to one with the permuted limits, negated where the rate is negative.

## Main definitions

* `FloerTheory.RectangleSigns.turnEndMap`, `FloerTheory.RectangleSigns.turnEndRate`: the turn between
  the coordinates and its derivative.

## Main results

* `FloerTheory.RectangleSigns.turnEndMap_below`, `FloerTheory.RectangleSigns.turnEndMap_origin`,
  `FloerTheory.RectangleSigns.turnEndMap_height`, `FloerTheory.RectangleSigns.turnEndMap_above`: the
  coordinates of turned points and the rates.
* `FloerTheory.RectangleSigns.tendsto_turnedTerm_ends`: **the limits of turned terms**.
-/

open Complex Set Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open FloerAnalysis.Gauge (tendsto_clm_comp)
open scoped Real Topology ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k : ℝ}

/-- The correction `(i / π) log (1 - v)`. -/
def endShift (v : ℂ) : ℂ :=
  I / π * log (1 - v)

/-- The variable that decays in each end. -/
def turnEndVar (k : ℝ) : Fin 4 → ℂ → ℂ :=
  ![fun z => cexp (-(π * I * (z - k * I))), fun z => cexp (-(π * I * z)),
    fun z => cexp (-(π * I * z)), cornerExp k]

/-- The turn from the coordinate of an end to that of the next one. -/
def turnEndMap (k : ℝ) : Fin 4 → ℂ → ℂ :=
  ![fun z => z - k * I,
    fun z => z + (dualHeight k - k : ℝ) * I - endShift (cexp (-(π * I * z))),
    fun z => 1 - z + endShift (cexp (-(π * I * z))),
    fun z => 1 - z + k * I - endShift (cornerExp k z)]

/-- The derivative of the turn between the coordinates of the ends. -/
def turnEndRate (k : ℝ) : Fin 4 → ℂ → ℂ :=
  ![fun _ => 1, fun z => (1 - cexp (-(π * I * z)))⁻¹, fun z => -(1 - cexp (-(π * I * z)))⁻¹,
    turnDeriv k]

/-- The sign of the derivative of the turn in each end. -/
def turnEndSign : Fin 4 → ℝ :=
  ![1, 1, -1, -1]

/-- The constant of the abscissa of the turn in each end. -/
def turnEndConst : Fin 4 → ℝ :=
  ![0, 0, 1, 1]

/-- The real part of the correction is less than one half. -/
theorem abs_re_endShift_lt {v : ℂ} (hv : ‖v‖ < 1) : |(endShift v).re| < 1 / 2 := by
  have hre : 0 < (1 - v).re := by
    have := (abs_re_le_norm v).trans_lt hv
    simp only [sub_re, one_re]
    linarith [le_abs_self v.re]
  have harg := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have e : (endShift v).re = -arg (1 - v) / π := by
    simp [endShift, div_re, div_im, log_im, Complex.normSq_ofReal]
    field_simp
  rw [e, abs_div, abs_neg, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  linarith

/-- The exponentials of the two signs of the correction. -/
theorem cexp_endShift {v : ℂ} (hv : v ≠ 1) :
    cexp (π * I * endShift v) = (1 - v)⁻¹ ∧ cexp (-(π * I * endShift v)) = 1 - v := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (π : ℂ) * I * endShift v = -log (1 - v) := by
    rw [endShift]
    field_simp
    rw [I_sq]
    ring
  have h2 := exp_log (sub_ne_zero.2 hv.symm)
  rw [h1, neg_neg, exp_neg, h2]
  exact ⟨rfl, rfl⟩

/-- The derivative of the correction. -/
theorem hasDerivAt_endShift {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) (hv : ‖f z‖ < 1) :
    HasDerivAt (fun z => endShift (f z)) (I / π * (-f' / (1 - f z))) z := by
  refine (((hf.const_sub 1)).clog (mem_slitPlane_iff.2 (Or.inl ?_))).const_mul _
  have := (abs_re_le_norm (f z)).trans_lt hv
  simp only [sub_re, one_re]
  linarith [le_abs_self (f z).re]

/-- Points of abscissas less than two apart with one exponential are equal. -/
theorem eq_of_cexp_pi_mul_I_eq {a b : ℂ} (h : cexp (π * I * a) = cexp (π * I * b))
    (hab : |a.re - b.re| < 2) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e : a = b + (2 * n : ℂ) := by
    refine mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) ?_
    rw [hn]
    ring
  rw [e] at hab
  simp at hab
  have h1 : |(n : ℝ)| < 1 := by linarith [abs_mul (2 : ℝ) n, abs_two (α := ℝ)]
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa [hn0] using e

/-- The exponential of the coordinate at a puncture. -/
theorem cexp_neg_cornerMap {c : ℝ} {y : ℂ} (hy : cornerExp c y ≠ 1) :
    cexp (-(π * I * cornerMap c y)) = 1 - cornerExp c y := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [cornerMap, show -(π * I * (1 + I / π * log (cornerExp c y - 1))) =
    log (cornerExp c y - 1) - π * I by
      field_simp
      linear_combination (-log (cornerExp c y - 1)) * I_sq,
    Complex.exp_sub, exp_log (sub_ne_zero.2 hy), exp_pi_mul_I, div_neg, div_one, neg_sub]

/-- In the closed strip the inverse of the coordinate at a puncture undoes it. -/
theorem cornerInv_cornerMap_closed {c : ℝ} {y : ℂ} (hy : y.re ∈ Icc (0 : ℝ) 1)
    (hy' : cornerExp c y ≠ 1) : cornerInv c (cornerMap c y) = y := by
  refine eq_of_cexp_pi_mul_I_eq ?_ ?_
  · have h := cornerExp_cornerInv (c := c) (w := cornerMap c y) (by
      rw [cexp_neg_cornerMap hy']
      exact fun h => (Complex.exp_ne_zero _ : cornerExp c y ≠ 0) (sub_eq_self.1 h))
    rw [cexp_neg_cornerMap hy', sub_sub_cancel] at h
    simp only [cornerExp] at h
    have h₂ := congrArg (· * cexp (π * I * (c * I))) h
    simp only [← Complex.exp_add] at h₂
    convert h₂ using 2 <;> ring
  · have h₁ := (re_cornerInv (c := c) (re_cornerMap_mem (c := c) hy)).1
    rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2, h₁.1, h₁.2]

/-- In the end below: the point moved down is the coordinate at the origin. -/
theorem turnEndMap_below {z : ℂ} (hv : ‖turnEndVar k 0 z‖ < 1) :
    turnStrip k z = cornerInv 0 (turnEndMap k 0 z) ∧
      turnDeriv k z = turnEndRate k 0 z * (cornerDeriv 0 (turnStrip k z))⁻¹ := by
  refine ⟨rfl, ?_⟩
  have hE : cornerExp k z ≠ 1 := fun h => by
    simp [turnEndVar, cexp_neg_eq_inv_cornerExp, h] at hv
  have h0 : cornerExp k z ≠ 0 := Complex.exp_ne_zero _
  rw [turnDeriv_eq_inv hE, cornerDeriv, cornerExp_zero_turnStrip hE, sub_sub_cancel]
  simp [turnEndRate]
  field_simp

/-- In the end at the origin: the coordinate at the other puncture of the turned point. -/
theorem turnEndMap_origin (hk : 0 < k) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1)
    (hv : ‖turnEndVar k 1 z‖ < 1 - Real.exp (-(π * k))) :
    (turnEndMap k 1 z).re ∈ Icc (0 : ℝ) 1 ∧
      turnStrip k (cornerInv 0 z) = cornerInv (dualHeight k) (turnEndMap k 1 z) ∧
      (cornerDeriv 0 (cornerInv 0 z))⁻¹ * turnDeriv k (cornerInv 0 z) =
        turnEndRate k 1 z * (cornerDeriv (dualHeight k) (turnStrip k (cornerInv 0 z)))⁻¹ := by
  set u := cexp (-(π * I * z)) with hu
  set a := Real.exp (-(π * k)) with ha
  have hv' : ‖u‖ < 1 - a := hv
  have ha0 : 0 < a := Real.exp_pos _
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hv'; linarith
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0.ne'
  have h1a : (1 : ℂ) - a ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    linarith [norm_nonneg u]
  have hua : (1 : ℂ) - u - a ≠ 0 := fun h => by
    have e : u = ((1 - a : ℝ) : ℂ) := by push_cast; linear_combination -h
    have hn : 0 ≤ 1 - a := (norm_nonneg u).trans hv'.le
    rw [e, norm_real, Real.norm_of_nonneg hn] at hv'
    exact lt_irrefl _ hv'
  have h1u : (1 : ℂ) - u ≠ 0 := sub_ne_zero.2 hu1.symm
  have e0 : cornerExp 0 (cornerInv 0 z) = 1 - u := cornerExp_cornerInv hu1
  have ek : cornerExp k (cornerInv 0 z) = (1 - u) / a := by
    rw [cornerExp_eq_mul, e0, ha, div_eq_inv_mul, ← ofReal_inv, ← Real.exp_neg, neg_neg]
  have hEk : cornerExp k (cornerInv 0 z) ≠ 1 := by
    rw [ek, Ne, div_eq_one_iff_eq haC]
    exact fun h => hua (sub_eq_zero.2 h)
  set p := cornerInv 0 z
  set q := turnStrip k p with hq
  have hp : p.re ∈ Icc (0 : ℝ) 1 := (re_cornerInv hz).1
  have hqs : q.re ∈ Icc (0 : ℝ) 1 :=
    (re_cornerInv (c := 0) (w := p - k * I) (by simpa using hp)).1
  have hd : (Real.exp (π * dualHeight k) : ℂ) = (1 - (a : ℂ))⁻¹ := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, ha, ← exp_neg_dualHeight hk, Real.exp_neg,
      inv_inv]
  have eq0 : cornerExp 0 q = 1 - a / (1 - u) := by
    rw [hq, cornerExp_zero_turnStrip hEk, ek, inv_div]
  have ed : cornerExp (dualHeight k) q = (1 - u - a) / ((1 - a) * (1 - u)) := by
    rw [cornerExp_eq_mul, eq0, hd]
    field_simp
  have hEd : 1 - cornerExp (dualHeight k) q = a * u / ((1 - a) * (1 - u)) := by
    rw [ed]
    field_simp
    ring
  have hEd1 : cornerExp (dualHeight k) q ≠ 1 := fun h => by
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at hEd
    simp [haC, hu0, h1a, h1u] at hEd
  have hm : turnEndMap k 1 z = cornerMap (dualHeight k) q := by
    have hlt : |(endShift u).re| < 1 / 2 :=
      abs_re_endShift_lt (hv'.trans (by linarith))
    refine neg_injective (eq_of_cexp_pi_mul_I_eq ?_ ?_)
    · have hL : cexp (π * I * -turnEndMap k 1 z) =
          u * (Real.exp (π * (dualHeight k - k)) : ℂ) * (1 - u)⁻¹ := by
        rw [← (cexp_endShift hu1).1, ofReal_exp, hu, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [turnEndMap, Matrix.cons_val_one, Matrix.cons_val_zero]
        push_cast
        linear_combination ((π : ℂ) * (k - dualHeight k)) * I_sq
      have hR : cexp (π * I * -cornerMap (dualHeight k) q) = 1 - cornerExp (dualHeight k) q := by
        rw [mul_neg]
        exact cexp_neg_cornerMap hEd1
      rw [hL, hR, hEd, mul_sub π, Real.exp_sub, ofReal_div, hd]
      rw [show (Real.exp (π * k) : ℂ) = (a : ℂ)⁻¹ by
        rw [ha, ← ofReal_inv, ← Real.exp_neg, neg_neg]]
      field_simp
    · have h₁ := re_cornerMap_mem (c := dualHeight k) hqs
      have h₂ := abs_lt.1 hlt
      simp only [turnEndMap, Matrix.cons_val_one, Matrix.cons_val_zero, neg_re, sub_re, add_re,
        mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2, h₁.1, h₁.2]
  have hmm : (turnEndMap k 1 z).re ∈ Icc (0 : ℝ) 1 := hm ▸ re_cornerMap_mem hqs
  refine ⟨hmm, ?_, ?_⟩
  · rw [hm]
    exact (cornerInv_cornerMap_closed hqs hEd1).symm
  · rw [turnDeriv_eq_inv hEk, cornerDeriv, cornerDeriv, ek, e0, hEd, ed, sub_sub_cancel]
    simp only [turnEndRate, Matrix.cons_val_one, Matrix.cons_val_zero, ← hu]
    field_simp

/-- In the end at the height: the turned point itself. -/
theorem turnEndMap_height {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1)
    (hv : ‖turnEndVar k 2 z‖ < 1) :
    (turnEndMap k 2 z).re ∈ Icc (0 : ℝ) 1 ∧
      turnStrip k (cornerInv k z) = turnEndMap k 2 z ∧
      (cornerDeriv k (cornerInv k z))⁻¹ * turnDeriv k (cornerInv k z) = turnEndRate k 2 z := by
  set u := cexp (-(π * I * z)) with hu
  have hv' : ‖u‖ < 1 := hv
  have hu1 : u ≠ 1 := fun h => by simp [h] at hv'
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have h1u : (1 : ℂ) - u ≠ 0 := sub_ne_zero.2 hu1.symm
  have ek : cornerExp k (cornerInv k z) = 1 - u := cornerExp_cornerInv hu1
  have hEk : cornerExp k (cornerInv k z) ≠ 1 := by
    rw [ek]
    exact fun h => hu0 (sub_eq_self.1 h)
  set q := turnStrip k (cornerInv k z) with hq
  have hqs : q.re ∈ Icc (0 : ℝ) 1 :=
    (re_cornerInv (c := 0) (w := cornerInv k z - k * I)
      (by simpa using (re_cornerInv (c := k) hz).1)).1
  have hm : q = turnEndMap k 2 z := by
    refine eq_of_cexp_pi_mul_I_eq ?_ ?_
    · have hR : cexp (π * I * turnEndMap k 2 z) = -u * (1 - u)⁻¹ := by
        rw [← (cexp_endShift hu1).1, hu, neg_eq_neg_one_mul, ← exp_pi_mul_I, ← Complex.exp_add,
          ← Complex.exp_add]
        congr 1
        simp [turnEndMap]
        ring
      have hL : cexp (π * I * q) = cornerExp 0 q := by simp [cornerExp]
      rw [hR, hL, hq, cornerExp_zero_turnStrip hEk, ek]
      field_simp
      ring
    · have h₂ := abs_lt.1 (abs_re_endShift_lt hv')
      simp only [turnEndMap, Matrix.cons_val, sub_re, add_re, one_re, ← hu]
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2, hqs.1, hqs.2]
  refine ⟨hm ▸ hqs, hm, ?_⟩
  rw [turnDeriv_eq_inv hEk, cornerDeriv, ek, sub_sub_cancel, inv_div]
  simp only [turnEndRate, Matrix.cons_val, ← hu, show 1 - u - 1 = -u by ring]
  field_simp

/-- In the end above: the turned point itself. -/
theorem turnEndMap_above {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1)
    (hv : ‖turnEndVar k 3 z‖ < 1) :
    (turnEndMap k 3 z).re ∈ Icc (0 : ℝ) 1 ∧ turnStrip k z = turnEndMap k 3 z := by
  have hv' : ‖cornerExp k z‖ < 1 := hv
  have hE1 : cornerExp k z ≠ 1 := fun h => by simp [h] at hv'
  have hE0 : cornerExp k z ≠ 0 := Complex.exp_ne_zero _
  set q := turnStrip k z with hq
  have hqs : q.re ∈ Icc (0 : ℝ) 1 :=
    (re_cornerInv (c := 0) (w := z - k * I) (by simpa using hz)).1
  have hm : q = turnEndMap k 3 z := by
    refine eq_of_cexp_pi_mul_I_eq ?_ ?_
    · have hR : cexp (π * I * turnEndMap k 3 z) =
          -(cornerExp k z)⁻¹ * (1 - cornerExp k z) := by
        rw [← (cexp_endShift hE1).2, cornerExp, neg_eq_neg_one_mul (a := (cexp _)⁻¹),
          ← exp_pi_mul_I, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp [turnEndMap, cornerExp]
        ring
      have hL : cexp (π * I * q) = cornerExp 0 q := by simp [cornerExp]
      rw [hR, hL, hq, cornerExp_zero_turnStrip hE1]
      field_simp
      ring
    · have h₂ := abs_lt.1 (abs_re_endShift_lt hv')
      simp only [turnEndMap, Matrix.cons_val, sub_re, add_re, one_re, mul_re, I_re, I_im,
        ofReal_re, ofReal_im, mul_zero, zero_mul, sub_zero]
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2, hqs.1, hqs.2]
  exact ⟨hm ▸ hqs, hm⟩

/-- **The rate is the derivative.** -/
theorem hasDerivAt_turnEndMap (j : Fin 4) {z : ℂ} (hv : ‖turnEndVar k j z‖ < 1) :
    HasDerivAt (turnEndMap k j) (turnEndRate k j z) z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hu : HasDerivAt (fun z => cexp (-(π * I * z)))
      (cexp (-(π * I * z)) * -(π * I)) z := by
    simpa using (((hasDerivAt_id z).const_mul ((π : ℂ) * I)).neg).cexp
  have hE : HasDerivAt (cornerExp k) (cornerExp k z * (π * I)) z := by
    refine ((((hasDerivAt_id z).sub_const (k * I : ℂ))).const_mul
      ((π : ℂ) * I)).cexp.congr_deriv ?_
    simp [cornerExp]
  have hu' : j = 1 ∨ j = 2 → (1 : ℂ) - cexp (-(π * I * z)) ≠ 0 := fun hj h => by
    rw [sub_eq_zero, eq_comm] at h
    rcases hj with rfl | rfl <;> simp [turnEndVar, h] at hv
  fin_cases j
  · exact (hasDerivAt_id z).sub_const _
  · refine (((hasDerivAt_id z).add_const _).sub (hasDerivAt_endShift hu hv)).congr_deriv ?_
    have := hu' (Or.inl rfl)
    simp only [turnEndRate, Fin.mk_one, Matrix.cons_val]
    generalize cexp (-(π * I * z)) = e at this ⊢
    field_simp
    linear_combination (-e) * I_sq
  · refine (((hasDerivAt_id z).const_sub 1).add (hasDerivAt_endShift hu hv)).congr_deriv ?_
    have := hu' (Or.inr rfl)
    simp only [turnEndRate, Fin.reduceFinMk, Matrix.cons_val]
    generalize cexp (-(π * I * z)) = e at this ⊢
    field_simp
    linear_combination e * I_sq
  · refine ((((hasDerivAt_id z).const_sub 1).add_const _).sub
      (hasDerivAt_endShift hE hv)).congr_deriv ?_
    have h1 : (1 : ℂ) - cornerExp k z ≠ 0 := fun h => by
      rw [sub_eq_zero, eq_comm] at h
      simp [turnEndVar, h] at hv
    simp only [turnEndRate, turnDeriv, cornerDeriv, Fin.reduceFinMk, Matrix.cons_val]
    field_simp
    linear_combination (cornerExp k z) * I_sq

section Limits

variable {ι : Type*} {l : Filter ι} {K : ι → ℝ} {k₀ : ℝ} {n : Filter ℝ} {j : Fin 4}

variable (hK : Tendsto K l (𝓝 k₀))
include hK

/-- In each end the variable tends to zero. -/
theorem tendsto_turnEndVar (j : Fin 4) :
    Tendsto (fun q : ι × ℝ × ℝ => turnEndVar (K q.1) j (equivRealProdCLM.symm q.2))
      (l ×ˢ (n ×ˢ rectangleEndFilter j)) (𝓝 0) := by
  have ht : ∀ m : Filter ℝ, Tendsto (fun q : ι × ℝ × ℝ => q.2.2) (l ×ˢ (n ×ˢ m)) m :=
    fun m => tendsto_snd.comp tendsto_snd
  have hKq : ∀ m : Filter ℝ, Tendsto (fun q : ι × ℝ × ℝ => K q.1) (l ×ˢ (n ×ˢ m)) (𝓝 k₀) :=
    fun m => hK.comp tendsto_fst
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have hn : ∀ (c : ℝ) (x : ℝ × ℝ),
      ‖cexp (-(π * I * (equivRealProdCLM.symm x - c * I)))‖ = Real.exp (π * (x.2 - c)) :=
    fun c x => by simp [Complex.norm_exp, equivRealProdCLM_symm_apply]
  have hn0 : ∀ x : ℝ × ℝ, ‖cexp (-(π * I * equivRealProdCLM.symm x))‖ = Real.exp (π * x.2) :=
    fun x => by simpa using hn 0 x
  have hnE : ∀ (c : ℝ) (x : ℝ × ℝ),
      ‖cornerExp c (equivRealProdCLM.symm x)‖ = Real.exp (π * (c - x.2)) := fun c x => by
    simp [cornerExp, Complex.norm_exp, equivRealProdCLM_symm_apply]
    ring
  fin_cases j <;>
    simp only [turnEndVar, rectangleEndFilter, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, hn, hn0,
      hnE, Real.tendsto_exp_comp_nhds_zero] <;>
    refine (tendsto_const_mul_atBot_of_pos Real.pi_pos).2 ?_
  · simpa [sub_eq_add_neg] using (ht atBot).atBot_add (hKq atBot).neg
  · exact ht atBot
  · exact ht atBot
  · simpa [sub_eq_add_neg, add_comm] using
      (tendsto_neg_atTop_atBot.comp (ht atTop)).atBot_add (hKq atTop)

/-- In each end the variable is eventually small. -/
theorem eventually_turnEndVar_lt (hk₀ : 0 < k₀) (j : Fin 4) :
    ∀ᶠ q : ι × ℝ × ℝ in l ×ˢ (n ×ˢ rectangleEndFilter j), 0 < K q.1 ∧
      ‖turnEndVar (K q.1) j (equivRealProdCLM.symm q.2)‖ < 1 - Real.exp (-(π * K q.1)) := by
  have hKq : Tendsto (fun q : ι × ℝ × ℝ => K q.1) (l ×ˢ (n ×ˢ rectangleEndFilter j)) (𝓝 k₀) :=
    hK.comp tendsto_fst
  have hb := ((Real.continuous_exp.tendsto _).comp (hKq.const_mul π).neg).const_sub 1
  exact (hKq.eventually_const_lt hk₀).and ((tendsto_turnEndVar hK j).norm.eventually_lt hb
    (by simpa using exp_neg_pi_mul_lt_one hk₀))

/-- **The rate tends to the sign.** -/
theorem tendsto_turnEndRate (j : Fin 4) :
    Tendsto (fun q : ι × ℝ × ℝ => turnEndRate (K q.1) j (equivRealProdCLM.symm q.2))
      (l ×ˢ (n ×ˢ rectangleEndFilter j)) (𝓝 (turnEndSign j : ℂ)) := by
  have hv := tendsto_turnEndVar (n := n) hK j
  fin_cases j
  · simpa [turnEndRate, turnEndSign] using tendsto_const_nhds
  · simpa [turnEndRate, turnEndVar, turnEndSign] using
      (hv.const_sub (1 : ℂ)).inv₀ (by simp)
  · simpa [turnEndRate, turnEndVar, turnEndSign] using
      ((hv.const_sub (1 : ℂ)).inv₀ (by simp)).neg
  · simpa [turnEndRate, turnEndVar, turnEndSign, turnDeriv, cornerDeriv] using
      ((hv.div (hv.const_sub (1 : ℂ)) (by simp)).const_add (1 : ℂ)).neg

/-- **The coordinate tends to the next end**, its abscissa to that turned. -/
theorem tendsto_turnEndMap (hk₀ : 0 < k₀) (j : Fin 4) :
    Tendsto (fun q : ι × ℝ × ℝ => (turnEndMap (K q.1) j (equivRealProdCLM.symm q.2)).im)
      (l ×ˢ (n ×ˢ rectangleEndFilter j)) (rectangleEndFilter (j + 1)) ∧
    Tendsto (fun q : ι × ℝ × ℝ => (turnEndMap (K q.1) j (equivRealProdCLM.symm q.2)).re -
        (turnEndSign j * q.2.1 + turnEndConst j))
      (l ×ˢ (n ×ˢ rectangleEndFilter j)) (𝓝 0) := by
  have ht : ∀ m : Filter ℝ, Tendsto (fun q : ι × ℝ × ℝ => q.2.2) (l ×ˢ (n ×ˢ m)) m :=
    fun m => tendsto_snd.comp tendsto_snd
  have hKq : ∀ m : Filter ℝ, Tendsto (fun q : ι × ℝ × ℝ => K q.1) (l ×ˢ (n ×ˢ m)) (𝓝 k₀) :=
    fun m => hK.comp tendsto_fst
  have hd : ∀ m : Filter ℝ, Tendsto (fun q : ι × ℝ × ℝ => dualHeight (K q.1))
      (l ×ˢ (n ×ˢ m)) (𝓝 (dualHeight k₀)) :=
    fun m => (hasDerivAt_dualHeight hk₀).continuousAt.tendsto.comp (hKq m)
  have hs : Tendsto (fun q : ι × ℝ × ℝ =>
      endShift (turnEndVar (K q.1) j (equivRealProdCLM.symm q.2)))
      (l ×ˢ (n ×ˢ rectangleEndFilter j)) (𝓝 0) := by
    have := (((tendsto_turnEndVar (n := n) hK j).const_sub (1 : ℂ)).clog
      (by simp [one_mem_slitPlane])).const_mul (I / π : ℂ)
    simpa [endShift] using this
  have him := (continuous_im.tendsto 0).comp hs
  have hre := (continuous_re.tendsto 0).comp hs
  simp only [zero_im, zero_re, Function.comp_def] at him hre
  fin_cases j <;>
    simp only [turnEndMap, turnEndVar, turnEndSign, turnEndConst, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, zero_add, rectangleEndFilter, Matrix.cons_val,
      equivRealProdCLM_symm_apply,
      add_re, add_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
      I_im, mul_zero, mul_one, sub_zero, add_zero] at him hre ⊢
  · exact ⟨by simpa [sub_eq_add_neg] using (ht atBot).atBot_add (hKq atBot).neg,
      by simpa using tendsto_const_nhds⟩
  · exact ⟨by simpa [sub_eq_add_neg, add_assoc] using
      (ht atBot).atBot_add (((hd atBot).sub (hKq atBot)).sub him), by simpa using hre.neg⟩
  · exact ⟨by simpa using (tendsto_neg_atBot_atTop.comp (ht atBot)).atTop_add him,
      hre.congr fun q => by ring⟩
  · exact ⟨by simpa [sub_eq_add_neg, add_assoc] using
      (tendsto_neg_atTop_atBot.comp (ht atTop)).atBot_add ((hKq atTop).sub him),
      (by simpa using hre.neg : Tendsto _ _ _).congr fun q => by ring⟩

end Limits

/-- **The coordinates of the turned points.** -/
theorem turnEndMap_line (hk : 0 < k) (j : Fin 4) {w : ℝ × ℝ} (hw : w.1 ∈ Icc (0 : ℝ) 1)
    (hv : ‖turnEndVar k j (equivRealProdCLM.symm w)‖ < 1 - Real.exp (-(π * k))) :
    (holoMap (turnEndMap k j) w).1 ∈ Icc (0 : ℝ) 1 ∧
      holoMap (turnStrip k) (rectangleEndLine k j w) =
        rectangleEndLine (dualHeight k) (j + 1) (holoMap (turnEndMap k j) w) := by
  have hz : (equivRealProdCLM.symm w).re ∈ Icc (0 : ℝ) 1 := by
    simpa [equivRealProdCLM_symm_apply] using hw
  have hv1 : ‖turnEndVar k j (equivRealProdCLM.symm w)‖ < 1 :=
    hv.trans (by linarith [Real.exp_pos (-(π * k))])
  fin_cases j
  · refine ⟨by simpa [turnEndMap, holoMap, equivRealProdCLM_apply] using hz, ?_⟩
    simp only [Fin.zero_eta, rectangleEndLine, Matrix.cons_val, id, zero_add, holoMap,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [(turnEndMap_below hv1).1]
  · obtain ⟨h₁, h₂, -⟩ := turnEndMap_origin hk hz hv
    refine ⟨by simpa [holoMap, equivRealProdCLM_apply] using h₁, ?_⟩
    simp only [Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, rectangleEndLine,
      Matrix.cons_val, id, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [h₂]
  · obtain ⟨h₁, h₂, -⟩ := turnEndMap_height hz hv1
    refine ⟨by simpa [holoMap, equivRealProdCLM_apply] using h₁, ?_⟩
    simp only [Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, rectangleEndLine,
      Matrix.cons_val, id, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [h₂]
  · obtain ⟨h₁, h₂⟩ := turnEndMap_above hz hv1
    refine ⟨by simpa [holoMap, equivRealProdCLM_apply] using h₁, ?_⟩
    simp only [Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, rectangleEndLine,
      Matrix.cons_val, id, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [h₂]

/-- A term of order zero read in the coordinates of the four ends, for the structures `L`. -/
def rectangleEndTerm (h : ℝ) (L B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Fin 4 → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ![B, cornerPullTerm 0 (fun q => L q.2) B, cornerPullTerm h (fun q => L q.2) B, B]

/-- **A turned term in the coordinate of an end** is the term in that of the next end under the
action of the rate. -/
theorem rectangleEndTerm_turned (hk : 0 < k) (j : Fin 4) {w : ℝ × ℝ} (hw : w.1 ∈ Icc (0 : ℝ) 1)
    (hv : ‖turnEndVar k j (equivRealProdCLM.symm w)‖ < 1 - Real.exp (-(π * k)))
    {L B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hL : ∀ u, L (holoMap (turnStrip k) (rectangleEndLine k j w))
      (L (holoMap (turnStrip k) (rectangleEndLine k j w)) u) = -u) :
    rectangleEndTerm k (fun x => L (holoMap (turnStrip k) x))
        (turnedTerm (turnStrip k) (turnDeriv k) (fun x => L (holoMap (turnStrip k) x)) B) j w =
      (conjAction (L (holoMap (turnStrip k) (rectangleEndLine k j w)))
          (turnEndRate k j (equivRealProdCLM.symm w))).comp
        (rectangleEndTerm (dualHeight k) L B (j + 1) (holoMap (turnEndMap k j) w)) := by
  have hz : (equivRealProdCLM.symm w).re ∈ Icc (0 : ℝ) 1 := by
    simpa [equivRealProdCLM_symm_apply] using hw
  have hv1 : ‖turnEndVar k j (equivRealProdCLM.symm w)‖ < 1 :=
    hv.trans (by linarith [Real.exp_pos (-(π * k))])
  have hline := (turnEndMap_line hk j hw hv).2
  refine ContinuousLinearMap.ext fun u => ?_
  have hfac : ∀ (M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℂ) (v : Fin d → ℂ),
      cornerFactor M c v = conjAction M c v := fun M c v => by simp [cornerFactor_apply]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add,
      rectangleEndTerm, rectangleEndLine, Matrix.cons_val, id] at hL hline ⊢ <;>
    simp only [cornerPullTerm, ContinuousLinearMap.comp_apply, turnedTerm, hfac]
  · rw [← hline, conjAction_conjAction hL]
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [(turnEndMap_below hv1).2]
  · rw [conjAction_conjAction hL, ← hline, conjAction_conjAction hL]
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [(turnEndMap_origin hk hz hv).2.2]
  · rw [conjAction_conjAction hL, ← hline]
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [(turnEndMap_height hz hv1).2.2]
  · rw [← hline]
    simp [turnEndRate]

/-- **The limits of turned terms**: terms that have limits in the four ends, read with structures
bounded there, turn to terms with the limits of the next ends, negated where the rate is. -/
theorem tendsto_turnedTerm_ends {ι : Type*} {l : Filter ι} {K : ι → ℝ} {k₀ : ℝ}
    (hK : Tendsto K l (𝓝 k₀)) (hk₀ : 0 < k₀) {M : ℝ}
    {L B : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A : Fin 4 → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (j : Fin 4)
    (hL : ∀ᶠ q : ι × ℝ × ℝ in l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j),
      ‖L q.1 (holoMap (turnStrip (K q.1)) (rectangleEndLine (K q.1) j q.2))‖ ≤ M ∧
        ∀ u, L q.1 (holoMap (turnStrip (K q.1)) (rectangleEndLine (K q.1) j q.2))
          (L q.1 (holoMap (turnStrip (K q.1)) (rectangleEndLine (K q.1) j q.2)) u) = -u)
    (hB : Tendsto
      (fun q : ι × ℝ × ℝ => rectangleEndTerm (dualHeight (K q.1)) (L q.1) (B q.1) (j + 1) q.2)
      (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter (j + 1))) (𝓝 (A (j + 1)))) :
    Tendsto (fun q : ι × ℝ × ℝ => rectangleEndTerm (K q.1)
        (fun x => L q.1 (holoMap (turnStrip (K q.1)) x))
        (turnedTerm (turnStrip (K q.1)) (turnDeriv (K q.1))
          (fun x => L q.1 (holoMap (turnStrip (K q.1)) x)) (B q.1)) j q.2)
      (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j)) (𝓝 (turnEndSign j • A (j + 1))) := by
  set m := l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j)
  have hs : ∀ᶠ q : ι × ℝ × ℝ in m, q.2.1 ∈ Icc (0 : ℝ) 1 :=
    (tendsto_fst.comp tendsto_snd).eventually (mem_principal_self _)
  have hv := eventually_turnEndVar_lt (n := 𝓟 (Icc (0 : ℝ) 1)) hK hk₀ j
  have hR : Tendsto (fun q : ι × ℝ × ℝ => (q.1, holoMap (turnEndMap (K q.1) j) q.2)) m
      (l ×ˢ (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter (j + 1))) :=
    tendsto_fst.prodMk ((tendsto_principal.2 ((hs.and hv).mono fun q hq =>
      (turnEndMap_line hq.2.1 j hq.1 hq.2.2).1)).prodMk (tendsto_turnEndMap hK hk₀ j).1)
  have hρ := tendsto_turnEndRate (n := 𝓟 (Icc (0 : ℝ) 1)) hK j
  set y := fun q : ι × ℝ × ℝ =>
    L q.1 (holoMap (turnStrip (K q.1)) (rectangleEndLine (K q.1) j q.2))
  have hre := ((continuous_re.tendsto _).comp hρ).smul_const
    (ContinuousLinearMap.id ℝ (Fin d → ℂ))
  have him : Tendsto (fun q => (turnEndRate (K q.1) j (equivRealProdCLM.symm q.2)).im • y q) m
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((continuous_im.tendsto _).comp hρ).abs.mul_const M)
    filter_upwards [hL] with q hq
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hq.1 (abs_nonneg _)
  have hact : Tendsto
      (fun q => conjAction (y q) (turnEndRate (K q.1) j (equivRealProdCLM.symm q.2)))
      m (𝓝 (turnEndSign j • ContinuousLinearMap.id ℝ (Fin d → ℂ))) := by
    simpa [conjAction, Function.comp_def] using hre.sub him
  have := tendsto_clm_comp hact (hB.comp hR)
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] at this
  refine this.congr' ?_
  filter_upwards [hs, hv, hL] with q h₁ h₂ h₃
  exact (rectangleEndTerm_turned h₂.1 j h₁ h₂.2 h₃.2).symm

end FloerTheory.RectangleSigns

end
