/-
The q-difference equations of a state integral with translated quantum dilogarithms.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.Exponent
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShiftFactors

/-!
# Elimination of the translations

Let `y l p` be the state integral with the parameters `l` in which each quantum dilogarithm `ψ (Zⱼ)`
is replaced by `ψ (Zⱼ + pⱼ ħ)`.  The functional equation of `ψ` and a translation of the logarithmic
shapes by `ħ u B`, for a combination `u` of the gluing equations, are equations for the function `y`
of two variables.  The translations `p` can be eliminated: the values `y l 0` are the solutions
`FurtherTheorems.StateIntegral.solutions` of the q-difference equations in the parameters alone.

## Main results

* `FurtherTheorems.StateIntegral.mem_solutions_iff_existsUnique`: the two forms of the equations.
-/

noncomputable section

open Finset Matrix MvPolynomial

open scoped Matrix

namespace FurtherTheorems.StateIntegral

variable {ι K : Type*} [Field K] [DecidableEq ι] [Fintype ι]

/-- Induction on vectors of natural numbers. -/
theorem vector_induction {P : (ι → ℕ) → Prop} (h0 : P 0)
    (h : ∀ p j, P p → P (p + Pi.single j 1)) (p : ι → ℕ) : P p := by
  induction hn : ∑ j, p j generalizing p with
  | zero =>
    obtain rfl : p = 0 := by
      funext j
      exact sum_eq_zero_iff.1 hn j (mem_univ j)
    exact h0
  | succ n ih =>
    obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, p j ≠ 0 := exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨p, rfl⟩ : ∃ p' : ι → ℕ, p = p' + Pi.single j 1 := by
      refine ⟨Function.update p j (p j - 1), funext fun i => ?_⟩
      change p i = Function.update p j (p j - 1) i + (Pi.single j 1 : ι → ℕ) i
      rcases eq_or_ne i j with rfl | hi
      · rw [Function.update_self, Pi.single_eq_same]
        omega
      · rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi, add_zero]
    refine h p j (ih p ?_)
    simpa [sum_add_distrib] using hn

variable (D : NeumannZagierDatum ι) (q : K)

/-- The factor in the equations of the solutions. -/
def factor (u l : ι → ℤ) : K :=
  (-1) ^ (u ⬝ᵥ D.ν) *
    q ^ ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B))

variable {D q}

/-- The products `u A · w B` are symmetric. -/
theorem dot_comm (u w : ι → ℤ) : (u ᵥ* D.A) ⬝ᵥ (w ᵥ* D.B) = (w ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) := by
  rw [dotProduct_comm, ← dotProduct_mulVec, ← dotProduct_mulVec, ← mulVec_transpose,
    ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, D.mul_transpose_eq]

/-- The factor of a sum of combinations. -/
theorem factor_add (hq : q ≠ 0) (u w l : ι → ℤ) :
    factor D q (u + w) l = factor D q w l * factor D q u (l + w ᵥ* D.A) := by
  obtain ⟨a, ha⟩ := D.two_dvd_exponent u
  obtain ⟨b, hb⟩ := D.two_dvd_exponent w
  obtain ⟨c, hc⟩ := D.two_dvd_exponent (u + w)
  have h : c = a + b + (w ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) := by
    have := dot_comm (D := D) u w
    simp only [add_dotProduct, Matrix.add_vecMul, dotProduct_add] at hc
    linarith
  rw [factor, factor, factor, ha, hb, hc, add_dotProduct, zpow_add₀ (by norm_num),
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.mul_ediv_cancel_left _ two_ne_zero, h, Matrix.add_vecMul, dotProduct_add, add_dotProduct]
  rw [show a + b + (w ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) + (l ⬝ᵥ u ᵥ* D.B + l ⬝ᵥ w ᵥ* D.B) =
    (b + l ⬝ᵥ w ᵥ* D.B) + (a + (l ⬝ᵥ u ᵥ* D.B + (w ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B))) by ring, zpow_add₀ hq]
  ring

/-- The factor at a translated parameter. -/
theorem factor_add_single (hq : q ≠ 0) (u l : ι → ℤ) (j : ι) :
    factor D q u (l + Pi.single j 1) = factor D q u l * q ^ (u ᵥ* D.B) j := by
  rw [factor, factor, add_dotProduct, single_dotProduct, one_mul, ← add_assoc, zpow_add₀ hq,
    mul_assoc]

/-- The values of a solution of the first equation at positive translations. -/
theorem apply_natCast {y : (ι → ℤ) → (ι → ℤ) → K}
    (h : ∀ l p j, y l (p + Pi.single j 1) = y l p - q ^ (-p j) * y (l + Pi.single j 1) p)
    (p : ι → ℕ) (l : ι → ℤ) :
    y l (fun j => p j) = shiftOperator (shiftFactors q fun j => (p j : ℤ)) (fun l => y l 0) l := by
  induction p using vector_induction generalizing l with
  | h0 =>
    rw [show (fun j => ((0 : ι → ℕ) j : ℤ)) = 0 from rfl, shiftFactors_zero, shiftOperator_one]
    rfl
  | h p j ih =>
    rw [shiftOperator_shiftFactors_add_single, ← ih, ← ih, ← zpow_natCast, ← zpow_neg, ← h]
    congr 1
    funext i
    rcases eq_or_ne i j with rfl | hi <;> simp [*]

/-- Every shift is positive after the subtraction of a combination of the gluing equations. -/
theorem exists_natCast_add (hB : D.B.det ≠ 0) (p : ι → ℤ) :
    ∃ (u : ι → ℤ) (n : ι → ℕ), p = (fun j => (n j : ℤ)) + u ᵥ* D.B := by
  let s : ℤ := -(D.B.det.sign * ∑ j, |p j|)
  let u : ι → ℤ := s • (1 ᵥ* D.B.adjugate)
  have hu (j : ι) : (u ᵥ* D.B) j = -(|D.B.det| * ∑ j, |p j|) := by
    rw [smul_vecMul, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, Pi.smul_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, neg_mul, mul_right_comm,
      ← Int.sign_mul_self_eq_abs]
  have h (j : ι) : 0 ≤ p j - (u ᵥ* D.B) j := by
    have h1 : |p j| ≤ ∑ j, |p j| := single_le_sum (fun i _ => abs_nonneg (p i)) (mem_univ j)
    have h2 : ∑ j, |p j| ≤ |D.B.det| * ∑ j, |p j| :=
      le_mul_of_one_le_left (sum_nonneg fun i _ => abs_nonneg _) (Int.one_le_abs hB)
    rw [hu]
    linarith [neg_abs_le (p j)]
  refine ⟨u, fun j => (p j - (u ᵥ* D.B) j).toNat, funext fun j => ?_⟩
  rw [Pi.add_apply, Int.toNat_of_nonneg (h j), sub_add_cancel]

variable {f : (ι → ℤ) → K}

/-- The equation of a combination `u` of the gluing equations, for more factors on both sides. -/
theorem shiftOperator_shiftFactors_add (hq : q ≠ 0) {u : ι → ℤ} (h : ∀ l,
      shiftOperator (shiftFactors q (u ᵥ* D.B)) f l =
        factor D q u l * shiftOperator (shiftFactors q (-(u ᵥ* D.B))) f (l + u ᵥ* D.A))
    {n m : ι → ℕ} (hn : (fun j => (n j : ℤ)) = (fun j => (m j : ℤ)) + u ᵥ* D.B) (l : ι → ℤ) :
    shiftOperator (shiftFactors q fun j => (n j : ℤ)) f l =
      factor D q u l *
        shiftOperator (shiftFactors q fun j => (m j : ℤ)) f (l + u ᵥ* D.A) := by
  let a : ι → ℕ := fun j => ((u ᵥ* D.B) j).toNat
  let b : ι → ℕ := fun j => (-(u ᵥ* D.B) j).toNat
  replace hn (j : ι) : (n j : ℤ) = m j + (u ᵥ* D.B) j := congrFun hn j
  obtain ⟨d, rfl, rfl⟩ : ∃ d : ι → ℕ, n = a + d ∧ m = b + d := by
    refine ⟨fun j => n j - a j, funext fun j => ?_, funext fun j => ?_⟩ <;>
      simp only [Pi.add_apply, a, b] <;> have := hn j <;> omega
  clear hn
  induction d using vector_induction generalizing l with
  | h0 =>
    have h := h l
    simpa only [shiftFactors, add_zero, Int.toNat_natCast, a, b, Pi.neg_apply] using h
  | h d j ih =>
    rw [← add_assoc, ← add_assoc, shiftOperator_shiftFactors_add_single,
      shiftOperator_shiftFactors_add_single, ih, ih, factor_add_single hq, add_right_comm l]
    have e : (q ^ (a + d) j)⁻¹ * q ^ (u ᵥ* D.B) j = (q ^ (b + d) j)⁻¹ := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add₀ hq]
      congr 1
      simp only [Pi.add_apply, a, b]
      omega
    linear_combination -factor D q u l * shiftOperator (shiftFactors q fun j => ((b + d) j : ℤ)) f
      (l + u ᵥ* D.A + Pi.single j 1) * e

/-- **The q-difference equations with translated quantum dilogarithms.**  A function `f` of the
parameters `l` solves the q-difference equations of the state integral exactly when it is the value
at `p = 0` of a function `y l p` that satisfies the functional equation of the quantum dilogarithms
`ψ (Z + p ħ)` and, for all combinations `u` of the gluing equations, the equation of the translation
of the logarithmic shapes by `ħ u B`.  The function `y` is then unique. -/
theorem mem_solutions_iff_existsUnique (hB : D.B.det ≠ 0) (hq : q ≠ 0) :
    f ∈ solutions D q ↔ ∃! y : (ι → ℤ) → (ι → ℤ) → K,
      (∀ l p j, y l (p + Pi.single j 1) = y l p - q ^ (-p j) * y (l + Pi.single j 1) p) ∧
      (∀ u l p : ι → ℤ, y l (p + u ᵥ* D.B) = (-1) ^ (u ⬝ᵥ D.ν) *
        q ^ ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B)) *
          y (l + u ᵥ* D.A) p) ∧
      ∀ l, y l 0 = f l := by
  rw [mem_solutions]
  constructor
  · intro h
    replace h (u l : ι → ℤ) : shiftOperator (shiftFactors q (u ᵥ* D.B)) f l =
        factor D q u l * shiftOperator (shiftFactors q (-(u ᵥ* D.B))) f (l + u ᵥ* D.A) := h u l
    choose u n hp using exists_natCast_add (D := D) hB
    let y (l p : ι → ℤ) : K := factor D q (u p) l *
      shiftOperator (shiftFactors q fun j => (n p j : ℤ)) f (l + u p ᵥ* D.A)
    have hy {p v : ι → ℤ} {m : ι → ℕ} (hm : p = (fun j => (m j : ℤ)) + v ᵥ* D.B) (l : ι → ℤ) :
        y l p = factor D q v l *
          shiftOperator (shiftFactors q fun j => (m j : ℤ)) f (l + v ᵥ* D.A) := by
      have e : (fun j => (m j : ℤ)) = (fun j => (n p j : ℤ)) + (u p - v) ᵥ* D.B := by
        rw [Matrix.sub_vecMul]
        linear_combination hm.symm.trans (hp p)
      rw [shiftOperator_shiftFactors_add hq (h _) e, ← mul_assoc, ← factor_add hq, sub_add_cancel,
        add_assoc, ← Matrix.add_vecMul, add_sub_cancel]
    refine ⟨y, ⟨fun l p j => ?_, fun w l p => ?_, fun l => ?_⟩, ?_⟩
    · have e : p + Pi.single j 1 =
          (fun i => ((n p + Pi.single j 1 : ι → ℕ) i : ℤ)) + u p ᵥ* D.B := by
        nth_rw 1 [hp p]
        funext i
        rcases eq_or_ne i j with rfl | hi
        · simp only [Pi.add_apply, Pi.single_eq_same]
          push_cast
          ring
        · simp [hi]
      rw [hy e, shiftOperator_shiftFactors_add_single]
      have hj : q ^ (-p j) * q ^ (u p ᵥ* D.B) j = (q ^ n p j)⁻¹ := by
        rw [← zpow_add₀ hq, ← zpow_natCast, ← zpow_neg]
        congr 1
        have := congrFun (hp p) j
        simp only [Pi.add_apply] at this
        linarith
      simp only [y, factor_add_single hq, add_right_comm l]
      rw [← hj]
      ring
    · have e : p + w ᵥ* D.B = (fun i => (n p i : ℤ)) + (u p + w) ᵥ* D.B := by
        nth_rw 1 [hp p]
        rw [Matrix.add_vecMul, add_assoc]
      rw [hy e, factor_add hq, mul_assoc, Matrix.add_vecMul, add_comm (u p ᵥ* D.A), ← add_assoc]
      rfl
    · have e : (0 : ι → ℤ) = (fun i => ((0 : ι → ℕ) i : ℤ)) + 0 ᵥ* D.B := by
        rw [zero_vecMul, add_zero]
        rfl
      rw [hy e, show (fun i => ((0 : ι → ℕ) i : ℤ)) = 0 from rfl, shiftFactors_zero,
        shiftOperator_one, zero_vecMul, add_zero, factor, zero_dotProduct, zero_vecMul, zero_vecMul]
      simp
    · rintro z ⟨h1, h2, hz0⟩
      obtain rfl : (fun l => z l 0) = f := funext hz0
      funext l p
      nth_rw 1 [hp p]
      rw [h2, apply_natCast h1]
      rfl
  · rintro ⟨y, ⟨h1, h2, h0⟩, -⟩ u l
    obtain rfl : (fun l => y l 0) = f := funext h0
    have e (b : ι → ℤ) : shiftFactors q b = shiftFactors q fun j => ((b j).toNat : ℤ) := by
      simp only [shiftFactors, Int.toNat_natCast]
    rw [e, e (-_), ← apply_natCast h1, ← apply_natCast h1, ← h2]
    congr 1
    funext j
    simp only [Pi.add_apply, Pi.neg_apply]
    omega

end FurtherTheorems.StateIntegral

end
