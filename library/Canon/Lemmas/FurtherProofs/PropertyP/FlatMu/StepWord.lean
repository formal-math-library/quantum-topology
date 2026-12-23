/-
Combinations of words in the holonomies of a torus with smooth steps as coefficients.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TwoLines
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignModel

/-!
# Words with smooth steps

Let `U` and `V` be the holonomies of a flat connection on a torus with a hole.  A combination of the
words `1`, `U`, `V`, `U V` and of their products with a fixed number, whose coefficients are smooth
steps in the coordinates, is a section over the torus.  It has zeros only if `U = V = -1`.  There is
a second section of this kind, which has zeros only if `U = V = 1`.

## Main definitions

* `FurtherProofs.PropertyP.pieceStep`: the two steps.
* `FurtherProofs.PropertyP.stepWord`: the combination of the words.
* `FurtherProofs.PropertyP.signWord`: the two sections.

## Main results

* `FurtherProofs.PropertyP.signWord_add_one`, `FurtherProofs.PropertyP.dist_signWord_add_I`: the
  translations.
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two smooth steps from `0` to `1`, the second one begins where the first one ends. -/
def pieceStep (i : Fin 2) (r : ℝ) : ℝ := Real.smoothTransition (5 * r - 3 / 2 - (i : ℕ))

theorem pieceStep_mem (i : Fin 2) (r : ℝ) : pieceStep i r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_pieceStep (i : Fin 2) : ContDiff ℝ ∞ (pieceStep i) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem pieceStep_eq_zero (i : Fin 2) {r : ℝ} (h : r ≤ 3 / 10) : pieceStep i r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith)

theorem pieceStep_eq_one (i : Fin 2) {r : ℝ} (h : 7 / 10 ≤ r) : pieceStep i r = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    linarith)

theorem pieceStep_zero_eq_one {r : ℝ} (h : 1 / 2 ≤ r) : pieceStep 0 r = 1 :=
  Real.smoothTransition.one_of_one_le (by
    push_cast [Fin.val_zero]
    linarith)

theorem pieceStep_one_eq_zero {r : ℝ} (h : r ≤ 1 / 2) : pieceStep 1 r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    push_cast [Fin.val_one]
    linarith)

/-- At every place one of the two steps is constant. -/
theorem exists_pieceStep_eq (r : ℝ) : ∃ i, pieceStep i r = 0 ∨ pieceStep i r = 1 := by
  rcases le_total r (1 / 2) with h | h
  exacts [⟨1, .inl (pieceStep_one_eq_zero h)⟩, ⟨0, .inr (pieceStep_zero_eq_one h)⟩]

/-- A path of quaternions from `1` to `U`. -/
def stepTo (U : ℍ[ℝ]) (i : Fin 2) (r : ℝ) : ℍ[ℝ] :=
  ((1 - pieceStep i r : ℝ) : ℍ[ℝ]) + pieceStep i r • U

section Step

variable {U V : ℍ[ℝ]} {i : Fin 2} {r ε : ℝ}

theorem stepTo_of_le (h : r ≤ 3 / 10) : stepTo U i r = 1 := by
  simp [stepTo, pieceStep_eq_zero i h]

theorem stepTo_of_ge (h : 7 / 10 ≤ r) : stepTo U i r = U := by
  simp [stepTo, pieceStep_eq_one i h]

theorem norm_stepTo_le (hU : ‖U‖ = 1) : ‖stepTo U i r‖ ≤ 1 :=
  norm_chord_le hU (pieceStep_mem i r)

theorem stepTo_one : stepTo 1 i r = 1 := by
  rw [stepTo, ← Quaternion.coe_one, Quaternion.smul_coe, ← Quaternion.coe_add]
  congr 1
  ring

/-- What nearly commutes with `U` nearly commutes with the path. -/
theorem norm_stepTo_mul_sub_le (h : ‖U * V - V * U‖ ≤ ε) :
    ‖stepTo U i r * V - V * stepTo U i r‖ ≤ ε := by
  have h0 := pieceStep_mem i r
  have h1 : stepTo U i r * V - V * stepTo U i r = pieceStep i r • (U * V - V * U) := by
    rw [stepTo, add_mul, mul_add, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
      smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  rw [h1, norm_smul, Real.norm_of_nonneg h0.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h0.2).trans h

end Step

/-- The combination of the two words, as a function of the coordinates of a sheet. -/
def stepWord (U V J : ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  stepTo U 0 z.re * stepTo V 0 z.im + stepTo U 1 z.re * stepTo V 1 z.im * J

section Word

variable {U V J : ℍ[ℝ]} {ε : ℝ} {z : ℂ}

theorem norm_stepWord_le (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hJ : ‖J‖ = 1) : ‖stepWord U V J z‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hJ, mul_one]
  have h : ∀ i, ‖stepTo U i z.re‖ * ‖stepTo V i z.im‖ ≤ 1 := fun i =>
    mul_le_one₀ (norm_stepTo_le hU) (norm_nonneg _) (norm_stepTo_le hV)
  linarith [h 0, h 1]

/-- Near the corner of the unit square. -/
theorem stepWord_of_le (hz : z.re ≤ 3 / 10) (hz' : z.im ≤ 3 / 10) : stepWord U V J z = 1 + J := by
  simp [stepWord, stepTo_of_le hz, stepTo_of_le hz']

/-- Translation in the real direction. -/
theorem stepWord_add_one (hz : |z.re| ≤ 3 / 10) :
    stepWord U V J (z + 1) = U * stepWord U V J z := by
  have h := abs_le.1 hz
  have h1 : ∀ i, stepTo U i (z + 1).re = U := fun i => stepTo_of_ge (by simp; linarith)
  have h2 : ∀ i, stepTo U i z.re = 1 := fun i => stepTo_of_le h.2
  have h3 : (z + 1).im = z.im := by simp
  simp only [stepWord, h1, h2, h3, one_mul, mul_add, mul_assoc]

/-- Translation in the imaginary direction, if `U` and `V` nearly commute. -/
theorem dist_stepWord_add_I (hz : |z.im| ≤ 3 / 10) (hJ : ‖J‖ = 1) (h : ‖U * V - V * U‖ ≤ ε) :
    dist (stepWord U V J (z + Complex.I)) (V * stepWord U V J z) ≤ 2 * ε := by
  have hz' := abs_le.1 hz
  have h1 : ∀ i, stepTo V i (z + Complex.I).im = V := fun i => stepTo_of_ge (by simp; linarith)
  have h2 : ∀ i, stepTo V i z.im = 1 := fun i => stepTo_of_le hz'.2
  have h3 : (z + Complex.I).re = z.re := by simp
  have h4 : stepWord U V J (z + Complex.I) - V * stepWord U V J z =
      (stepTo U 0 z.re * V - V * stepTo U 0 z.re) +
        (stepTo U 1 z.re * V - V * stepTo U 1 z.re) * J := by
    simp only [stepWord, h1, h2, h3]
    noncomm_ring
  rw [dist_eq_norm, h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hJ, mul_one]
  linarith [norm_stepTo_mul_sub_le (i := 0) (r := z.re) h,
    norm_stepTo_mul_sub_le (i := 1) (r := z.re) h]

/-- Translation in the imaginary direction on the lower sheet. -/
theorem stepWord_one_add_I : stepWord U 1 J (z + Complex.I) = stepWord U 1 J z := by
  simp [stepWord, stepTo_one]

theorem norm_mul_stepWord_one_sub_le (hJ : ‖J‖ = 1) (h : ‖U * J - J * U‖ ≤ ε) :
    ‖J * stepWord U 1 J z - stepWord U 1 J z * J‖ ≤ 2 * ε := by
  have h2 : J * stepWord U 1 J z - stepWord U 1 J z * J =
      -((stepTo U 0 z.re * J - J * stepTo U 0 z.re) +
        (stepTo U 1 z.re * J - J * stepTo U 1 z.re) * J) := by
    simp only [stepWord, stepTo_one, mul_one]
    noncomm_ring
  rw [h2, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hJ, mul_one]
  linarith [norm_stepTo_mul_sub_le (i := 0) (r := z.re) h,
    norm_stepTo_mul_sub_le (i := 1) (r := z.re) h]

end Word

section Turn

variable {J X : ℍ[ℝ]} {ε t : ℝ} {z : ℂ} {σ : ℤˣ}

theorem norm_turnTowards_le (hJ : ‖J‖ = 1) : ‖turnTowards J t‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_one, hJ, mul_one, mul_one]
  exact (add_le_add (Real.abs_cos_le_one t) (Real.abs_sin_le_one t)).trans_eq (by norm_num)

/-- If the square of `J` is nearly `-1`, then the multiplication by the turned number is nearly
injective. -/
theorem norm_le_norm_mul_turnTowards (hJ : ‖J‖ = 1) (h : ‖J * J + 1‖ ≤ ε) :
    ‖X‖ ≤ 2 * ‖X * turnTowards J t‖ + ‖X‖ * ε := by
  have h1 : X = X * turnTowards J t * turnTowards J (-t) + Real.sin t ^ 2 • (X * (J * J + 1)) := by
    have h2 : turnTowards J t * turnTowards J (-t) = 1 - Real.sin t ^ 2 • (J * J + 1) := by
      simp only [turnTowards, Real.cos_neg, Real.sin_neg, mul_add, add_mul, smul_mul_smul_comm,
        mul_one, one_mul]
      match_scalars
      · linear_combination Real.sin_sq_add_cos_sq t
      · ring
      · ring
    rw [mul_assoc, h2, mul_sub, mul_one, mul_smul_comm, sub_add_cancel]
  have h2 : ‖Real.sin t ^ 2 • (X * (J * J + 1))‖ ≤ ‖X‖ * ε := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one t)).trans ?_
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have h3 : ‖X * turnTowards J t * turnTowards J (-t)‖ ≤ 2 * ‖X * turnTowards J t‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_turnTowards_le hJ) (norm_nonneg _)
  calc ‖X‖ = _ := congrArg norm h1
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h3 h2

/-- A number near `1` at the corners of the unit square, which is multiplied by the sign `σ` if one
goes from one square to the next one. -/
def signTurn (σ : ℤˣ) (J : ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  turnTowards J (Real.pi * (signAngle σ * (turns z.re + turns z.im)))

theorem signTurn_of_abs_le (hz : |z.re| ≤ 3 / 10) (hz' : |z.im| ≤ 3 / 10) : signTurn σ J z = 1 := by
  rw [signTurn, turns_eq_zero (hz.trans (by norm_num)), turns_eq_zero (hz'.trans (by norm_num))]
  simp [turnTowards_zero]

theorem signTurn_add_one : signTurn σ J (z + 1) = σ • signTurn σ J z := by
  have h := turns_add_int z.re 1
  rw [signTurn, signTurn, Units.smul_def, ← turnTowards_add_signAngle]
  congr 2
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
  rw [Int.cast_one] at h
  rw [h]
  ring

theorem signTurn_add_I : signTurn σ J (z + Complex.I) = σ • signTurn σ J z := by
  have h := turns_add_int z.im 1
  rw [signTurn, signTurn, Units.smul_def, ← turnTowards_add_signAngle]
  congr 2
  simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero]
  rw [Int.cast_one] at h
  rw [h]
  ring

end Turn

/-- The combination of the words which has zeros only if `U` and `V` are `-σ`. -/
def signWord (σ : ℤˣ) (U V J : ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  stepWord (σ • U) (σ • V) J z * signTurn σ J z

section SignWord

variable {σ : ℤˣ} {U V J : ℍ[ℝ]} {ε : ℝ} {z : ℂ}

private theorem smul_mul_smul_self (σ : ℤˣ) (X Y : ℍ[ℝ]) : (σ • X) * (σ • Y) = X * Y := by
  rw [smul_mul_smul_comm, Int.units_mul_self, one_smul]

theorem norm_signWord_le (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hJ : ‖J‖ = 1) :
    ‖signWord σ U V J z‖ ≤ 4 := by
  rw [signWord, norm_mul]
  exact (mul_le_mul (norm_stepWord_le ((norm_units_zsmul _ _).trans hU)
    ((norm_units_zsmul _ _).trans hV) hJ) (norm_turnTowards_le hJ) (norm_nonneg _)
      zero_le_two).trans_eq (by norm_num)

theorem signWord_of_abs_le (hz : |z.re| ≤ 3 / 10) (hz' : |z.im| ≤ 3 / 10) :
    signWord σ U V J z = 1 + J := by
  rw [signWord, stepWord_of_le (abs_le.1 hz).2 (abs_le.1 hz').2, signTurn_of_abs_le hz hz', mul_one]

/-- Translation in the real direction. -/
theorem signWord_add_one (hz : |z.re| ≤ 3 / 10) :
    signWord σ U V J (z + 1) = U * signWord σ U V J z := by
  rw [signWord, signWord, stepWord_add_one hz, signTurn_add_one, smul_mul_assoc, smul_mul_smul_self,
    mul_assoc]

/-- Translation in the imaginary direction near the corner. -/
theorem signWord_add_I_of_abs_le (hz : |z.re| ≤ 3 / 10) (hz' : |z.im| ≤ 3 / 10) :
    signWord σ U V J (z + Complex.I) = V * (1 + J) := by
  have h2 : ∀ i, stepTo (σ • V) i (z.im + 1) = σ • V := fun i =>
    stepTo_of_ge (by linarith [(abs_le.1 hz').1])
  have h3 : ∀ i, stepTo (σ • U) i z.re = 1 := fun i => stepTo_of_le (abs_le.1 hz).2
  rw [signWord, signTurn_add_I, signTurn_of_abs_le hz hz', stepWord]
  simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero, h2, h3, one_mul]
  rw [smul_mul_assoc, ← smul_add, smul_mul_smul_self, mul_one, mul_add, mul_one]

/-- Translation in the imaginary direction, if `U` and `V` nearly commute. -/
theorem dist_signWord_add_I (hz : |z.im| ≤ 3 / 10) (hJ : ‖J‖ = 1) (h : ‖U * V - V * U‖ ≤ ε) :
    dist (signWord σ U V J (z + Complex.I)) (V * signWord σ U V J z) ≤ 4 * ε := by
  have h1 := dist_stepWord_add_I (U := σ • U) (V := σ • V) hz hJ (ε := ε) (by
    rwa [smul_mul_smul_self, smul_mul_smul_self])
  have h2 : V * signWord σ U V J z =
      ((σ • V) * stepWord (σ • U) (σ • V) J z) * signTurn σ J (z + Complex.I) := by
    rw [signWord, signTurn_add_I, smul_mul_assoc, smul_mul_smul_self, mul_assoc]
  rw [h2, signWord, dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm]
  exact (mul_le_mul h1 (norm_turnTowards_le hJ) (norm_nonneg _)
    (dist_nonneg.trans h1)).trans_eq (by ring)

/-- The word without the turn is nearly bounded by the word. -/
theorem norm_stepWord_le_norm_signWord (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hJ : ‖J‖ = 1)
    (h : ‖J * J + 1‖ ≤ ε) :
    ‖stepWord (σ • U) (σ • V) J z‖ ≤ 2 * (‖signWord σ U V J z‖ + ε) := by
  have h1 := norm_le_norm_mul_turnTowards (X := stepWord (σ • U) (σ • V) J z)
    (t := Real.pi * (signAngle σ * (turns z.re + turns z.im))) hJ h
  have h2 := norm_stepWord_le (z := z) ((norm_units_zsmul σ U).trans hU)
    ((norm_units_zsmul σ V).trans hV) hJ
  have h3 := mul_le_mul_of_nonneg_right h2 ((norm_nonneg _).trans h)
  rw [signWord, signTurn]
  linarith

end SignWord

end FurtherProofs.PropertyP
