/-
The argument of the theta functions modulo the periods.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel

/-!
# The argument of the theta functions modulo the periods

## Main results

* `FurtherTheory.thetaArgument_zero`: it is `0` for a form without periods.
* `FurtherTheory.thetaArgument_eq_of_sub_int`: it depends on the vectors `a / (2πiħ)` and
  `b / (2πiħ)` modulo the integers.
-/

noncomputable section

open TopologicalRecursion
open scoped Real

namespace FurtherTheory

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

variable (τ) in
/-- The argument for a form without periods. -/
theorem thetaArgument_zero (ħ : ℂ) : thetaArgument τ 0 0 ħ = 0 := by
  have h : ∀ M : Matrix (Fin g) (Fin g) ℝ, M.mulVec (fun _ => 0) = 0 := fun M => M.mulVec_zero
  have h' : τ.mulVec (fun _ => 0) = 0 := τ.mulVec_zero
  simp [thetaArgument, h, h']
  rfl

/-- Only the vectors `a / (2πiħ)` and `b / (2πiħ)` modulo the integers matter. -/
theorem thetaArgument_eq_of_sub_int (hτ : IsUnit (τ.map Complex.im).det) {a a' b b' : Fin g → ℂ}
    {ħ ħ' : ℂ} (m n : Fin g → ℤ)
    (ha : ∀ i, (2 * π * Complex.I * ħ')⁻¹ * a' i = (2 * π * Complex.I * ħ)⁻¹ * a i + m i)
    (hb : ∀ i, (2 * π * Complex.I * ħ')⁻¹ * b' i = (2 * π * Complex.I * ħ)⁻¹ * b i + n i) :
    thetaArgument τ a' b' ħ' = thetaArgument τ a b ħ := by
  have hm : (fun i => (m i : ℂ)) = fun i => (((m i : ℝ)) : ℂ) := funext fun i => by push_cast; rfl
  have hw : (2 * π * Complex.I * ħ')⁻¹ • (b' - τ.mulVec a') =
      (2 * π * Complex.I * ħ)⁻¹ • (b - τ.mulVec a) + ((fun i => (n i : ℂ)) -
        τ.mulVec fun i => (m i : ℂ)) := by
    have ha' : (2 * π * Complex.I * ħ')⁻¹ • a' =
        (2 * π * Complex.I * ħ)⁻¹ • a + fun i => (m i : ℂ) := funext ha
    have hb' : (2 * π * Complex.I * ħ')⁻¹ • b' =
        (2 * π * Complex.I * ħ)⁻¹ • b + fun i => (n i : ℂ) := funext hb
    rw [smul_sub, smul_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ha', hb', Matrix.mulVec_add]
    abel
  have him : ∀ v : Fin g → ℝ, (fun i => (τ.mulVec (fun j => (v j : ℂ)) i).im) =
      (τ.map Complex.im).mulVec v := fun v => by
    funext i
    simp [Matrix.mulVec, dotProduct]
  simp only [thetaArgument, hw]
  generalize (2 * π * Complex.I * ħ)⁻¹ • (b - τ.mulVec a) = w
  have hs : -(τ.map Complex.im)⁻¹.mulVec (fun i =>
      ((w + ((fun i => (n i : ℂ)) - τ.mulVec fun i => (m i : ℂ))) i).im) =
        -(τ.map Complex.im)⁻¹.mulVec (fun i => (w i).im) + fun i => (m i : ℝ) := by
    have e : (fun i => ((w + ((fun i => (n i : ℂ)) - τ.mulVec fun i => (m i : ℂ))) i).im) =
        (fun i => (w i).im) - (τ.map Complex.im).mulVec fun i => (m i : ℝ) := by
      rw [← him, hm]
      funext i
      simp [sub_eq_add_neg]
    rw [e, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hτ, Matrix.one_mulVec,
      neg_sub, sub_eq_neg_add]
  rw [hs]
  generalize -(τ.map Complex.im)⁻¹.mulVec (fun i => (w i).im) = s
  have hr : ∀ i, ((w + ((fun i => (n i : ℂ)) - τ.mulVec fun i => (m i : ℂ))) i +
      τ.mulVec (fun j => (((s + fun i => (m i : ℝ)) j : ℝ) : ℂ)) i).re =
        (w i + τ.mulVec (fun j => (s j : ℂ)) i).re + n i := fun i => by
    have e : (fun j => (((s + fun i => (m i : ℝ)) j : ℝ) : ℂ)) =
        (fun j => (s j : ℂ)) + fun i => (m i : ℂ) := funext fun j => by simp
    rw [e, Matrix.mulVec_add]
    simp
    ring
  have hs' : ∀ i, Int.fract ((s + fun i => (m i : ℝ)) i) = Int.fract (s i) := fun i =>
    Int.fract_add_intCast _ _
  simp only [hr, hs', Int.fract_add_intCast]

end FurtherTheory

end
