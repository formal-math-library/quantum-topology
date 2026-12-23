import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Turning a field of bases of the plane to the standard one

A continuous field of negatively oriented bases of the plane is joined to the constant one
`(-1, 0), (0, 1)` by contracting the plane to `(1, 0)` while multiplying by a complex exponential
and bringing the second vector to a quarter turn of the first.

## Main definitions

* `HigherFusion.FingerTurn.turnField F`: the family of fields.

## Main results

* `HigherFusion.FingerTurn.turnField_det`, `HigherFusion.FingerTurn.turnField_zero`,
  `HigherFusion.FingerTurn.turnField_one`, `HigherFusion.FingerTurn.continuous_turnField`
-/

open Set

noncomputable section

namespace HigherFusion.FingerTurn

/-- A point of the plane moved to the base point `(1, 0)`. -/
def contract (τ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := ((1 - τ) * w.1 + τ, (1 - τ) * w.2)

/-- A vector of the plane as a complex number, the first coordinate reversed. -/
def toComplex (v : ℝ × ℝ) : ℂ := ⟨-v.1, v.2⟩

variable (F : ℝ × ℝ → Fin 2 → ℝ × ℝ)

/-- The first vector of the turn. -/
def turnFst (τ : ℝ) (w : ℝ × ℝ) : ℂ :=
  toComplex (F (contract τ w) 0) * Complex.exp (-(τ * Complex.log (toComplex (F (1, 0) 0))))

/-- The second vector of the turn. -/
def turnSnd (τ : ℝ) (w : ℝ × ℝ) : ℂ :=
  (1 - τ : ℝ) * (toComplex (F (contract τ w) 1) *
    Complex.exp (-(τ * Complex.log (toComplex (F (1, 0) 0))))) + τ * (Complex.I * turnFst F τ w)

/-- The fields along the turn. -/
def turnField (τ : ℝ) (w : ℝ × ℝ) : Fin 2 → ℝ × ℝ :=
  ![(-(turnFst F τ w).re, (turnFst F τ w).im), (-(turnSnd F τ w).re, (turnSnd F τ w).im)]

variable {F} (hF : ∀ w, (F w 0).1 * (F w 1).2 - (F w 0).2 * (F w 1).1 < 0)

include hF

/-- The first vector of a basis is nonzero. -/
theorem toComplex_ne_zero (w : ℝ × ℝ) : toComplex (F w 0) ≠ 0 := fun h => by
  have h₀ : -(F w 0).1 = 0 := congrArg Complex.re h
  have h₁ : (F w 0).2 = 0 := congrArg Complex.im h
  have := hF w
  rw [neg_eq_zero.1 h₀, h₁] at this
  simp at this

/-- The bases along the turn are negatively oriented at times in `[0, 1]`. -/
theorem turnField_det {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (w : ℝ × ℝ) :
    (turnField F τ w 0).1 * (turnField F τ w 1).2 -
      (turnField F τ w 0).2 * (turnField F τ w 1).1 < 0 := by
  have hne := toComplex_ne_zero hF (contract τ w)
  have hk : Complex.exp (-(τ * Complex.log (toComplex (F (1, 0) 0)))) ≠ 0 :=
    Complex.exp_ne_zero _
  have hd := hF (contract τ w)
  simp only [turnField, turnSnd, turnFst]
  generalize Complex.exp (-(τ * Complex.log (toComplex (F (1, 0) 0)))) = k at hk ⊢
  generalize F (contract τ w) = f at hne hd ⊢
  have h₁ : 0 < Complex.normSq k := Complex.normSq_pos.2 hk
  have h₂ : 0 < Complex.normSq (toComplex (f 0)) := Complex.normSq_pos.2 hne
  simp [toComplex, Complex.normSq_apply] at h₁ h₂ ⊢
  obtain ⟨h0, h1⟩ := hτ
  rcases h0.eq_or_lt with rfl | hp
  · nlinarith [mul_pos (neg_pos.2 hd) h₁]
  · nlinarith [mul_pos hp (mul_pos h₂ h₁),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 hd).le) h₁.le]

/-- At time `1` it is the standard field. -/
theorem turnField_one (w : ℝ × ℝ) : turnField F 1 w = ![(-1, 0), (0, 1)] := by
  have h : turnFst F 1 w = 1 := by
    have hne := toComplex_ne_zero hF (1, 0)
    simp only [turnFst, contract]
    norm_num
    rw [Complex.exp_neg, Complex.exp_log hne, mul_inv_cancel₀ hne]
  funext i
  fin_cases i <;> simp [turnField, turnSnd, h]

omit hF

variable (F)

/-- At time `0` it is the field. -/
theorem turnField_zero (w : ℝ × ℝ) : turnField F 0 w = F w := by
  funext i
  fin_cases i <;> simp [turnField, turnFst, turnSnd, contract, toComplex]

variable {F}

/-- The turn is continuous in the time and the point, with times projected to `[0, 1]`. -/
theorem continuous_turnField (hc : Continuous F) (j : Fin 2) :
    Continuous fun q : ℝ × ℝ × ℝ => turnField F (Set.projIcc (0 : ℝ) 1 zero_le_one q.1) q.2 j := by
  have hp : Continuous fun q : ℝ × ℝ × ℝ => (Set.projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hf : ∀ i, Continuous fun q : ℝ × ℝ × ℝ =>
      toComplex (F (contract (Set.projIcc (0 : ℝ) 1 zero_le_one q.1) q.2) i) := fun i => by
    have h := (continuous_apply i).comp (hc.comp (by
      simp only [contract]
      fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
        contract (Set.projIcc (0 : ℝ) 1 zero_le_one q.1) q.2))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_fst.comp h).neg.prodMk (continuous_snd.comp h))
  have hk := Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hp).mul
    (continuous_const (y := Complex.log (toComplex (F (1, 0) 0))))).neg
  have h₀ : Continuous fun q : ℝ × ℝ × ℝ =>
      turnFst F (Set.projIcc (0 : ℝ) 1 zero_le_one q.1) q.2 := (hf 0).mul hk
  have h₁ : Continuous fun q : ℝ × ℝ × ℝ =>
      turnSnd F (Set.projIcc (0 : ℝ) 1 zero_le_one q.1) q.2 :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub hp)).mul ((hf 1).mul hk)).add
      ((Complex.continuous_ofReal.comp hp).mul (continuous_const.mul h₀))
  fin_cases j
  · exact (Complex.continuous_re.comp h₀).neg.prodMk (Complex.continuous_im.comp h₀)
  · exact (Complex.continuous_re.comp h₁).neg.prodMk (Complex.continuous_im.comp h₁)

end HigherFusion.FingerTurn

end
