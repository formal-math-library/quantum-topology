/-
One-parameter translations of polynomials along nilpotent derivations.
-/
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-!
# Translations along a nilpotent derivation

For a family `w` of polynomials that are constants of the derivation `D` with `D (X v) = w v`,
the translation `X v ↦ X v + s • w v` is the exponential of `s • D`: its derivative in `s` is
the translation of `D`.  So `D` kills what is fixed by all the translations.

## Main definitions

* `GarsideBaxter.MooreTachikawa.shiftFamily w`: the translations, as polynomials in `s`.

## Main results

* `GarsideBaxter.MooreTachikawa.mkDerivation_eq_zero_of_shift_eq`: fixed polynomials are
  constants of the derivation.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.MooreTachikawa

variable {σ : Type*} (w : σ → MvPolynomial σ ℂ)

/-- The translations `X v ↦ X v + s • w v`, as polynomials in the parameter `s`. -/
def shiftFamily : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) :=
  aeval fun v ↦ Polynomial.C (X v) + Polynomial.C (w v) * Polynomial.X

/-- The translation by the parameter `s`. -/
def shift (s : ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun v ↦ X v + C s * w v

/-- The family at a parameter is the translation. -/
theorem eval_shiftFamily (s : ℂ) (f : MvPolynomial σ ℂ) :
    (shiftFamily w f).eval (C s) = shift w s f := by
  have h : ((Polynomial.aeval (C s : MvPolynomial σ ℂ)).restrictScalars ℂ).comp (shiftFamily w) =
      shift w s := MvPolynomial.algHom_ext fun v ↦ by simp [shiftFamily, shift]; ring
  rw [← h]
  simp

/-- The family has constant term the identity. -/
theorem coeff_zero_shiftFamily (f : MvPolynomial σ ℂ) : (shiftFamily w f).coeff 0 = f := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← map_zero C, eval_shiftFamily]
  simp [shift, aeval_X_left_apply]

variable {w} (hw : ∀ v, shiftFamily w (w v) = Polynomial.C (w v))
include hw

/-- The derivative of the translations is the translation of the derivation. -/
theorem derivative_shiftFamily (f : MvPolynomial σ ℂ) :
    Polynomial.derivative (shiftFamily w f) = shiftFamily w (mkDerivation ℂ w f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, map_zero,
      Polynomial.algebraMap_apply, Polynomial.derivative_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f v hf =>
    rw [map_mul, Polynomial.derivative_mul, hf, Derivation.leibniz, mkDerivation_X, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hw v]
    simp [shiftFamily]
    ring

/-- **What all translations fix, the derivation kills.** -/
theorem mkDerivation_eq_zero_of_shift_eq {f : MvPolynomial σ ℂ} (hf : ∀ s, shift w s f = f) :
    mkDerivation ℂ w f = 0 := by
  have h : shiftFamily w f = Polynomial.C f :=
    Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (C_injective σ ℂ)).mono (Set.range_subset_iff.2 fun s ↦ by
        rw [Set.mem_ofPred_eq, eval_shiftFamily, hf, Polynomial.eval_C]))
  have h2 := derivative_shiftFamily hw f
  rw [h, Polynomial.derivative_C] at h2
  simpa [coeff_zero_shiftFamily] using (congrArg (Polynomial.coeff · 0) h2).symm

end GarsideBaxter.MooreTachikawa
