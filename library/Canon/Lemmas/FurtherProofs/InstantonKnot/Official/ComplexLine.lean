/-
Complex lines in the complex plane squared: products and rates of turning.
-/
import Canon.Lemmas.GaugeAnalysis.SphereMarking.Spinors
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Complex lines in `ℂ × ℂ`

A non-zero vector of `ℂ × ℂ` spans a complex line.  Two vectors of one line differ by a complex
number; if they move, their Hermitian product turns at the difference of the rates at which they
turn.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.lengthSq`: the square of the length.

## Main results

* `FurtherProofs.InstantonKnot.Official.im_conj_mul_spinorInner`: the rates of turning.
-/

open scoped ComplexConjugate
open GaugeAnalysis.SphereMarking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- The square of the length of a vector. -/
def lengthSq (u : ℂ × ℂ) : ℝ := Complex.normSq u.1 + Complex.normSq u.2

theorem lengthSq_pos {u : ℂ × ℂ} (hu : u ≠ 0) : 0 < lengthSq u := by
  by_contra h
  have h1 := Complex.normSq_nonneg u.1
  have h2 := Complex.normSq_nonneg u.2
  rw [lengthSq] at h
  exact hu (Prod.ext (Complex.normSq_eq_zero.1 (by linarith))
    (Complex.normSq_eq_zero.1 (by linarith)))

theorem coe_lengthSq_ne_zero {u : ℂ × ℂ} (hu : u ≠ 0) : (lengthSq u : ℂ) ≠ 0 := by
  exact_mod_cast (lengthSq_pos hu).ne'

theorem coe_lengthSq (u : ℂ × ℂ) : (lengthSq u : ℂ) = conj u.1 * u.1 + conj u.2 * u.2 := by
  rw [lengthSq, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self]

theorem spinorInner_self (u : ℂ × ℂ) : spinorInner u u = (lengthSq u : ℂ) := (coe_lengthSq u).symm

/-! ### Rates of turning -/

/-- The size of the product of two vectors of one line. -/
theorem normSq_spinorInner {a b : ℂ × ℂ} (h : a.1 * b.2 = b.1 * a.2) :
    Complex.normSq (spinorInner b a) = lengthSq a * lengthSq b := by
  rw [← Complex.ofReal_inj, Complex.ofReal_mul, coe_lengthSq, coe_lengthSq,
    Complex.normSq_eq_conj_mul_self]
  simp only [spinorInner, map_add, map_mul, Complex.conj_conj]
  linear_combination (conj a.2 * conj b.1 - conj a.1 * conj b.2) * h

/-- The product of two moving vectors of one line turns at the difference of their rates. -/
theorem im_conj_mul_spinorInner {a b : ℂ × ℂ} (a' b' : ℂ × ℂ) (h : a.1 * b.2 = b.1 * a.2)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (conj (spinorInner b a) * (spinorInner b' a + spinorInner b a')).im /
        Complex.normSq (spinorInner b a) =
      (spinorInner a a').im / lengthSq a - (spinorInner b b').im / lengthSq b := by
  have h' := congrArg conj h
  simp only [map_mul] at h'
  have e : conj (spinorInner b a) * (spinorInner b' a + spinorInner b a') =
      (lengthSq a : ℂ) * spinorInner b' b + (lengthSq b : ℂ) * spinorInner a a' := by
    rw [coe_lengthSq, coe_lengthSq]
    simp only [spinorInner, map_add, map_mul, Complex.conj_conj]
    linear_combination (b.1 * a'.2 - b.2 * a'.1) * h' +
      (conj a.2 * conj b'.1 - conj a.1 * conj b'.2) * h
  have e' : (spinorInner b' b).im = -(spinorInner b b').im := by
    rw [← Complex.conj_im]
    simp [spinorInner]
    ring
  have ha' := lengthSq_pos ha
  have hb' := lengthSq_pos hb
  rw [normSq_spinorInner h, e, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, e']
  field_simp
  ring

/-- The derivative of a Hermitian product. -/
theorem hasDerivAt_spinorInner {a b : ℝ → ℂ × ℂ} {a' b' : ℂ × ℂ} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun t => spinorInner (b t) (a t))
      (spinorInner b' (a t) + spinorInner (b t) a') t := by
  have hc : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' t →
      HasDerivAt (fun t => conj (f t)) (conj f') t := fun hf =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hf
  refine (((hc hb.fst).mul ha.fst).add ((hc hb.snd).mul ha.snd)).congr_deriv ?_
  simp only [spinorInner]
  ring

end FurtherProofs.InstantonKnot.Official

end
