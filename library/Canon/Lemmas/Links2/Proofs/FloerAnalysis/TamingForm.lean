import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Forms
import Canon.Published2.LinearSymplectic

/-!
# Taming forms of a complex vector space

The proofs on orientations of moduli spaces use skew forms `β` on `ℂ^d` for which the complex
structure `i` is compatible, and further complex structures `A` tamed by them.

## Main results

* `Published2.Links.TamingForm.isTamingForm_iff`: the taming forms are the linear symplectic forms
  with which multiplication by `i` is compatible.
* `Published2.Links.TamingForm.isTamedBy_iff`: a structure is tamed by a taming form exactly when it
  is tamed by this linear symplectic form.
* `Published2.Links.TamingForm.symmetricForm_eq`: the symmetric form is the bilinear form associated
  with the form and multiplication by `i`.
-/

open FloerAnalysis.Orientation Published2.LinearSymplectic

namespace Published2.Links.TamingForm

variable {d : ℕ} {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The taming forms are the linear symplectic forms on `ℂ^d` with which multiplication by `i` is
compatible. -/
theorem isTamingForm_iff : IsTamingForm β ↔
    IsCompatible β.toBilinForm (FloerAnalysis.Scaling.mulI (Fin d → ℂ)).toLinearMap := by
  refine ⟨fun h => ⟨⟨fun v => self_eq_neg.1 (h.skew v v), ⟨fun v hv => ?_, fun v hv => ?_⟩,
    fun v => ?_, h.pos⟩, h.map_smul_I⟩, fun h =>
      ⟨fun v w => neg_eq_iff_eq_neg.1 (h.isAlt.neg_eq v w), h.map_map, h.pos⟩⟩
  · by_contra h0
    exact (h.pos v h0).ne' (hv _)
  · by_contra h0
    exact (h.pos v h0).ne' ((h.skew _ _).trans (neg_eq_zero.2 (hv _)))
  · exact (smul_smul Complex.I Complex.I v).trans (by rw [Complex.I_mul_I, neg_one_smul])

/-- A complex structure is tamed by `β` in the sense of the proofs exactly when `β` is a taming form
and, as a linear symplectic form, tames the complex structure. -/
theorem isTamedBy_iff : IsTamedBy β A ↔ IsTamingForm β ∧ IsTamed β.toBilinForm A.toLinearMap :=
  ⟨fun h => ⟨h.form, (isTamingForm_iff.1 h.form).isAlt, (isTamingForm_iff.1 h.form).nondegenerate,
    fun v => DFunLike.congr_fun h.sq v, h.pos⟩,
    fun h => ⟨h.1, ContinuousLinearMap.ext h.2.apply_apply, h.2.pos⟩⟩

/-- The symmetric form of `β` is the bilinear form associated with `β` and multiplication by `i`. -/
theorem symmetricForm_eq : (symmetricForm β).toBilinForm =
    associatedForm β.toBilinForm (FloerAnalysis.Scaling.mulI (Fin d → ℂ)).toLinearMap :=
  rfl

end Published2.Links.TamingForm
