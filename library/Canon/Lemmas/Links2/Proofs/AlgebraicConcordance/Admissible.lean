import Canon.Lemmas.AlgebraicConcordance.Forms
import Canon.Lemmas.Links2.AlgebraicConcordance.Admissible

/-!
# Admissible forms over a field

## Main results

* `Published2.Links.AlgebraicConcordance.isAdmissible_iff`: in finite dimension the admissible forms
  of the proofs are the official ones.
-/

namespace Published2.Links.AlgebraicConcordance

/-- **The admissible forms are the forms of finite dimension that are admissible in the sense of the
proofs.**  On a space of infinite dimension no form is nonsingular, while `AlgConc.IsAdmissible`
asks only that no vector is orthogonal to all others. -/
theorem isAdmissible_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (B : LinearMap.BilinForm k V) : Published2.AlgebraicConcordance.IsAdmissible B ↔
      FiniteDimensional k V ∧ AlgConc.IsAdmissible B := by
  constructor
  · intro h
    have := h.finiteDimensional
    obtain ⟨h1, h2⟩ := Published2.AlgebraicConcordance.isAdmissible_iff_forall.1 h
    exact ⟨this, h1, fun x hx => h2 x fun y => eq_neg_of_add_eq_zero_left (hx y)⟩
  · rintro ⟨_, h1, h2⟩
    exact Published2.AlgebraicConcordance.isAdmissible_iff_forall.2
      ⟨h1, fun x hx => h2 x fun y => add_eq_zero_iff_eq_neg.2 (hx y)⟩

end Published2.Links.AlgebraicConcordance
