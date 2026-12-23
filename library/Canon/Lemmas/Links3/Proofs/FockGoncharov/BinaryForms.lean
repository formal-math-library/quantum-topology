/-
The action of complex matrices on binary forms and the principal homomorphism.
-/
import Canon.FockGoncharov.HigherTeichmuller.PrincipalHom
import Canon.Lemmas.Ptolemy.SymPowerDerivative

/-!
# The action on binary forms

The multiplicative map of complex `2 × 2` matrices that extends the irreducible representations of
`SL(2, ℂ)` is the action on binary forms behind the principal homomorphism.

* `Published3.Links.BinaryForms.symPowerExtension_eq`: the two maps of all matrices agree.
* `Published3.Links.BinaryForms.map_symPowerExtension`: on invertible matrices the map is the
  principal homomorphism.
-/

namespace Published3.Links.BinaryForms

/-- The extension of the representation on binary forms to all matrices is the matrix of the
linear substitution on the forms. -/
theorem symPowerExtension_eq (n : ℕ) :
    Ptolemy.symPowerExtension n = FockGoncharov.formMatrix n := by
  rfl

/-- **The principal homomorphism.**  On invertible complex matrices the extension of the
representation on binary forms is the principal homomorphism. -/
theorem map_symPowerExtension (n : ℕ) :
    Units.map (Ptolemy.symPowerExtension n) = FockGoncharov.principalHom n :=
  congrArg Units.map (symPowerExtension_eq n)

end Published3.Links.BinaryForms
