import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Intertwiner
import Canon.Published.CompactQuantumGroup.EndAlgebra

/-!
# The endomorphism algebra of a corepresentation matrix, as a space of intertwiners

The self-intertwiners of a square matrix over a complex algebra form the algebra
`Published.CompactQuantumGroup.endAlgebra`. The library also has them as the case of equal matrices
in the spaces of intertwiners between two matrices, under the name `FreeOrth.endSubalgebra`. Both
are the same subalgebra of the complex matrices.
-/

namespace Published.Links.EndAlgebra

/-- **`FreeOrth.endSubalgebra` agrees with `Published.CompactQuantumGroup.endAlgebra`.** For every
square matrix `v` over a complex algebra they are the same subalgebra of the complex matrices. -/
theorem endSubalgebra_eq {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]
    (v : Matrix ι ι A) : FreeOrth.endSubalgebra v = CompactQuantumGroup.endAlgebra v :=
  Subalgebra.ext fun _ => ⟨fun h _ hg => hg ▸ h.symm, fun h => (h v rfl).symm⟩

end Published.Links.EndAlgebra
