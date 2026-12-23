import Canon.Other.Proofs.Algebra.IndecomposableModule
import Canon.RepresentationTheory.FiniteDimensional.Indecomposable

/-!
# Indecomposable modules

The indecomposable modules of the proofs are the official ones.
-/

namespace Published3.Links

/-- **Indecomposable modules.** A module is indecomposable in the sense of the proofs exactly when
it is indecomposable in the official sense. -/
theorem isIndecomposableModule_iff (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Canon.IsIndecomposableModule R M ↔ Module.IsIndecomposable R M :=
  Iff.rfl

end Published3.Links
