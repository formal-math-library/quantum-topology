import Canon.Hopf.Integral
import Canon.Other.Proofs.HopfAlgebra.Involutory

/-!
# Involutory Hopf algebras

A proof of the library says that a Hopf algebra is involutory by a class, the official notion by a
property.
-/

namespace Published3.Links

/-- **Involutory Hopf algebras.** The class and the official property say the same. -/
theorem isInvolutoryHopf_iff (k A : Type*) [CommSemiring k] [Semiring A] [HopfAlgebra k A] :
    Canon.IsInvolutoryHopf k A ↔ Hopf.IsInvolutory k A :=
  ⟨fun h => h.antipode_antipode, fun h => ⟨h⟩⟩

end Published3.Links
