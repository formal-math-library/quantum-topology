/-
The cotrace of a Hopf algebra, in the proofs and officially.
-/
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.Links2.Kuperberg.Cotrace

/-!
# The cotrace of a Hopf algebra

The proofs use the characteristic properties of a cotrace in place of the cotrace itself: it is a
two-sided integral, convolution products of linear forms can be exchanged at it, and the antipode
fixes it.  In an involutory Hopf algebra of dimension not zero in the field these properties
determine the official cotrace up to a factor.

## Main result

* `Published2.Links.Kuperberg.isCotrace_iff`: the elements with the properties of a cotrace.
-/

namespace Published2.Links.Kuperberg

/-- **Cotraces agree**: in an involutory Hopf algebra of dimension not zero in the field, the
elements with the properties of a cotrace are the multiples of the official cotrace. -/
theorem isCotrace_iff {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) (C : H) :
    HandleCalculus.IsCotrace k C ↔ ∃ c : k, C = c • Published2.Kuperberg.cotrace k H := by
  rw [Published2.Kuperberg.exists_eq_smul_cotrace_iff hS hd]
  exact ⟨fun h => ⟨h.left, h.right, h.comm, h.antipode_eq⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

end Published2.Links.Kuperberg
