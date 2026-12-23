import Canon.Lemmas.QuasiHopf.Monoidal
import Canon.RingTheory.HopfAlgebra.RepresentationTensor
import Canon.RingTheory.HopfAlgebra.TrivialRep

/-!
# The trivial representation of a bialgebra

The trivial representation of a quasi-bialgebra is its counit, acting on the ground ring.  When the
counit is that of a bialgebra, this is the trivial representation of the bialgebra.

## Main results

* `Published3.Links.trivialRep_eq_lmul_comp`: the action through `Bialgebra.trivialRep`.
* `Published3.Links.repTrivial_eq`: the unit object is the ground field with the action
  `Bialgebra.unitRep`.
-/

universe u v

namespace Published3.Links

/-- The trivial representation of a quasi-bialgebra with the counit of a bialgebra lets an element
act as multiplication by its value in the trivial representation of the bialgebra. -/
theorem trivialRep_eq_lmul_comp {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]
    (Q : Hopf.QuasiBialgebra k H) (hQ : Q.counit = Bialgebra.counitAlgHom k H) :
    Q.trivialRep = (Algebra.lmul k k).comp (Bialgebra.trivialRep k H) :=
  congrArg (Algebra.lmul k k).comp hQ

/-- The trivial object of the representations of a quasi-bialgebra with the counit of a bialgebra is
the ground field with the action of the unit object of the representations of the bialgebra. -/
theorem repTrivial_eq {k : Type u} {H : Type v} [Field k] [Ring H] [Bialgebra k H]
    (Q : Hopf.QuasiBialgebra k H) (hQ : Q.counit = Bialgebra.counitAlgHom k H) :
    Hopf.QuasiBialgebra.Rep.trivial Q =
      ({ V := k, ρ := Bialgebra.unitRep k H } : Hopf.FDRep k H) := by
  have h : Q.trivialRep = Bialgebra.unitRep k H := by
    rw [trivialRep_eq_lmul_comp Q hQ]
    rfl
  exact congrArg (fun ρ => ({ V := k, ρ := ρ } : Hopf.FDRep k H)) h

end Published3.Links
