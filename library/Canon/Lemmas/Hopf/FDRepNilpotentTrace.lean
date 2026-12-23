/-
The quantum trace of a nilpotent endomorphism of a representation.
-/
import Canon.Lemmas.Hopf.FDRepPivotal
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The quantum trace of a nilpotent endomorphism

An endomorphism of a finite-dimensional representation commutes with the action of every
element of the algebra.  If it is nilpotent, so is its composite with the action of any
element, and the trace of the composite is zero: every quantum trace vanishes on the nilpotent
endomorphisms.  For the pivotal structure that a pivotal element of a Hopf algebra gives on its
finite-dimensional representations, the left trace of a nilpotent endomorphism is therefore
zero.

## Main results

* `Hopf.FDRep.quantumTraceB_eq_zero_of_isNilpotent`: the quantum trace at any element of the
  algebra vanishes on nilpotent endomorphisms.
* `Hopf.FDRep.leftTrace_eq_zero_of_isNilpotent`: the left trace of the pivotal structure of a
  pivotal element vanishes on nilpotent endomorphisms.
-/

universe u v

namespace Hopf

namespace FDRep

open CategoryTheory MonoidalCategory HopfAlgebra

section Algebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- The quantum trace at any element `a` of the algebra vanishes on the nilpotent endomorphisms
of a representation: the action of `a` commutes with the endomorphism, so their composite is
nilpotent. -/
theorem quantumTraceB_eq_zero_of_isNilpotent {M : FDRep k A} (a : A) {f : M ⟶ M}
    (hf : IsNilpotent f.1) : Hopf.quantumTraceB M.ρ a f.1 = 0 := by
  have hc : Commute (M.ρ a) f.1 := (f.2 a).symm
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_left hf)).eq_zero

end Algebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- The left trace of a nilpotent endomorphism of a finite-dimensional representation, for the
pivotal structure of a pivotal element, is zero. -/
theorem leftTrace_eq_zero_of_isNilpotent (hg : IsPivotalElem k g) {M : FDRep k A} {f : M ⟶ M}
    (hf : IsNilpotent f.1) :
    @PivotalCategoryB.leftTrace _ _ _ _ (pivotalCategory hg) M f = 0 := by
  rw [leftTrace_eq, quantumTraceB_eq_zero_of_isNilpotent _ hf, zero_smul]

end FDRep

end Hopf
