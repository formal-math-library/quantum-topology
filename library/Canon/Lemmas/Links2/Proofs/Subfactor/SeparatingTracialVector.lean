import Canon.Lemmas.Links2.Proofs.Subfactor.FiniteVonNeumann
import Canon.Lemmas.Links2.VonNeumann.FiniteOfTrace
import Canon.Lemmas.Links2.VonNeumann.SeparatingVector
import Canon.Lemmas.Links2.VonNeumann.TracialVectorTrace
import Canon.Other.Proofs.Subfactor.TracialVector

/-!
# Separating tracial vectors

The proofs ask of a separating tracial vector of a von Neumann algebra that it is cyclic for the
commutant, the official version that no operator of the algebra but zero kills it. Both are the same
condition, and both make the algebra the same finite von Neumann algebra.

## Main results

* `Published2.Links.Subfactor.isSeparatingTracialVector_iff`: the two notions agree.
* `Published2.Links.Subfactor.finiteEquiv_ofIsTrace`: so do the finite von Neumann algebras.
-/

namespace Published2.Links.Subfactor

attribute [local instance] VonNeumann.cstarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : VonNeumannAlgebra H} {ξ : H}

/-- **The separating tracial vectors of the proofs are the official ones**, for every von Neumann
algebra on a Hilbert space and every vector of this space. -/
theorem isSeparatingTracialVector_iff :
    Canon.IsSeparatingTracialVector S ξ ↔ IsSeparatingTracialVector S ξ := by
  have h : Submodule.span ℂ ((fun y : H →L[ℂ] H => y ξ) '' (S.commutant : Set (H →L[ℂ] H))) =
      SeparatingVector.orbit S ξ :=
    Submodule.span_eq (SeparatingVector.orbit S ξ)
  have h' := (SeparatingVector.eq_zero_iff_dense S ξ).trans
    (Submodule.dense_iff_topologicalClosure_eq_top (s := SeparatingVector.orbit S ξ))
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h'.2 (h ▸ h3)⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h ▸ h'.1 h3⟩⟩

/-- **The finite von Neumann algebra of a separating tracial vector** in the proofs is the official
one of its vector functional, which is a trace. -/
theorem finiteEquiv_ofIsTrace (hξ : Canon.IsSeparatingTracialVector S ξ) :
    finiteEquiv S.toStarSubalgebra hξ.finiteVonNeumannAlgebra =
      FiniteVonNeumannAlgebra.ofIsTrace
        ((isSeparatingTracialVector_iff_isTrace S ξ).1 (isSeparatingTracialVector_iff.1 hξ)) :=
  rfl

end Published2.Links.Subfactor
