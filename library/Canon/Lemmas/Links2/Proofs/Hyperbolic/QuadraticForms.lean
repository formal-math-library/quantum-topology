/-
The representation of the group of a hyperbolic manifold on binary quadratic forms.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.TupleValue

/-!
# The group of a hyperbolic manifold on quadratic forms

A matrix of `SL(2, ℂ)` and its negative act in the same way on binary quadratic forms. So the
irreducible representation `Ptolemy.symPowerRep 3` of `SL(2, ℂ)` gives a representation in
`SL(3, ℂ)` of each group of orientation-preserving isometries of hyperbolic space. The proofs on the
complex volume call it `Hyperbolic.CompleteStructure.symHom`.

## Main results

* `Published2.Links.QuadraticForms.symHom_eq`: the two representations agree.
-/

open Hyperbolic
open scoped MatrixGroups

namespace Published2.Links.QuadraticForms

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **The representation on quadratic forms.** The representation `symHom` of the proofs agrees with
the official `Ptolemy.symPowerRep` in dimension three, for every oriented complete structure: its
value at an element `γ` of the group is the official one at each matrix `A` whose isometry is
`γ`. -/
theorem symHom_eq (hΓ : S.IsOriented) (γ : S.Γ) {A : SL(2, ℂ)} (hA : moebius A = γ) :
    CompleteStructure.symHom hΓ γ = Ptolemy.symPowerRep 3 A := by
  have h := (CompleteStructure.moebius_lift hΓ γ).trans hA.symm
  rcases eq_or_eq_neg_of_forall_smul_eq _ _ fun q => DFunLike.congr_fun h q with e | e
  · exact congrArg (Ptolemy.symPowerRep 3) (Subtype.ext e)
  · exact (congrArg (Ptolemy.symPowerRep 3) (Subtype.ext e : _ = -A)).trans
      (FiniteTypeFoundations.symPowerRep_three_neg A)

end Published2.Links.QuadraticForms
