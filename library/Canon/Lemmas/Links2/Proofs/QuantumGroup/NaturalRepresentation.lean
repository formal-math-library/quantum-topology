/-
The natural representation of quantum `sl₂` of the proofs and the official standard representation.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SlTwoPresentation

/-!
# The natural representation of quantum `sl₂` and the standard representation

The natural representation of the proofs, of the quantum group of the root lattice of type `A₁` on
two-by-two matrices over `ℚ(q)`, is the official standard representation of `U_q(sl₂)` at the
indeterminate `q`, under the isomorphism of the two presentations of that quantum group.

## Main statements

* `Published2.Links.QuantumSlTwo.naturalRepresentation_rootLatticeEquiv`: the two representations
  agree on every element.
-/

noncomputable section

open QuantumGroup (Uqsl2 UqAt)

namespace Published2.Links.QuantumSlTwo

/-- The indeterminate of `ℚ(q)` is not its own inverse. -/
theorem qVar_ne_inv : (Canon.qVar : RatFunc ℚ) ≠ ((Canon.qVar⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  simpa using sub_ne_zero.1 (Canon.qVar_sub_inv_ne_zero one_ne_zero)

/-- The natural representation of the proofs is the official standard representation at the
indeterminate `q` of `ℚ(q)`: on every element of quantum `sl₂`, the matrix given by the first is
that of the endomorphism given by the second. -/
theorem naturalRepresentation_rootLatticeEquiv (x : Uqsl2 Canon.qVar) :
    Canon.naturalRepresentation (rootLatticeEquiv qVar_ne_inv x) =
      LinearMap.toMatrix' (QuantumGroup.Uqsl2.standardRep Canon.qVar x) := by
  have h : Canon.naturalRepresentation.comp (rootLatticeEquiv qVar_ne_inv).toAlgHom =
      QuantumGroup.Uqsl2.standardMatrixHom Canon.qVar :=
    RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun g => by
      change Canon.naturalRepresentation (rootLatticeEquiv qVar_ne_inv (UqAt.gen _ 1 _ g)) =
        QuantumGroup.Uqsl2.standardMatrixHom Canon.qVar (UqAt.gen _ 1 _ g)
      rw [rootLatticeEquiv_gen, QuantumGroup.Uqsl2.standardMatrixHom_gen]
      cases g with
      | E i => exact Canon.naturalRepresentation_E 0
      | F i => exact Canon.naturalRepresentation_F 0
      | K i =>
        refine (Canon.naturalRepresentation_K _).trans ?_
        simp [QuantumGroup.Uqsl2.standardMatrix, Canon.naturalK, Canon.CartanDatum.rootLattice]
      | Kinv i =>
        refine (Canon.naturalRepresentation_K _).trans ?_
        simp [QuantumGroup.Uqsl2.standardMatrix, Canon.naturalK, Canon.CartanDatum.rootLattice]
  exact DFunLike.congr_fun h x

end Published2.Links.QuantumSlTwo
