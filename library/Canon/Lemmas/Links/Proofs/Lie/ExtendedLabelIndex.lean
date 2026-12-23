import Canon.Lemmas.Lie.TrigonometricRMatrix.ExtendedLabels

/-!
# The roots at the nodes of the extended Dynkin diagram

The nodes of the extended diagram of a simple Lie algebra are the simple roots and one more node,
whose root is minus the highest root. `LieAlgebra.BelavinDrinfeld.labelIndex` gives the root of a
node as an element of the finite set of roots, and `LieAlgebra.BelavinDrinfeld.extendedSimpleRoot`
gives it as a linear form on the Cartan subalgebra.

## Main results

* `Published.Links.ExtendedLabelIndex.eq_labelIndex_iff`: the two are the same root.
-/

noncomputable section

open LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling Module LieModule

namespace Published.Links.ExtendedLabelIndex

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}

/-- **The roots of the extended diagram.** For each node `o` of the extended diagram,
`LieAlgebra.BelavinDrinfeld.labelIndex` is the one root `β` that is, as a linear form on the Cartan
subalgebra, `LieAlgebra.BelavinDrinfeld.extendedSimpleRoot` at `o`. -/
theorem eq_labelIndex_iff (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (o : Option b.support)
    (β : H.root) :
    β = labelIndex b θ o ↔ (rootSystem H).root β = extendedSimpleRoot b θ hθ o := by
  rw [← root_labelIndex, EmbeddingLike.apply_eq_iff_eq]

end Published.Links.ExtendedLabelIndex
