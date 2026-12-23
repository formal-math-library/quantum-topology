import Canon.Lemmas.ChordDiagram.ConnectedSumGroupLike

/-!
# The coproduct of chord diagrams as a map of algebras

The official coproduct `ChordDiagram.comul R k` is a linear map for every number `k` of circles. On
one circle the proofs about series of chord diagrams use it as a map of algebras,
`ChordDiagram.Space.Completed.comulHom`.
-/

open scoped TensorProduct

namespace Published3.Links

open ChordDiagram

/-- **The coproduct on one circle.** The linear map beneath the map of algebras `comulHom` is the
official coproduct of the space of chord diagrams on one circle. -/
theorem toLinearMap_comulHom (R : Type*) [CommRing R] :
    (Space.Completed.comulHom (R := R)).toLinearMap = comul R 1 :=
  rfl

/-- A map of algebras is `comulHom` exactly when it takes the values of the official coproduct. -/
theorem eq_comulHom_iff {R : Type*} [CommRing R] (f : Space R 1 →ₐ[R] Space R 1 ⊗[R] Space R 1) :
    f = Space.Completed.comulHom ↔ ∀ x, f x = comul R 1 x :=
  ⟨fun h _ => h ▸ rfl, fun h => AlgHom.ext h⟩

end Published3.Links
