/-
The complex of chains of faces of a family of simplices is an order complex.
-/
import Canon.Other.Proofs.Lemmas.Manifold.FlagTriangulation
import Canon.Published2.OrderComplex

/-!
# Chains of faces

The faces of a finite family of simplices in a space form a partially ordered set.  The proofs
number them and triangulate the union of the simplices by `Canon.flagComplex`, whose simplices are
the chains of numbered faces.  This is `Published2.OrderComplex.orderComplex` of the partially
ordered set of faces.
-/

namespace Published2.Links.OrderComplex

/-- **Chains of faces.**  For every finite family `Φ` of maps of a simplex, a set of numbers is a
simplex of `Canon.flagComplex Φ` exactly when the faces with these numbers form a simplex of the
order complex of the set of all faces. -/
theorem mem_flagComplex_iff {κ ι Y : Type*} [Fintype κ] [Finite ι] (Φ : ι → (κ → ℝ) → Y)
    (s : Finset (Fin (Canon.numFlagFaces Φ))) :
    s ∈ (Canon.flagComplex Φ).faces ↔ s.map (Canon.faceOf Φ).toEmbedding ∈
      (Published2.OrderComplex.orderComplex (Canon.FlagFace Φ)).faces := by
  refine and_congr Finset.map_nonempty.symm ?_
  rw [Finset.coe_map]
  rfl

end Published2.Links.OrderComplex
