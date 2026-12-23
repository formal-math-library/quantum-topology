/-
The group in which a braiding pair represents the braid group is the group of strands.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Conjugate
import Canon.Published3.ChordDiagram.StrandGroup

/-!
# The target of the braid group representation of an associator

The group `StrandChord.BraidRep.Semi R n`, in which the values of the letters of a braid word on
`n` strands are multiplied, is the group `Published3.StrandGroup R (Fin n)`.
-/

namespace Published3.Links

/-- **The group of strands.**  The semidirect product `StrandChord.BraidRep.Semi R n` is isomorphic
to the group `Published3.StrandGroup R (Fin n)`, by an isomorphism that keeps the series of chord
diagrams and the permutation of every element. -/
theorem exists_mulEquiv_semi_strandGroup (R : Type*) [CommRing R] (n : ℕ) :
    ∃ e : StrandChord.BraidRep.Semi R n ≃* StrandGroup R (Fin n),
      ∀ x, (e x).left = x.left ∧ (e x).right = x.right :=
  ⟨MulEquiv.refl _, fun _ => ⟨rfl, rfl⟩⟩

end Published3.Links
