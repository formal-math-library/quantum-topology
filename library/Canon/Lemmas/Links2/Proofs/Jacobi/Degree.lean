/-
The degree of Jacobi diagrams of the proofs and of the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces

/-!
# The parts of one degree of the spaces of Jacobi diagrams

The degree of a Jacobi diagram is half the number of its vertices, in the proofs and officially, so
the isomorphism of the spaces of diagrams takes the part `Canon.FiniteType.JacobiModule.degreePart`
of degree `n` onto the official part of degree `n`.

## Main statements

* `Published2.Links.Jacobi.Matching.degree_eq`: the two degrees of a diagram agree.
* `Published2.Links.Jacobi.map_degreePart_tangleSpaceEquiv`: the parts of degree `n` of the spaces
  of the diagrams without closed components on any skeleton with legs of any colours.
-/

open Jacobi Canon.FiniteType

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type} {T : TangleDiagram (X.Component ⊕ C)} {D : JacobiDiagram X C}

/-- A diagram with lists of legs and the same diagram with numbered vertices have one degree. -/
theorem Matching.degree_eq (m : Matching T D) : T.degree = D.degree := by
  rw [TangleDiagram.degree, JacobiDiagram.degree, Fintype.card_congr m.vertex,
    Fintype.card_congr m.leg]
  simp [add_assoc]

/-- **The part of degree `n`.**  The isomorphism of the space of the proofs, of the diagrams without
closed components on a skeleton with coloured legs, with the official space takes the part of degree
`n` onto the official part of degree `n`. -/
theorem map_degreePart_tangleSpaceEquiv (R : Type*) [CommRing R] (X : Skeleton) (C : Type) (n : ℕ) :
    (JacobiModule.degreePart R _ n).map (tangleSpaceEquiv R X C).toLinearMap =
      TangleSpace.degreePart R _ n := by
  rw [JacobiModule.degreePart, TangleSpace.degreePart, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨D, h, rfl, rfl⟩, rfl⟩
    exact ⟨toTangle D h, (matchingToTangle D h).degree_eq,
      tangleSpaceEquiv_mk R (matchingToTangle D h) h⟩
  · rintro ⟨T, rfl, rfl⟩
    obtain ⟨D, ⟨m⟩⟩ := exists_matching T
    exact ⟨_, ⟨D, m.hasNoClosedComponent, m.degree_eq.symm, rfl⟩, tangleSpaceEquiv_mk R m _⟩

end Published2.Links.Jacobi
