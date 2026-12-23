import Canon.Bridge.Proofs.HigherCat.SegalSpace

/-!
# Segal spaces and complete Segal spaces: the proofs' version and the official one

Both versions take a simplicial object in simplicial sets. They use different models of the
homotopy fibre product, and they say differently that an edge is invertible: the proofs ask for two
triangles with the edge as a side and, up to paths, a degenerate edge as the long side, the official
version for a left and a right inverse in the homotopy category.

## Main results

* `isHomotopyPullback_iff`: the homotopy pullback squares of Kan complexes are the same.
* `isSegalSpace_iff`, `isCompleteSegalSpace_iff`: the Segal spaces and the complete Segal spaces are
  the same.
* `isInvertibleEdge_iff`, `invertibleEdges_eq`: when all levels are Kan complexes, as in a Segal
  space, the invertible edges are the same, and so are the spaces that they form.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.SegalSpace

/-- A commutative square of Kan complexes is a homotopy pullback square in the sense of the proofs
exactly if it is one in the official sense. -/
theorem isHomotopyPullback_iff {W X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) :
    Canon.IsHomotopyPullback a b w ↔ HigherCat.IsHomotopyPullback a b f g := by
  refine ⟨HigherCat.Bridge.isHomotopyPullback_of_canon, fun h => ?_⟩
  have := HigherCat.Bridge.isIso_fibreProductComparison f g
  have h' := (HigherCat.isHomotopyPullback_iff w).1 h
  rw [← HigherCat.Bridge.lift_fibreProductComparison a b w] at h'
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso _) h')

variable (X : SimplicialObject SSet.{u})

/-- A simplicial space is a Segal space in the sense of the proofs exactly if it is one in the
official sense. -/
theorem isSegalSpace_iff : Canon.SimplicialSpace.IsSegalSpace X ↔ HigherCat.IsSegalSpace X := by
  refine ⟨HigherCat.Bridge.isSegalSpace_of_canon, fun h => ⟨fun a => h.1 a.unop.len, fun m l => ?_⟩⟩
  have := h.1 0
  have := h.1 m
  have := h.1 l
  refine (isHomotopyPullback_iff _).2 ?_
  rw [HigherCat.Bridge.frontIncl_eq, HigherCat.Bridge.backIncl_eq]
  exact h.2 m l

variable {X}

/-- When all levels of a simplicial space are Kan complexes, as in a Segal space, an edge is
invertible in the sense of the proofs exactly if it is invertible in the official sense. -/
theorem isInvertibleEdge_iff (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (f : (X _⦋1⦌) _⦋0⦌) :
    Canon.SimplicialSpace.IsInvertibleEdge X f ↔ HigherCat.IsInvertible X f :=
  HigherCat.Bridge.isInvertibleEdge_iff hX f

/-- When all levels of a simplicial space are Kan complexes, as in a Segal space, the proofs' space
of invertible edges is the official one. -/
theorem invertibleEdges_eq (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) :
    Canon.SimplicialSpace.invertibleEdges X = HigherCat.invSpace X :=
  HigherCat.Bridge.invertibleEdges_eq hX

variable (X)

/-- A simplicial space is a complete Segal space in the sense of the proofs exactly if it is one in
the official sense. -/
theorem isCompleteSegalSpace_iff :
    Canon.SimplicialSpace.IsCompleteSegalSpace X ↔ HigherCat.IsCompleteSegalSpace X := by
  refine ⟨HigherCat.Bridge.isCompleteSegalSpace_of_canon, fun h => ?_⟩
  have key : ∀ (A B : (X _⦋1⦌).Subcomplex) (hA : SSet.Subcomplex.range (X.σ 0) ≤ A)
      (hB : SSet.Subcomplex.range (X.σ 0) ≤ B), A = B →
      HigherCat.IsWeakEquivalence (SSet.Subcomplex.lift (X.σ 0) hB) →
      HigherCat.IsWeakEquivalence (SSet.Subcomplex.lift (X.σ 0) hA) := by
    rintro A _ hA hB rfl hw
    exact hw
  exact ⟨(isSegalSpace_iff X).2 h.1, (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (key _ _ _ _ (invertibleEdges_eq h.1.1) h.2)⟩

end Published2.Links.SegalSpace
