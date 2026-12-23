/-
The diagonal of a simplicial diagram of simplicial sets: the two forms agree.
-/
import Canon.Published2.DiagramDiagonal
import Canon.TangleGeneral.Local.Proofs.Diagonal

/-!
# The diagonal of a simplicial diagram

The diagonal `TangleGeneral.Local.diagonal` of a simplicial object in `N`-uple simplicial spaces is
the official diagonal `Published2.DiagramDiagonal.diagonal` of a simplicial object in diagrams of
simplicial sets, for diagrams indexed by the `N`-tuples of simplices (`diagonal_eq`).
-/

open CategoryTheory

namespace Published2.Links.DiagramDiagonal

/-- **The two diagonals of a simplicial object in `N`-uple simplicial spaces are the same.** -/
theorem diagonal_eq (N : ℕ) : TangleGeneral.Local.diagonal (N := N) =
    Published2.DiagramDiagonal.diagonal.{0} (Fin N → SimplexCategory)ᵒᵖ :=
  rfl

end Published2.Links.DiagramDiagonal
