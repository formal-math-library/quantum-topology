/-
1-morphisms with both adjoints, up to paths and up to invertible 2-morphisms.
-/
import Canon.CobordismLurie.AdjointCells
import Canon.Lemmas.Links2.Proofs.HigherCat.DualCells

/-!
# 1-morphisms with adjoints up to paths

In the proofs a 1-morphism of a bisimplicial space has adjoint cells when it is, up to a path, a
left adjoint and a right adjoint.  The official adjoints `CobordismLurie.HasLeftAdjointCell` and
`CobordismLurie.HasRightAdjointCell` are meant up to invertible 2-morphisms.  In a complete space
these are paths, and there the two notions agree.

## Main results

* `Published2.Links.HigherCat.hasAdjointCells_iff`: the 1-morphisms with adjoint cells are those
  with both official adjoints.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open CobordismLow.DimensionTwo.DualPart (π₀_eq_of_isIso_arrow)

namespace Published2.Links.HigherCat

/-- **A 1-morphism of a complete n-fold Segal space has adjoint cells in the sense of the proofs
exactly when it has an official left adjoint and an official right adjoint.** -/
theorem hasAdjointCells_iff {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (f : OneMorphism X) :
    HasAdjointCells (X.cells 1) f ↔ HasLeftAdjointCell X f ∧ HasRightAdjointCell X f := by
  have hc : IsCompleteSegalSpace ((X.cells 1) _⦋1⦌) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact isCompleteSegalSpace_cells_top X (fun k => hX.2.1 k.unop) _
    · exact CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (j := 1) (by omega)
        (hX.2.2 _) _
  have : SSet.KanComplex (((X.cells 1) _⦋1⦌) _⦋0⦌) := hc.1.kanComplex_obj (op ⦋0⦌)
  refine ⟨fun h => h.exists_isAdjointPair, ?_⟩
  rintro ⟨⟨l, ω, hω, -, e, he, h₁, h₂⟩, r, ω', hω', ⟨e', he', h₁', h₂'⟩, -⟩
  exact ⟨⟨ω', hω', by rw [← h₁', ← h₂', π₀_eq_of_isIso_arrow hc e' he']⟩,
    ω, hω, by rw [← h₁, ← h₂, π₀_eq_of_isIso_arrow hc e he]⟩

end Published2.Links.HigherCat
