/-
Adjunctions in the levels of an n-fold Segal space are those of its homotopy 2-categories.
-/
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.HigherCat.Proofs.CellBoundary

/-!
# Adjunctions in the levels and adjunctions in homotopy 2-categories, for one morphism

`HigherCat.AdmitsAdjoints.IsAdjunctionCell` reads an adjunction between `(k + 1)`-morphisms in the
levels of an n-uple simplicial space. In a complete n-fold Segal space it finds the adjoints that
Lurie defines (Definition 2.3.13): the `k`-morphisms with a given boundary form an
`(∞, n - k)`-category, and an adjoint of a `(k + 1)`-morphism is an adjoint in the homotopy
2-category of this one.

## Main results

* `HigherCat.homotopyBicategory_adjoints_iff_isAdjunctionCell`
-/

universe u

open CategoryTheory CobordismLurie HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open Published3.Links.FibreAdjoints

namespace HigherCat

variable {n : ℕ}

open Simplicial in
/-- A `k`-morphism of a complete space has a left, respectively a right, adjoint given by cells
exactly when it is up to a path the right, respectively the left, side of an adjunction. -/
theorem exists_isAdjointPair_iff_isAdjunctionCell {N k : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (hX : IsCompleteNFoldSegal X) (hk : k < N) (f : levelPoint (X.cells k) 1) :
    ((∃ l, AdmitsAdjoints.IsAdjointPair (X.cells k) l f) ↔
        ∃ ω, AdmitsAdjoints.IsAdjunctionCell (X.cells k) ω ∧
          SSet.π₀.mk (edgeOf _ ω 2 3) = SSet.π₀.mk f) ∧
      ((∃ r, AdmitsAdjoints.IsAdjointPair (X.cells k) f r) ↔
        ∃ ω, AdmitsAdjoints.IsAdjunctionCell (X.cells k) ω ∧
          SSet.π₀.mk (edgeOf _ ω 1 2) = SSet.π₀.mk f) := by
  have : SSet.KanComplex ((X.cells k _⦋1⦌) _⦋0⦌) := hX.2.1 _
  have path {e : HoArrow (X.cells k _⦋1⦌)} (he : e.IsIso) :
      SSet.π₀.mk e.src = SSet.π₀.mk e.tgt :=
    π₀_eq_of_isIso_arrow (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hk
      (hX.2.2 ⟨k, hk⟩) _) e he
  refine ⟨⟨?_, IsSide.exists_left⟩, ?_, IsSide.exists_right⟩
  · rintro ⟨l, ω, hω, -, e, he, rfl, ht⟩
    exact ⟨ω, hω, ht ▸ (path he).symm⟩
  · rintro ⟨r, ω, hω, ⟨e, he, rfl, ht⟩, -⟩
    exact ⟨ω, hω, ht ▸ (path he).symm⟩

/-- A 1-morphism of the homotopy 2-category of the `k`-morphisms with boundary `s` has a left,
respectively a right, adjoint exactly when the `(k + 1)`-morphism under it is up to a path the
right, respectively the left, side of an adjunction. -/
theorem exists_adjunction_iff_isAdjunctionCell : {k : ℕ} →
    {X : NUpleSimplicialSpace.{u} (n + 2 + k)} → (hX : IsCompleteNFoldSegal X) →
    (s : CellBoundary k X) → {a b : HomotopyBicategory (cellSpace X s) (hX.cellSpace s).1} →
    (f : a ⟶ b) →
    ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g f)) ↔
        ∃ ω, AdmitsAdjoints.IsAdjunctionCell (X.cells (k + 1)) ω ∧ SSet.π₀.mk (edgeOf _ ω 2 3) =
          SSet.π₀.mk (underlyingCell X s (HomotopyBicategory.edge f))) ∧
      ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g)) ↔
        ∃ ω, AdmitsAdjoints.IsAdjunctionCell (X.cells (k + 1)) ω ∧ SSet.π₀.mk (edgeOf _ ω 1 2) =
          SSet.π₀.mk (underlyingCell X s (HomotopyBicategory.edge f)))
  | 0, _, hX, _, _, _, f =>
    have h := exists_isAdjointPair_iff_isAdjunctionCell hX (by omega) (HomotopyBicategory.edge f)
    ⟨(HomotopyBicategory.exists_leftAdjoint_iff_isAdjointPair hX.1 hX f).trans h.1,
      (HomotopyBicategory.exists_rightAdjoint_iff_isAdjointPair hX.1 hX f).trans h.2⟩
  | k + 1, _, hX, ⟨x, y, s⟩, _, _, f =>
    have h := exists_adjunction_iff_isAdjunctionCell
      (RecursiveAdjoints.isCompleteNFoldSegal_homSpace hX x y) s f
    have hk : k + 1 < n + 2 + k := by omega
    ⟨h.1.trans (exists_isAdjunctionCell_homSpace_iff hX hk (.inr ⟨rfl, rfl⟩) _),
      h.2.trans (exists_isAdjunctionCell_homSpace_iff hX hk (.inl ⟨rfl, rfl⟩) _)⟩

/-- **Adjoints of a `(k + 1)`-morphism as Lurie defines them.** Let `X` be a complete
`(n + 2 + k)`-fold Segal space and `s` a boundary of `k`-morphisms. A 1-morphism of the homotopy
2-category of the `k`-morphisms with boundary `s` has a left adjoint there exactly when the
`(k + 1)`-morphism of `X` under it is, up to a path, the right side of an adjunction in the levels
of `X` (`AdmitsAdjoints.IsAdjunctionCell`), and a right adjoint exactly when it is the left side of
one. Every `(k + 1)`-morphism of `X` is covered. -/
theorem homotopyBicategory_adjoints_iff_isAdjunctionCell {k : ℕ}
    {X : NUpleSimplicialSpace.{u} (n + 2 + k)} (hX : IsCompleteNFoldSegal X) :
    (∀ (s : CellBoundary k X) (a b : HomotopyBicategory (cellSpace X s) (hX.cellSpace s).1)
      (f : a ⟶ b),
      ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g f)) ↔
          ∃ ω, AdmitsAdjoints.IsAdjunctionCell (X.cells (k + 1)) ω ∧ SSet.π₀.mk (edgeOf _ ω 2 3) =
            SSet.π₀.mk (underlyingCell X s (HomotopyBicategory.edge f))) ∧
        ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g)) ↔
          ∃ ω, AdmitsAdjoints.IsAdjunctionCell (X.cells (k + 1)) ω ∧ SSet.π₀.mk (edgeOf _ ω 1 2) =
            SSet.π₀.mk (underlyingCell X s (HomotopyBicategory.edge f)))) ∧
      ∀ x : levelPoint (X.cells (k + 1)) 1, ∃ (s : CellBoundary k X)
        (a b : HomotopyBicategory (cellSpace X s) (hX.cellSpace s).1) (f : a ⟶ b),
        underlyingCell X s (HomotopyBicategory.edge f) = x :=
  ⟨fun s _ _ f => exists_adjunction_iff_isAdjunctionCell hX s f, exists_underlyingCell_eq hX⟩

end HigherCat
