import Canon.HigherFusion.Ribbon.Proofs.FreeRibbonCategory

/-!
# The truncation of the space of oriented framed tangles

The space of oriented framed tangles, made a triple Segal space, is a braided monoidal
(∞,1)-category delooped twice.  Its truncation is the braided monoidal category of isotopy classes
of framed tangles.

## Main results

* `HigherFusion.exists_braided_truncation_orientedTang`
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat

noncomputable section

namespace HigherFusion

/-- **The truncation of oriented framed tangles is the category of framed tangles.**  Let `Y` be a
triple Segal space, connected in the first two directions, to which the oriented framed tangles
`OrientedTang` map by weak equivalences of all levels.  Its truncation, with the braided monoidal
structure that `Y` induces, is the braided monoidal category of isotopy classes of framed
tangles. -/
theorem exists_braided_truncation_orientedTang {Y : NUpleSimplicialSpace.{0} 3}
    (i : OrientedTang ⟶ Y) (hi : ∀ K, IsWeakEquivalence (i.app K)) (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) :
    ∃ (_ : MonoidalCategory (BraidedTruncation Y)) (_ : BraidedCategory (BraidedTruncation Y))
      (F : TangleB.FT ⥤ BraidedTruncation Y) (_ : F.Braided),
      F.IsEquivalence ∧ Nonempty (BraidedTruncationComparisons Y) := by
  obtain ⟨G, ⟨R⟩⟩ := Ribbon.exists_presented i hi hY
  have := R.isEquivalence_truncation hi hY
  obtain ⟨A⟩ := Ribbon.columnProducts.nonempty_alongComparisons hi hY R
  obtain ⟨m, b, _, _, _, F, hF, hF', _⟩ :=
    exists_ribbon_transport TangleB.FT.twist TangleB.FT.isRibbon_twist G
  exact ⟨m, b, F, hF, hF', A.nonempty_comparisons (A.isAssociator_stackIso hY hc)⟩

end HigherFusion

end
