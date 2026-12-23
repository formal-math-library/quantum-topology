import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.Vertices
import Canon.HigherFusion.Ribbon.Proofs.RecoveredRibbon
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.FixedPointDiagram

/-!
# The ordinary categories that the rotations fix

An ordinary rigid braided category underlies a homotopy fixed point of the rotations exactly when it
has a ribbon structure.

## Main results

* `Supplements.Brd.exists_fixedPoint_iff_exists_isRibbon`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace HigherFusion

/-- A levelwise weak equivalence of triple Segal spaces is an equivalence of their truncations. -/
theorem isEquivalence_truncationMap {Y Y' : NUpleSimplicialSpace.{0} (2 + 1)} (φ : Y ⟶ Y')
    (hY : IsNFoldSegal Y) (hY' : ∀ k, SSet.KanComplex (Y'.obj k))
    (hφ : ∀ k, IsWeakEquivalence (φ.app k)) : (truncationMap φ).IsEquivalence :=
  BraidedDualizability.FFT.isEquivalence_hoCatMap _ (fun _ => hφ _)
    (fun _ => hY.kanComplex_level _) (fun _ => hY' _)
    (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      ((hY.curry_obj ⦋1⦌).curry_obj ⦋1⦌))

/-- A ribbon (∞,1)-category gives its ribbon structure to every rigid braided category whose double
delooping is equivalent to its own. -/
theorem RibbonCategory.exists_isRibbon_of_areEquivalent (D : RibbonCategory) {E : Type}
    [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
    (h : Supplements.AreEquivalent D.Y (gridDelooping E)) :
    ∃ θ : 𝟭 E ≅ 𝟭 E, TensorCat.IsRibbon θ := by
  obtain ⟨M, a, a', hM, ha, ha'⟩ := h
  have hD := D.isKMonoidal
  have hE := isKMonoidal_gridDelooping E
  obtain ⟨m, b, r, φ, ⟨B⟩, hφ⟩ := D.isFixedPoint.exists_isRibbon_truncation
  obtain ⟨m₁, b₁, ⟨B₁⟩⟩ := exists_braidedTruncationComparisons (Y := M)
    ((FurtherTheory.FusionLoops.HigherCat.isNFoldSegal_iff_of_levelwise a
      (fun _ => hD.1.1.kanComplex_level _) hM ha).1 hD.1.1)
    ((isJConnected_iff_of_levelwise a ha).1 (hD.2 1 rfl))
  obtain ⟨m₂, b₂, -, F, hF, hF', -, ⟨B₂⟩⟩ := exists_braided_gridValue E
  obtain ⟨hK⟩ := nonempty_braided_truncationMap a hD.1.1 (hD.2 1 rfl) B.braided B₁
  obtain ⟨hL⟩ := nonempty_braided_truncationMap a' hE.1.1 (hE.2 1 rfl) B₂ B₁
  have := isEquivalence_truncationMap a hD.1.1 hM ha
  have := isEquivalence_truncationMap a' hE.1.1 hM ha'
  let : (F ⋙ truncationMap a').asEquivalence.functor.Braided :=
    inferInstanceAs (F ⋙ truncationMap a').Braided
  let := TensorCat.inverseBraided (F ⋙ truncationMap a').asEquivalence
  obtain ⟨θ, h⟩ := TensorCat.exists_preservesTwist_of_isEquivalence
    (truncationMap a ⋙ (F ⋙ truncationMap a').asEquivalence.inverse) φ
  exact ⟨θ, TensorCat.IsRibbon.map_of_essSurj _ h hφ⟩

end HigherFusion

namespace Supplements

/-- The fixed point of a ribbon (∞,1)-category lies over the vertex of its double delooping. -/
theorem mk_forget_fixedPoint_eq_iff (D : RibbonCategory) {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) {Γ : FramedPictureKanExtension Y} {x : Brd _⦋0⦌}
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) :
    SSet.π₀.mk ((homotopyFixedPoints.forget rotations Brd).app (op ⦋0⦌) D.fixedPoint) =
      SSet.π₀.mk x ↔ AreEquivalent D.Y Y := by
  have hD : ∀ k, SSet.KanComplex (D.Y.obj k) := fun _ => D.isKMonoidal.1.1.kanComplex_level _
  obtain ⟨Γ', hΓ'⟩ := exists_calculus hD
    { G := FramedPictureCell.incl.op ⋙ D.G
      kanComplex := fun _ => D.kanComplex _
      comparison := D.comparison
      isWeakEquivalence_comparison := D.isWeakEquivalence_comparison
      isRightKanExtension := D.isRightKanExtension }
    (fun _ => coherentNat.kanComplex_of_kanComplex D.kanComplex)
    (Functor.whiskerLeft FramedPictureCell.incl.op (cobar.unit D.G))
    fun _ => cobar.isWeakEquivalence_unit_app _ _
  have hc := isCalculusFamily_constant (p := ⦋0⦌) D.toRotatedPictureExtension D.isKMonoidal
    D.hasAdjoints D.isRightKanExtension
  rw [← mk_eq_mk_iff_areEquivalent hD hY (x := ⟨_, hc⟩) (eqToIso hΓ') e]
  exact iff_of_eq (congrArg (· = SSet.π₀.mk x) (congrArg
    (SSet.mapπ₀ (homotopyFixedPoints.forget rotations Brd))
      (D.presents.mk_eq (presents_fixedPoint hc) D.kanComplex)))

/-- **The ordinary categories that the rotations fix.**  An ordinary rigid braided category `E` is a
vertex of `Brd` through a graphical calculus of its double delooping, by
`Supplements.exists_vertex_of_isKMonoidal`.  It underlies a homotopy fixed point of the rotations
exactly when it has a ribbon structure (Lurie, Example 4.4.14). -/
theorem Brd.exists_fixedPoint_iff_exists_isRibbon {E : Type} [SmallCategory E]
    [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
    {Γ : FramedPictureKanExtension (gridDelooping E)} {x : Brd _⦋0⦌}
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) :
    (∃ y : (homotopyFixedPoints rotations Brd) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget rotations Brd).app (op ⦋0⦌) y) = SSet.π₀.mk x) ↔
        ∃ θ : 𝟭 E ≅ 𝟭 E, TensorCat.IsRibbon θ := by
  have hE := isKMonoidal_gridDelooping E
  have kE : ∀ k, SSet.KanComplex ((gridDelooping E).obj k) := fun _ => hE.1.1.kanComplex_level _
  refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨θ, hθ⟩ => ?_⟩
  · obtain ⟨D, rfl⟩ := RibbonCategory.exists_eq_fixedPoint_and_homotopic_iff.1 y
    exact D.exists_isRibbon_of_areEquivalent ((mk_forget_fixedPoint_eq_iff D kE e).1 hy)
  · obtain ⟨D, hD⟩ := RotatedPictureExtension.isFixedPoint_of_isKMonoidal
      (sectionRibbon θ (isEquivalence_value_of_isRibbon hθ)) hE (hasAdjoints_gridDelooping E)
    have hY : D.Y = gridDelooping E := congrArg (fun C => C.Y) hD
    exact ⟨D.fixedPoint, (mk_forget_fixedPoint_eq_iff D kE e).2
      (.of_isWeakEquivalence kE (eqToHom hY) fun _ => isWeakEquivalence_of_isIso _)⟩

end Supplements

end
