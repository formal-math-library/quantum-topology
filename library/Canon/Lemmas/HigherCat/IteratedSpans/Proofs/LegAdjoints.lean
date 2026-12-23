import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjointable
import Canon.Lemmas.HigherCat.IteratedSpans.Proofs.Reversal
import Canon.Lemmas.HigherCat.IteratedSpans.Proofs.StringCells

/-!
# The adjoints of the spans of a map

A map of spaces gives a span from its source to its target and one back.  The first is left adjoint
to the second, and the second, read backwards, is left adjoint to the first.  So both have adjoints
of all orders.

## Main results

* `HigherCat.SpanLegs.isAdjointable_leg`
-/

open CategoryTheory Simplicial Opposite CobordismGeneral.Algebras Supplements HigherCat.Bridge
  CobordismLow.DimensionTwo

namespace HigherCat.SpanLegs

noncomputable section

variable {n p : ℕ} {m : SegalGamma} {R : Type} [SmallCategory R] {S : Set R}
  {M G : (BaseShape n p m)ᵒᵖ × R ⥤ SSet.{0}} {f : M ⟶ G}

/-- Two morphisms, each of them left adjoint to the other, are adjointable. -/
theorem isAdjointable_of_exchange {Y : SimplicialObject (SimplicialObject SSet.{1})}
    {z ω : levelPoint Y 4} (hz : AdmitsAdjoints.IsAdjunctionCell Y z)
    (hω : AdmitsAdjoints.IsAdjunctionCell Y ω)
    (h₁ : SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (edgeOf Y z 2 3))
    (h₂ : SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk (edgeOf Y z 1 2)) :
    DualPart.IsAdjointable Y (edgeOf Y z 1 2) ∧ DualPart.IsAdjointable Y (edgeOf Y z 2 3) := by
  let T : Set (levelPoint Y 1) := {g | SSet.π₀.mk g = SSet.π₀.mk (edgeOf Y z 1 2) ∨
    SSet.π₀.mk g = SSet.π₀.mk (edgeOf Y z 2 3)}
  have h : ∀ g ∈ T, (∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
        SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk g ∧ edgeOf Y ω 2 3 ∈ T) ∧
      ∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
        SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk g ∧ edgeOf Y ω 1 2 ∈ T := by
    rintro g (hg | hg)
    · exact ⟨⟨z, hz, hg.symm, .inr rfl⟩, ω, hω, h₂.trans hg.symm, .inr h₁⟩
    · exact ⟨⟨ω, hω, h₁.trans hg.symm, .inl h₂⟩, z, hz, hg.symm, .inl rfl⟩
  exact ⟨⟨T, .inl rfl, h⟩, T, .inr rfl, h⟩

/-- The two spans of a map of spaces have adjoints of all orders. -/
theorem isAdjointable_leg (hp : p + 1 < n) (hf : IsSpanLeg S f)
    (hrows : ∀ a, IsSegalSpace ((((spans n S).obj m).cells (p + 1)).obj a))
    (hcols : ∀ b, IsSegalSpace (((spans n S).obj m).cells (p + 1) ⋙ (evaluation _ _).obj b))
    (hc : IsCompleteSegalSpace ((((spans n S).obj m).cells (p + 1)) _⦋2⦌)) :
    DualPart.IsAdjointable (((spans n S).obj m).cells (p + 1))
      (mapPoint (stringCells hp hf ≫ cellsUnit n m S (p + 1))
        (isoNervePoint (chainEdge adjStrings fullString 1 2))) ∧
    DualPart.IsAdjointable (((spans n S).obj m).cells (p + 1))
      (mapPoint (stringCells hp hf ≫ cellsUnit n m S (p + 1))
        (isoNervePoint (chainEdge adjStrings fullString 2 3))) := by
  have e (i l : Fin 5) : edgeOf _ (mapPoint (stringCells hp hf ≫ cellsUnit n m S (p + 1))
      (isoNervePoint fullString)) i l = mapPoint (stringCells hp hf ≫ cellsUnit n m S (p + 1))
        (isoNervePoint (chainEdge adjStrings fullString i l)) :=
    (edgeOf_map _ _ i l).trans
      (congrArg (mapPoint _) (map_isoNervePoint _ fullString))
  have hz := UnitCounitCell.map (stringCells hp hf ≫ cellsUnit n m S (p + 1))
    stringAdjunction.isAdjunctionCell
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell_spans_exchange S m hp hrows hcols hc hz
  rw [← e, ← e]
  exact isAdjointable_of_exchange hz hω h₁ h₂

end

end HigherCat.SpanLegs
