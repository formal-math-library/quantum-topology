/-
The foams from an identity web into the complex of an oriented closed composite.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ShiftedHoms
import Canon.Lemmas.FoamCategories.Sl2.CubeBracket

/-!
# Foams into the complex of an oriented link diagram

The homology of `HOM(1_ℓ, -)` on the complex of an oriented closed composite is that of the
Khovanov bracket of its diagram, with both gradings moved by the number of negative crossings.

* `FurtherTheory.Sl2Homology.nonempty_homology_bracket`: the complex of an oriented closed
  composite.
-/

open CategoryTheory Bicategory PresentedBicategory Diagram KhovanovB FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.Sl2Homology

variable {m : ℕ} {ℓ : Labels m}

/-- The number of negative crossings of an oriented diagram. -/
abbrev negatives (D : PD) (o : D.Orientation) : ℤ :=
  (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card

/-- **The foams from the identity web into the complex of an oriented closed composite have the
homology of the Khovanov bracket** of its diagram, in degrees that are higher by the number of
negative crossings. -/
theorem nonempty_homology_bracket (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) (i k : ℤ) :
    Nonempty (ShiftedHoms.homology ℓ (linkComplex hℓ w hw o).1 i k ≃+
      bracketHomology ℤ (linkDiagram ℓ w) (i + negatives _ o) (k + negatives _ o)) := by
  have h : ∀ j : ℤ, j + -turnShift ℓ w o + (linkRows (some ℓ) w).flatten.count Elementary.crossNeg =
      j + negatives (linkDiagram ℓ w) o := fun j => by
    rw [turnShift]
    ring
  obtain ⟨f⟩ := nonempty_wordComplex_bracket hℓ w hw (i + -turnShift ℓ w o)
    (k + -turnShift ℓ w o)
  rw [h, h] at f
  exact ⟨((ShiftedHoms.homologyShiftIso ℓ _ rfl k ≪≫ ShiftedHoms.homologyTranslateIso ℓ
    (wordComplex w hw).1 _ rfl).addCommGroupIsoToAddEquiv).trans f⟩

end FurtherTheory.Sl2Homology
