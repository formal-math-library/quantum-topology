/-
The value of a constant theory at the bounding circle: the even and the odd line.
-/
import Canon.Lemmas.CircleCore.Comparisons
import Canon.Lemmas.FurtherNotions.CircleModels.LineStates

/-!
# The two lines as the value at the bounding circle

The states of the constant theory with values in the even and the odd line are these two lines, with
the braiding without signs. Other braidings, such as that of odd vector spaces, give other braided
categories.

* `AdditionalLemmas.Discs.lineComparisons`: the value of the constant theory.
* `AdditionalLemmas.Discs.eq_of_braided`: the braiding of the two lines matters.
-/

open CategoryTheory MonoidalCategory HigherCat HigherFusion FurtherNotions.CircleModels

noncomputable section

namespace AdditionalLemmas.Discs

/-- In the constant theory with values in the even and the odd line, states are multiplied by adding
up their lines. -/
def lineProducts : Products lineTheory (fun r => (lineValue 0).obj (hoCat.mk r))
    fun r => (lineValue 0).map r.hom where
  product h := lineProduct 0 h
  natural h := lineProduct_natural 0 h
  isotopy _ _ _ _ _ := rfl
  raise _ _ _ _ _ := rfl
  assoc h₁₂ h₂₃ h h' _ _ _ _ := Labelled.hom_ext <| by
    simp [lineProduct]
    rfl
  braiding _ _ _ _ := Labelled.hom_ext <| by
    simp
    rfl
  disc _ h := ⟨lineUnit 0 _ h⟩

/-- The value of this theory at the bounding circle consists of the two lines, with the braiding
without signs. -/
def lineComparisons : Comparisons lineTheory (Labelled (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2)) :=
  .ofValue nonempty_unique_gradedLines isInjectivelyFibrant_gradedLines
    isSymmetricMonoidal_gradedLines nonempty_lineStates.some (lineValue 0) lineProducts

section Braidings

variable {b b' : ZMod 2 →+ ZMod 2 →+ ZMod 2}

/-- Faithful functors keep the sign of an automorphism. -/
theorem label_map_endo (H : Labelled b ⥤ Labelled b') [H.Faithful] {X : Labelled b} (f : X ⟶ X) :
    Labelled.label (H.map f) = Labelled.label f := by
  have h : ∀ s t : ZMod 2, (s = 0 ↔ t = 0) → s = t := by decide
  refine h _ _ ⟨fun h => ?_, fun h => ?_⟩
  · have : H.map f = H.map (𝟙 X) := (Labelled.hom_ext h).trans (H.map_id X).symm
    rw [H.map_injective this, Labelled.label_id]
  · rw [show f = 𝟙 X from Labelled.hom_ext h, H.map_id, Labelled.label_id]

/-- **The braiding of the two lines matters**: different braidings give different braided
categories. -/
theorem eq_of_braided (H : Labelled b ⥤ Labelled b') [H.Braided] [H.IsEquivalence] : b = b' := by
  have h₂ : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  let X : Labelled b := ⟨1⟩
  have hX : (H.obj X).deg = 1 := by
    refine (h₂ _).resolve_left fun h => ?_
    let i : H.obj X ≅ H.obj (𝟙_ _) := Labelled.isoMk 0 h ≪≫ Functor.Monoidal.εIso H
    exact one_ne_zero (α := ZMod 2) (H.preimageIso i).hom.2
  have h₁ : b 1 1 = b' 1 1 := by
    have e := congrArg Labelled.label (Functor.map_braiding H X X)
    have e' := congrArg Labelled.label (Functor.Monoidal.δ_μ H X X)
    rw [label_map_endo] at e
    simp only [Labelled.label_comp, Labelled.label_id, Labelled.label_braiding, hX] at e e'
    linear_combination e + e'
  ext i j
  obtain rfl | rfl := h₂ i <;> obtain rfl | rfl := h₂ j <;> simp [h₁]

end Braidings

end AdditionalLemmas.Discs

end
