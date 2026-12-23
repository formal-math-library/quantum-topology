import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Stable.RightExactStable
import Canon.Lemmas.InfinityCat.Stable.ShiftFunctorValues
import Canon.Lemmas.InfinityCat.Stable.SuspensionSource
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# The shift functors are unique and inverse equivalences

In a stable infinity-category the evaluations of suspension squares at the first and at the last
corner are trivial fibrations.  So suspension functors are unique up to natural equivalence, so
are loop functors, and the two are inverse equivalences.

See more: Lurie, *Higher algebra*, Section 1.1.2.

## Main results

* `FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_of_areShiftFunctors`
* `FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_suspension_loop`,
  `FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_loop_suspension`
* `FoundationalLemmas.SuspensionSquare.isEquivalence_of_areShiftFunctors`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace FoundationalLemmas.SuspensionSquare

/-- Maps with the same composite with an equivalence are naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp_eq {A X Y : SSet.{u}} {E : X ⟶ Y} (hE : IsEquivalence E)
    {f g : A ⟶ X} (h : f ≫ E = g ≫ E) : AreNaturallyEquivalent f g := by
  obtain ⟨hX, hY, G, h₁, -⟩ := hE
  have e := h₁.comp_left f
  have e' := h₁.comp_left g
  rw [← Category.assoc, h, Category.assoc, Category.comp_id] at e
  rw [Category.comp_id] at e'
  exact e.trans e'.symm

/-- A section of an equivalence is inverse to it on the other side too. -/
theorem areNaturallyEquivalent_comp_section {X Y : SSet.{u}} {E : X ⟶ Y} (hE : IsEquivalence E)
    {s : Y ⟶ X} (h : s ≫ E = 𝟙 Y) : AreNaturallyEquivalent (E ≫ s) (𝟙 X) :=
  areNaturallyEquivalent_of_comp_eq hE (by rw [Category.assoc, h, Category.comp_id,
      Category.id_comp])

variable {C : SSet.{u}} {S L S' L' : C ⟶ C}

/-- In a stable infinity-category shift functors are two functors of squares of suspension, one
a section of the first corner and one of the last. -/
theorem exists_sections (hC : IsStableCategory C) (h : AreShiftFunctors C S L) :
    ∃ s l : C ⟶ (suspensionDiagrams C : SSet.{u}),
      (s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0) = 𝟙 C ∧
        s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1) = S) ∧
      l ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1) = 𝟙 C ∧
        l ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0) = L := by
  obtain ⟨⟨s, hs⟩, hl⟩ := h
  rw [loopDiagrams_eq_suspensionDiagrams hC] at hl
  obtain ⟨l, hl⟩ := hl
  exact ⟨s, l, hs, hl⟩

/-- Suspension functors of a stable infinity-category are naturally equivalent to each other,
and so are loop functors. -/
theorem areNaturallyEquivalent_of_areShiftFunctors (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) (h' : AreShiftFunctors C S' L') :
    AreNaturallyEquivalent S S' ∧ AreNaturallyEquivalent L L' := by
  obtain ⟨s, l, ⟨hs₀, hs₁⟩, hl₁, hl₀⟩ := exists_sections hC h
  obtain ⟨s', l', ⟨hs₀', hs₁'⟩, hl₁', hl₀'⟩ := exists_sections hC h'
  constructor
  · rw [← hs₁, ← hs₁']
    exact (areNaturallyEquivalent_of_comp_eq (isEquivalence_suspensionFirstCorner_of_stable hC)
      (hs₀.trans hs₀'.symm)).comp_right _
  · rw [← hl₀, ← hl₀']
    exact (areNaturallyEquivalent_of_comp_eq (isEquivalence_suspensionLastCorner hC)
      (hl₁.trans hl₁'.symm)).comp_right _

/-- Suspension followed by loops is naturally equivalent to the identity. -/
theorem areNaturallyEquivalent_suspension_loop (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) : AreNaturallyEquivalent (S ≫ L) (𝟙 C) := by
  obtain ⟨s, l, ⟨hs₀, hs₁⟩, hl₁, hl₀⟩ := exists_sections hC h
  have e := ((areNaturallyEquivalent_comp_section (isEquivalence_suspensionLastCorner hC)
      hl₁).comp_left
    s).comp_right ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0))
  rw [Category.comp_id, hs₀] at e
  simp only [Category.assoc] at e
  rw [hl₀] at e
  rw [← hs₁]
  simpa only [Category.assoc] using e

/-- Loops followed by suspension is naturally equivalent to the identity. -/
theorem areNaturallyEquivalent_loop_suspension (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) : AreNaturallyEquivalent (L ≫ S) (𝟙 C) := by
  obtain ⟨s, l, ⟨hs₀, hs₁⟩, hl₁, hl₀⟩ := exists_sections hC h
  have e := ((areNaturallyEquivalent_comp_section (isEquivalence_suspensionFirstCorner_of_stable hC)
      hs₀).comp_left
    l).comp_right ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1))
  rw [Category.comp_id, hl₁] at e
  simp only [Category.assoc] at e
  rw [hs₁] at e
  rw [← hl₀]
  simpa only [Category.assoc] using e

/-- The shift functors of a stable infinity-category are equivalences. -/
theorem isEquivalence_of_areShiftFunctors (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) : IsEquivalence S ∧ IsEquivalence L := by
  have := hC.quasicategory
  have e := areNaturallyEquivalent_suspension_loop hC h
  have e' := areNaturallyEquivalent_loop_suspension hC h
  exact ⟨⟨inferInstance, inferInstance, L, e.symm, e'⟩, inferInstance, inferInstance, S, e'.symm, e⟩

end FoundationalLemmas.SuspensionSquare
