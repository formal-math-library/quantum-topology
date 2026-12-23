import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.LocalizationBelowAdjunction

/-!
# Uniqueness of the localization below a level

Two localizations `L_n` on the prespectrum objects of a quasi-category are naturally isomorphic
on the homotopy category, compatibly with their units.

## Main results

* `nonempty_hoMap_iso_of_isLocalizationBelow`: the natural isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace FoundationalLemmas.SpectrificationBelow

open SSet

variable {C : SSet.{u}} {n : ℤ}
  {L L' : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})}

/-- Any two localizations below `n` are naturally isomorphic on the homotopy category. -/
theorem nonempty_hoMap_iso_of_isLocalizationBelow (h : IsLocalizationBelow C n L)
    (h' : IsLocalizationBelow C n L') : Nonempty (hoMap L ≅ hoMap L') := by
  obtain ⟨η, -, hη, -, -, -⟩ := exists_reflection_of_isLocalizationBelow h
  obtain ⟨η', -, hη', -, -, -⟩ := exists_reflection_of_isLocalizationBelow h'
  have key : ∀ {M N : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})}
      (hN : IsLocalizationBelow C n N) (ζ : 𝟭 _ ⟶ hoMap M),
      (∀ X Z : (prespectrumObjects C : SSet.{u}) _⦋0⦌,
        IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex Z.1)
            (homOfVertex Z.1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex Z.1) →
          Function.Bijective fun f : (hoMap M).obj (hoVertex X) ⟶ hoVertex Z ↦
            ζ.app (hoVertex X) ≫ f) →
      ∀ X Y, Function.Bijective fun f : (hoMap M).obj X ⟶ (hoMap N).obj Y ↦ ζ.app X ≫ f := by
    intro M N hN ζ hζ X Y
    obtain ⟨X, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨Y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact hζ X (N.app _ Y) (isRightKanExtension_value hN Y)
  choose f hf using fun X ↦ (key h' η hη X X).2 (η'.app X)
  choose g hg using fun X ↦ (key h η' hη' X X).2 (η.app X)
  simp only at hf hg
  refine ⟨NatIso.ofComponents (fun X ↦ ⟨f X, g X, ?_, ?_⟩) fun {X Y} m ↦ ?_⟩
  · exact (key h η hη X X).1 (by simp [reassoc_of% hf X, hg X])
  · exact (key h' η' hη' X X).1 (by simp [reassoc_of% hg X, hf X])
  · refine (key h' η hη X Y).1 ?_
    have e := η.naturality m
    have e' := η'.naturality m
    simp only [Functor.id_obj, Functor.id_map] at e e'
    change η.app X ≫ (hoMap L).map m ≫ f Y = η.app X ≫ f X ≫ (hoMap L').map m
    rw [← reassoc_of% e, hf Y, reassoc_of% hf X, e']

end FoundationalLemmas.SpectrificationBelow

end
