import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# Restriction of coCartesian sections along homotopic maps

Restricting coCartesian sections along two maps that are homotopic over the base gives naturally
equivalent results: an edge of a section over a constant edge of the base is invertible.

## Main results

* `InfinityCat.areNaturallyEquivalent_of_familyOf_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells (timesHomotopy)

variable {P Q S X Z : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- Two maps to coCartesian sections that restrict the sections along the ends of a homotopy over
the base are naturally equivalent. -/
theorem areNaturallyEquivalent_of_familyOf_eq [InnerFibration q] [Quasicategory Z]
    {g : Q ⊗ Z ⟶ S} {g' : P ⊗ Z ⟶ S} (W : P ⊗ Δ[1] ⟶ Q)
    (hW : timesHomotopy W Z ≫ g = fst _ _ ≫ g')
    {f f' : (coCartesianSections q g : SSet.{u}) ⟶ coCartesianSections q g'}
    (hf : f ≫ coCartesianSectionsProj q g' = coCartesianSectionsProj q g)
    (hf' : f' ≫ coCartesianSectionsProj q g' = coCartesianSectionsProj q g)
    (h₀ : familyOf f = (ι₀ ≫ W) ▷ _ ≫ familyOf (𝟙 _))
    (h₁ : familyOf f' = (ι₁ ≫ W) ▷ _ ≫ familyOf (𝟙 _)) : AreNaturallyEquivalent f f' := by
  let w : Q ⊗ (coCartesianSections q g : SSet.{u}) ⟶ X := familyOf (𝟙 _)
  have hw : w ≫ q = Q ◁ coCartesianSectionsProj q g ≫ g := by
    refine (uncurry_coCartesianFamilies_comp (𝟙 _)).trans ?_
    rw [Category.id_comp]
  have hc : (timesHomotopy W _ ≫ w) ≫ q = fst _ _ ≫ P ◁ coCartesianSectionsProj q g ≫ g' := by
    rw [Category.assoc, hw]
    refine Eq.trans ?_ (congrArg ((P ◁ coCartesianSectionsProj q g) ▷ Δ[1] ≫ ·) hW)
    ext d x
    rfl
  refine areNaturallyEquivalent_coCartesianSections (hf.trans hf'.symm) (timesHomotopy W _ ≫ w)
    h₀.symm h₁.symm (by rw [hf]; exact hc) fun x => ?_
  obtain ⟨I⟩ := (isCoCartesianEdge_component_timesHomotopy w W
    (isCoCartesianEdge_uncurry_coCartesianFamilies (𝟙 _)) x).invStruct_of_degenerate
      (s := (P ◁ coCartesianSectionsProj q g ≫ g').app _ x) (by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hc, component_fst_comp])
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
