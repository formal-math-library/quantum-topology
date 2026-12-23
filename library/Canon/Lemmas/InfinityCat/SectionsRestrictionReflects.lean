import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# Natural equivalences of maps to coCartesian sections, from a restricted index

Maps to coCartesian sections over the parameters are naturally equivalent when their families
are, and, along a map of indices whose restriction of sections is an equivalence, already when
their restricted families are.  A homotopy of indices that is constant in the base gives a natural
equivalence of the restricted families.

## Main results

* `InfinityCat.areNaturallyEquivalentOver_of_familyOf`;
* `InfinityCat.areNaturallyEquivalentOver_of_familyOf_restrict`;
* `InfinityCat.areNaturallyEquivalentOver_whiskerRight_familyOf`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells (timesHomotopy lift_const_timesHomotopy)

variable {P Q S X Y Z : SSet.{u}} [Quasicategory S] [Quasicategory Z] {q : X ⟶ S} {g : Q ⊗ Z ⟶ S}

/-- Maps to coCartesian sections with naturally equivalent families are naturally equivalent over
the parameters. -/
theorem areNaturallyEquivalentOver_of_familyOf [InnerFibration q]
    {f f' : Y ⟶ (coCartesianSections q g : SSet.{u})}
    (hf : f ≫ coCartesianSectionsProj q g = f' ≫ coCartesianSectionsProj q g)
    (h : AreNaturallyEquivalentOver q (familyOf f) (familyOf f')) :
    AreNaturallyEquivalentOver (coCartesianSectionsProj q g) f f' := by
  obtain ⟨c, c₀, c₁, cq, hc⟩ := h.exists_invertibleTransformation
  have := innerFibration_familiesProj (g := g) (show InnerFibration q from inferInstance)
  obtain ⟨t, t₀, t₁, tq, ht⟩ := exists_invertibleTransformation_coCartesianSections hf c c₀ c₁
    (cq.trans (congrArg (fst _ _ ≫ ·) (uncurry_coCartesianFamilies_comp f))) hc
  exact areNaturallyEquivalentOver_of_transformation t t₀ t₁ tq ht

/-- Along a map of indices whose restriction of sections is an equivalence, maps to coCartesian
sections are naturally equivalent when their restricted families are. -/
theorem areNaturallyEquivalentOver_of_familyOf_restrict (hq : IsCoCartesianFibration q)
    {j : P ⟶ Q} (hj : IsEquivalence (coCartesianSectionsRestrict q g j))
    {f f' : Y ⟶ (coCartesianSections q g : SSet.{u})}
    (hf : f ≫ coCartesianSectionsProj q g = f' ≫ coCartesianSectionsProj q g)
    (h : AreNaturallyEquivalentOver q (j ▷ Y ≫ familyOf f) (j ▷ Y ≫ familyOf f')) :
    AreNaturallyEquivalentOver (coCartesianSectionsProj q g) f f' := by
  have := hq.1
  refine CatTransfer.areNaturallyEquivalentOver_of_comp hq.isCoCartesianFibration_familiesProj
    hq.isCoCartesianFibration_familiesProj
    (hj.isEquivalenceOver hq.isCoCartesianFibration_familiesProj
      hq.isCoCartesianFibration_familiesProj (coCartesianSectionsRestrict_proj q g j))
    (areNaturallyEquivalentOver_of_familyOf ?_ ?_)
  · rw [Category.assoc, Category.assoc, coCartesianSectionsRestrict_proj, hf]
  · rwa [familyOf, familyOf, uncurry_comp_coCartesianSectionsRestrict,
      uncurry_comp_coCartesianSectionsRestrict]

omit [Quasicategory S] [Quasicategory Z] in
/-- A homotopy of indices whose base is constant gives a natural equivalence of the restricted
families of a map to coCartesian sections. -/
theorem areNaturallyEquivalentOver_whiskerRight_familyOf (hq : IsCoCartesianFibration q)
    (W : P ⊗ Δ[1] ⟶ Q) (hW : timesHomotopy W Z ≫ g = fst _ _ ≫ (ι₀ ≫ W) ▷ Z ≫ g)
    (f : Y ⟶ (coCartesianSections q g : SSet.{u})) :
    AreNaturallyEquivalentOver q ((ι₀ ≫ W) ▷ Y ≫ familyOf f) ((ι₁ ≫ W) ▷ Y ≫ familyOf f) := by
  let z : Y ⟶ Z := f ≫ coCartesianSectionsProj q g
  have hfz : familyOf f ≫ q = Q ◁ z ≫ g := uncurry_coCartesianFamilies_comp f
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨timesHomotopy W Y ≫ familyOf f, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · have e : timesHomotopy W Y ≫ Q ◁ z = (P ◁ z) ▷ Δ[1] ≫ timesHomotopy W Z := by
      ext d x <;> rfl
    rw [Category.assoc, Category.assoc, hfz, reassoc_of% e, hW, whiskerRight_fst_assoc,
      ← whisker_exchange_assoc]
  · exact isCoCartesianEdge_component_timesHomotopy (familyOf f) W
      (fun e y => isCoCartesianEdge_uncurry_coCartesianFamilies f e y) x
  · rw [← Category.assoc]
    exact congrArg (· ≫ familyOf f) (lift_const_timesHomotopy _ _ _)
  · rw [← Category.assoc]
    exact congrArg (· ≫ familyOf f) (lift_const_timesHomotopy _ _ _)

end InfinityCat
