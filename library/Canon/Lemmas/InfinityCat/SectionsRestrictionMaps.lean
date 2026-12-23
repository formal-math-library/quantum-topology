import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.InfinityCat.MappingClasses
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Maps that restrict coCartesian sections

A map between coCartesian sections is the restriction along `j` as soon as its family is the
restricted family; such maps compose. Restriction along `j` is a homotopy equivalence on the
sections of left fibrations if one vertex is left anodyne both before and after `j`. Full
faithfulness obeys two-out-of-three from the right.

## Main results

* `InfinityCat.isHomotopyEquivalence_restrict_of_leftAnodyne`
* `InfinityCat.sectionsAt.isFullyFaithful_of_restriction`
* `InfinityCat.isFullyFaithful_of_comp_right`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K K' L B E T : SSet.{u}}

/-- **Restriction along a map that matches two left anodyne vertices** is a homotopy equivalence
on the sections of every left fibration. -/
theorem isHomotopyEquivalence_restrict_of_leftAnodyne {j : K ⟶ L} (v : (Δ[0] : SSet.{u}) ⟶ K)
    (hv : leftAnodyne v) (hvj : leftAnodyne (v ≫ j)) {X : SSet.{u}} {p : X ⟶ L}
    (hp : leftFibrations p) : IsHomotopyEquivalence (mapOver.restrict j p) := by
  have h₁ : IsHomotopyEquivalence (mapOver.restrict (v ≫ j) p) :=
    isHomotopyEquivalence_of_hasLiftingProperty_boundary _ fun n =>
      (LeftLocalization.restricts_of_leftAnodyne
        (Over.homMk (v ≫ j) (Category.comp_id _) : Over.mk (v ≫ j) ⟶ Over.mk (𝟙 L)) hvj
        (V := Over.mk p) hp) _ (MorphismProperty.monomorphisms.infer_property ∂Δ[n].ι)
  have h₂ : IsHomotopyEquivalence (mapOver.precomp v (rfl : v ≫ j = v ≫ j) p) :=
    isHomotopyEquivalence_of_hasLiftingProperty_boundary _ fun n =>
      (LeftLocalization.restricts_of_leftAnodyne
        (Over.homMk v rfl : Over.mk (v ≫ j) ⟶ Over.mk j) hv
        (V := Over.mk p) hp) _ (MorphismProperty.monomorphisms.infer_property ∂Δ[n].ι)
  have := leftFibrations.kanComplex_mapOver hp (𝟙 L)
  have := leftFibrations.kanComplex_mapOver hp j
  exact isHomotopyEquivalence_of_isWeakEquivalence
    (h₂.isWeakEquivalence.of_comp_right
      ((mapOver.restrict_comp_precomp v j p).symm ▸ h₁.isWeakEquivalence))

/-- A composite of homotopy equivalences of mapping spaces is one. -/
theorem isHomotopyEquivalence_mapSpaceMap_comp {C D F : SSet.{u}} [Quasicategory C]
    [Quasicategory F] {f : C ⟶ D} {g : D ⟶ F} {x y : C _⦋0⦌}
    (hf : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap f x y))
    (hg : InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap g (f.app _ x) (f.app _ y))) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (f ≫ g) x y) := by
  have key : mapSpaceMap (f ≫ g) x y = mapSpaceMap f x y ≫ mapSpaceMap g _ _ := by
    have hfg := arrows_comp_mapSpaceMap (f ≫ g) (𝟙 (C.mapSpace x y))
    have hf' := arrows_comp_mapSpaceMap f (𝟙 (C.mapSpace x y))
    simp only [Category.id_comp] at hfg hf'
    refine mapSpace.hom_ext (hfg.trans ?_)
    exact (Category.assoc _ f g).symm.trans ((congrArg (· ≫ g) hf').symm.trans
      (arrows_comp_mapSpaceMap g (mapSpaceMap f x y)).symm)
  rw [key]
  exact MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    ((IsHomotopyEquivalence.isWeakEquivalence hf).comp
      (IsHomotopyEquivalence.isWeakEquivalence hg))

/-- **A functor followed by a fully faithful one into a fully faithful composite** is fully
faithful. -/
theorem isFullyFaithful_of_comp_right {C D F : SSet.{u}} [Quasicategory C] [Quasicategory D]
    [Quasicategory F] {f : C ⟶ D} {g : D ⟶ F} (hg : IsFullyFaithful g)
    (hfg : IsFullyFaithful (f ≫ g)) : IsFullyFaithful f := isFullyFaithful_iff.2 fun x y => by
  have key : mapSpaceMap (f ≫ g) x y = mapSpaceMap f x y ≫ mapSpaceMap g _ _ := by
    have hfg := arrows_comp_mapSpaceMap (f ≫ g) (𝟙 (C.mapSpace x y))
    have hf' := arrows_comp_mapSpaceMap f (𝟙 (C.mapSpace x y))
    simp only [Category.id_comp] at hfg hf'
    refine mapSpace.hom_ext (hfg.trans ?_)
    exact (Category.assoc _ f g).symm.trans ((congrArg (· ≫ g) hf').symm.trans
      (arrows_comp_mapSpaceMap g (mapSpaceMap f x y)).symm)
  exact MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    ((IsHomotopyEquivalence.isWeakEquivalence (isFullyFaithful_iff.1 hg _ _)).of_comp_right
      (key ▸ IsHomotopyEquivalence.isWeakEquivalence (isFullyFaithful_iff.1 hfg x y)))

namespace sectionsAt

variable {q : E ⟶ B} {t : T _⦋0⦌} {G : K ⊗ T ⟶ B} {G' : L ⊗ T ⟶ B} {j : K ⟶ L}

/-- Restriction of coCartesian sections exists along every map over the base. -/
theorem exists_restriction (h : j ▷ T ≫ G' = G) :
    ∃ R : (sectionsAt q G' t : SSet.{u}) ⟶ (sectionsAt q G t : SSet.{u}),
      K ◁ R ≫ family q G t = j ▷ _ ≫ family q G' t := by
  subst h
  exact ⟨_, whiskerLeft_fibreMap_restrict_family q G' j t⟩

/-- A map with the restricted family is fully faithful as soon as restriction is. -/
theorem isFullyFaithful_of_restriction (h : j ▷ T ≫ G' = G)
    {R : (sectionsAt q G' t : SSet.{u}) ⟶ (sectionsAt q G t : SSet.{u})}
    (hR : K ◁ R ≫ family q G t = j ▷ _ ≫ family q G' t)
    (hff : IsFullyFaithful (fibreMap (coCartesianSectionsRestrict q G' j)
      (coCartesianSectionsRestrict_proj q G' j) t)) : IsFullyFaithful R := by
  subst h
  rwa [hom_ext (hR.trans (whiskerLeft_fibreMap_restrict_family q G' j t).symm)]

/-- A map with the restricted family is a homotopy equivalence on mapping spaces where restriction
is. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_restriction (h : j ▷ T ≫ G' = G)
    {R : (sectionsAt q G' t : SSet.{u}) ⟶ (sectionsAt q G t : SSet.{u})}
    (hR : K ◁ R ≫ family q G t = j ▷ _ ≫ family q G' t)
    {a b : (sectionsAt q G' t : SSet.{u}) _⦋0⦌}
    (hj : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap
      (fibreMap (coCartesianSectionsRestrict q G' j)
        (coCartesianSectionsRestrict_proj q G' j) t) a b)) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap R a b) := by
  subst h
  rwa [hom_ext (hR.trans (whiskerLeft_fibreMap_restrict_family q G' j t).symm)]

/-- Restrictions compose. -/
theorem whiskerLeft_comp_restriction {G'' : K' ⊗ T ⟶ B} {i : K' ⟶ K}
    {R : (sectionsAt q G' t : SSet.{u}) ⟶ (sectionsAt q G t : SSet.{u})}
    (hR : K ◁ R ≫ family q G t = j ▷ _ ≫ family q G' t)
    {R' : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G'' t : SSet.{u})}
    (hR' : K' ◁ R' ≫ family q G'' t = i ▷ _ ≫ family q G t) :
    K' ◁ (R ≫ R') ≫ family q G'' t = (i ≫ j) ▷ _ ≫ family q G' t := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hR', whisker_exchange_assoc, hR,
    comp_whiskerRight, Category.assoc]

end sectionsAt

end InfinityCat

end
