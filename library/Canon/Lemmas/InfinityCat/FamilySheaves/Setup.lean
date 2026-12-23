import Canon.InfinityCat.ProjectionMap
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionsBaseChange
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues

/-!
# Sheaves of a family of symmetric monoidal infinity-categories

For a coCartesian family `p : M ⟶ S × N(Fin_*)` of symmetric monoidal infinity-categories and a
map `v : K ⟶ S`, the sheaves on `v` are the coCartesian sections of `p` over `v` with their
pointwise tensor product, and a map `z` over `S` pulls them back by restriction.  The underlying
infinity-category is that of the sections over `v` of the members over `{*, 1}`; under this
identification pullback is restriction, on the nose.

## Main definitions and results

* `InfinityCat.FamilySheaves.oneProj p`: the members over `{*, 1}`.
* `InfinityCat.FamilySheaves.sheaves hp v`, with `FamilySheaves.pullback`.
* `InfinityCat.FamilySheaves.sectionsIso`: the underlying infinity-category as sections.
* `InfinityCat.FamilySheaves.sectionsIso_hom_comp_pullback`: pullback is restriction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.FamilySheaves

open MarkedPair SymmetricMonoidalInfinityCategory

variable {M S K L N : SSet.{u}} {p : M ⟶ S ⊗ NFin.{u}}

variable (p) in
/-- The members over `{*, 1}` of a family, mapped to the parameters. -/
abbrev oneProj : (InfinityCat.fibre (p ≫ snd S NFin.{u}) (NFin.pt.{u} 1) : SSet.{u}) ⟶ S :=
  (InfinityCat.fibre (p ≫ snd S NFin.{u}) (NFin.pt.{u} 1)).ι ≫ p ≫ fst S NFin.{u}

/-- The members over `{*, 1}` are a base change of the family. -/
theorem isPullback_oneProj :
    IsPullback (InfinityCat.fibre (p ≫ snd S NFin.{u}) (NFin.pt.{u} 1)).ι (oneProj p) p
      (lift (𝟙 S) (SSet.const (NFin.pt.{u} 1))) := by
  have h := isPullback_fibre_snd (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) (NFin.pt.{u} 1)
  rwa [← comp_lift, lift_fst_snd, Category.comp_id] at h

/-- The members over `{*, 1}` of a coCartesian family form a coCartesian fibration. -/
theorem isCoCartesianFibration_oneProj (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (oneProj p) :=
  hp.of_isPullback isPullback_oneProj

variable [Quasicategory S] (hp : IsCoCartesianFamily p)

/-- The sheaves on a map to the parameters, with their pointwise tensor product. -/
abbrev sheaves (v : K ⟶ S) : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨(coCartesianSections p (v ▷ NFin.{u}) : SSet.{u}), coCartesianSectionsProj p (v ▷ NFin.{u}),
    hp.isSymmetricMonoidal_sections v⟩

variable {v : K ⟶ S} {w : L ⟶ S} {x : N ⟶ S}

variable (p) in
/-- Pullback of sheaves along a map over the parameters. -/
def pullback (z : L ⟶ K) (h : z ≫ v = w) :
    (coCartesianSections p (v ▷ NFin.{u}) : SSet.{u}) ⟶ coCartesianSections p (w ▷ NFin.{u}) :=
  coCartesianSectionsRestrictTo p z (by rw [← comp_whiskerRight, h])

omit [Quasicategory S] in
/-- Pullback lies over pointed finite sets. -/
theorem pullback_proj (z : L ⟶ K) (h : z ≫ v = w) :
    pullback p z h ≫ coCartesianSectionsProj p (w ▷ NFin.{u}) =
      coCartesianSectionsProj p (v ▷ NFin.{u}) :=
  coCartesianSectionsRestrictTo_proj z _

omit [Quasicategory S] in
/-- Pullbacks compose. -/
theorem pullback_comp (z : L ⟶ K) (h : z ≫ v = w) (y : N ⟶ L) (h' : y ≫ w = x) :
    pullback p z h ≫ pullback p y h' =
      pullback p (y ≫ z) (by rw [Category.assoc, h, h']) :=
  coCartesianSectionsRestrictTo_comp z _ y _

omit [Quasicategory S] in
/-- Pullbacks along equal maps are equal. -/
theorem pullback_congr {z z' : L ⟶ K} (e : z = z') (h : z ≫ v = w) :
    pullback p z h = pullback p z' (e ▸ h) := by
  subst e
  rfl

/-- **Pullback is a symmetric monoidal functor.** -/
theorem isSymmetricMonoidalFunctor_pullback (z : L ⟶ K) (h : z ≫ v = w) :
    IsSymmetricMonoidalFunctor (sheaves hp v) (sheaves hp w) (pullback p z h) := by
  refine ⟨pullback_proj z h, fun e he => ?_⟩
  have hr := (hp.isSymMonFunctor_restrict v z).2 e he
  have key : ∀ (g : L ⊗ NFin.{u} ⟶ S ⊗ NFin.{u}) (he' : z ▷ _ ≫ v ▷ _ = g) (d),
      IsCoCartesianEdge (coCartesianSectionsProj p _) d →
        IsCoCartesianEdge (coCartesianSectionsProj p g)
          ((Subcomplex.homOfLE (le_of_eq (congrArg (coCartesianSections p) he'))).app _ d) := by
    rintro g rfl d hd
    exact hd
  exact key _ (by rw [← comp_whiskerRight, h]) _ hr

/-- Pullback of underlying sheaves, as a functor of quasicategories. -/
abbrev pullbackFunctor (z : L ⟶ K) (h : z ≫ v = w) :
    underlyingQCat (sheaves hp v) ⟶ underlyingQCat (sheaves hp w) :=
  underlyingFunctor (isSymmetricMonoidalFunctor_pullback hp z h)

variable (p) in
/-- The family of members over `{*, 1}` of all sheaves on `v`. -/
abbrev family (v : K ⟶ S) :
    K ⊗ (underlying (coCartesianSectionsProj p (v ▷ NFin.{u})) : SSet.{u}) ⟶ M :=
  MarkedPair.sectionFamily p (v ▷ NFin.{u}) (NFin.pt.{u} 1)

variable (p) in
/-- The family of the sections over `v` of the members over `{*, 1}`. -/
abbrev sectionsFamily (v : K ⟶ S) :
    K ⊗ sectionsOver (oneProj p) v ⟶
      (InfinityCat.fibre (p ≫ snd S NFin.{u}) (NFin.pt.{u} 1) : SSet.{u}) :=
  MarkedPair.sectionFamily (oneProj p) (fst K (Δ[0] : SSet.{u}) ≫ v) (stdSimplex.obj₀Equiv.symm 0)

omit [Quasicategory S] in
/-- Maps to sheaves are determined by their families. -/
theorem hom_ext {T : SSet.{u}}
    {a b : T ⟶ (underlying (coCartesianSectionsProj p (v ▷ NFin.{u})) : SSet.{u})}
    (h : K ◁ a ≫ family p v = K ◁ b ≫ family p v) : a = b :=
  sectionsAt_hom_ext h

omit [Quasicategory S] in
include hp in
/-- Sections over `v` of the members over `{*, 1}` are sheaves. -/
theorem exists_isIso_sectionsOver (v : K ⟶ S) :
    ∃ φ : sectionsOver (oneProj p) v ⟶
        (underlying (coCartesianSectionsProj p (v ▷ NFin.{u})) : SSet.{u}),
      IsIso φ ∧ K ◁ φ ≫ family p v =
        sectionsFamily p v ≫ (InfinityCat.fibre (p ≫ snd S NFin.{u}) (NFin.pt.{u} 1)).ι :=
  exists_isIso_sectionsAt_of_isPullback isPullback_oneProj hp.1 _ _
    (v ▷ NFin.{u}) (NFin.pt.{u} 1) (by
      rw [baseAt_fst]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)

/-- **The underlying infinity-category of sheaves** as sections. -/
def sectionsIso (v : K ⟶ S) :
    sectionsOver (oneProj p) v ≅ (underlyingQCat (sheaves hp v)).obj :=
  @asIso _ _ _ _ (exists_isIso_sectionsOver hp v).choose
    (exists_isIso_sectionsOver hp v).choose_spec.1

/-- The family of a section. -/
theorem whiskerLeft_sectionsIso_hom (v : K ⟶ S) :
    K ◁ (sectionsIso hp v).hom ≫ family p v =
      sectionsFamily p v ≫ (InfinityCat.fibre (p ≫ snd S NFin.{u}) (NFin.pt.{u} 1)).ι :=
  (exists_isIso_sectionsOver hp v).choose_spec.2

/-- The family of a pulled back sheaf. -/
theorem whiskerLeft_pullbackFunctor (z : L ⟶ K) (h : z ≫ v = w) :
    L ◁ (pullbackFunctor hp z h).hom ≫ family p w = z ▷ _ ≫ family p v :=
  whiskerLeft_sectionFamily_of_pre (by ext d x; rfl)

/-- **Pullback is restriction of sections.** -/
theorem sectionsIso_hom_comp_pullback (z : L ⟶ K) (h : z ≫ v = w) :
    (sectionsIso hp v).hom ≫ (pullbackFunctor hp z h).hom =
      restriction (oneProj p) z h ≫ (sectionsIso hp w).hom := by
  refine hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_pullbackFunctor, whiskerLeft_sectionsIso_hom, whisker_exchange_assoc,
    whiskerLeft_sectionsIso_hom, ← Category.assoc, ← Category.assoc, restriction_family]

/-- Pullback is conjugate to restriction. -/
theorem sectionsIso_inv_comp_restriction (z : L ⟶ K) (h : z ≫ v = w) :
    (sectionsIso hp v).inv ≫ restriction (oneProj p) z h =
      (pullbackFunctor hp z h).hom ≫ (sectionsIso hp w).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, sectionsIso_hom_comp_pullback, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Pullbacks of underlying sheaves compose. -/
theorem pullbackFunctor_comp (z : L ⟶ K) (h : z ≫ v = w) (y : N ⟶ L) (h' : y ≫ w = x) :
    pullbackFunctor hp z h ≫ pullbackFunctor hp y h' =
      pullbackFunctor hp (y ≫ z) (by rw [Category.assoc, h, h']) := by
  refine ObjectProperty.hom_ext _ (hom_ext ?_)
  change N ◁ ((pullbackFunctor hp z h).hom ≫ (pullbackFunctor hp y h').hom) ≫ _ = _
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_pullbackFunctor, whisker_exchange_assoc,
    whiskerLeft_pullbackFunctor, whiskerLeft_pullbackFunctor, comp_whiskerRight, Category.assoc]

omit [Quasicategory S] in
/-- Pullbacks along the two sides of a square over the parameters agree. -/
theorem pullback_square {N' : SSet.{u}} {x' : N' ⟶ S} {z : L ⟶ K} {h : z ≫ v = w} {y : N' ⟶ L}
    {h' : y ≫ w = x'} {z' : N ⟶ K} {k : z' ≫ v = x} {y' : N' ⟶ N} {k' : y' ≫ x = x'}
    (e : y ≫ z = y' ≫ z') :
    pullback p z h ≫ pullback p y h' = pullback p z' k ≫ pullback p y' k' :=
  coCartesianSectionsRestrictTo_square e _ _ _ _

end InfinityCat.FamilySheaves

end
