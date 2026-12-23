/-
Composition with a bounded complex as a functor between homotopy categories.
-/
import Canon.Algebra.Homology.BoundedTensor
import Canon.Lemmas.FoamCategories.Complexes.InvertibleComplex
import Canon.Lemmas.FoamCategories.Invariance.CommutingComplexes
import Canon.Lemmas.Homology.BoundedFunctor

/-!
# Composition with a bounded complex up to homotopy

In a bicategory with additive whiskering the horizontal composition with a bounded complex of
1-morphisms is a functor between the homotopy categories of bounded complexes
(`FoamCat.postcompComplex`).  Homotopy equivalent complexes give isomorphic functors, a composite
of complexes gives the composite functor, and a complex alone in degree `0` gives the functor of
its 1-morphism (`FoamCat.postcompComplexCongr`, `FoamCat.postcompComplexCompIso`,
`FoamCat.postcompComplexSingleIso`).

## Main definitions

* `FoamCat.postcompComplex`.
-/

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex

universe w v u

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- An object of the homotopy category of bounded complexes of 1-morphisms, as a bounded
complex. -/
abbrev boundedComplexOf {a b : B} (K : BoundedHomotopyCategory (a ⟶ b)) : BoundedHomComplex a b :=
  ⟨K.obj.as, K.property⟩

/-- A bounded complex of 1-morphisms as an object of the homotopy category. -/
abbrev toBoundedHomotopy {a b : B} (K : BoundedHomComplex a b) :
    BoundedHomotopyCategory (a ⟶ b) :=
  ⟨(HomotopyCategory.quotient (a ⟶ b) (ComplexShape.up ℤ)).obj K.1, K.2⟩

variable {a b c d : B}

/-- Homotopic chain maps give homotopic maps of composites. -/
theorem quotient_map_hcompComplexMap_congr {K K' : BoundedHomComplex a b}
    {L : BoundedHomComplex b c} {φ φ' : K.1 ⟶ K'.1}
    (h : (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map φ') :
    (HomotopyCategory.quotient _ _).map (hcompComplexMap φ (𝟙 L.1)) =
      (HomotopyCategory.quotient _ _).map (hcompComplexMap φ' (𝟙 L.1)) :=
  HomotopyCategory.eq_of_homotopy _ _
    (hcompComplexMapHomotopy (HomotopyCategory.homotopyOfEq φ φ' h) (Homotopy.refl _))

variable (c) in
/-- **Composition with a bounded complex**, as a functor between homotopy categories of bounded
complexes. -/
def postcompComplex (L : BoundedHomComplex a b) :
    BoundedHomotopyCategory (c ⟶ a) ⥤ BoundedHomotopyCategory (c ⟶ b) where
  obj K := toBoundedHomotopy (hcompComplex (boundedComplexOf K) L)
  map {K K'} f := ObjectProperty.homMk ((HomotopyCategory.quotient (c ⟶ b) (ComplexShape.up ℤ)).map
    (hcompComplexMap (K := boundedComplexOf K) (K' := boundedComplexOf K') f.hom.out (𝟙 L.1)))
  map_id K := ObjectProperty.hom_ext _ (by
    refine (quotient_map_hcompComplexMap_congr (K := boundedComplexOf K) (K' := boundedComplexOf K)
      (φ' := 𝟙 (boundedComplexOf K).1)
      ((HomotopyCategory.quotient_map_out _).trans ?_)).trans ?_
    · exact ((HomotopyCategory.quotient (c ⟶ a) (ComplexShape.up ℤ)).map_id _).symm
    · rw [hcompComplexMap_id]
      exact CategoryTheory.Functor.map_id _ _)
  map_comp {K K' K''} f g := ObjectProperty.hom_ext _ (by
    refine (quotient_map_hcompComplexMap_congr (K := boundedComplexOf K)
        (K' := boundedComplexOf K'')
      (φ' := (f.hom.out ≫ g.hom.out :
      (boundedComplexOf K).1 ⟶ (boundedComplexOf K'').1))
      ((HomotopyCategory.quotient_map_out _).trans ?_)).trans ?_
    · exact ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        (HomotopyCategory.quotient_map_out _) (HomotopyCategory.quotient_map_out _))).symm
    · conv_lhs => rw [← Category.comp_id (𝟙 L.1)]
      rw [hcompComplexMap_comp (K' := boundedComplexOf K')]
      exact CategoryTheory.Functor.map_comp _ _ _)

/-- The composition with a complex on a class of chain maps. -/
theorem postcompComplex_map {L : BoundedHomComplex a b} {K K' : BoundedHomotopyCategory (c ⟶ a)}
    (φ : K.obj.as ⟶ K'.obj.as) :
    (postcompComplex c L).map
        (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map φ) : K ⟶ K') =
      ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map
        (hcompComplexMap (K := boundedComplexOf K) (K' := boundedComplexOf K') φ (𝟙 L.1))) :=
  ObjectProperty.hom_ext _
    (quotient_map_hcompComplexMap_congr (HomotopyCategory.quotient_map_out _))

/-- An isomorphism of bounded complexes up to homotopy from a homotopy equivalence. -/
def boundedIso {K K' : BoundedHomotopyCategory (a ⟶ b)}
    (e : HomotopyEquiv K.obj.as K'.obj.as) : K ≅ K' :=
  (ObjectProperty.fullyFaithfulι _).preimageIso (HomotopyCategory.isoOfHomotopyEquiv e)

/-- A homotopy equivalence from an isomorphism of bounded complexes up to homotopy. -/
def homotopyEquivOfBoundedIso {K K' : BoundedHomComplex a b}
    (e : toBoundedHomotopy K ≅ toBoundedHomotopy K') : HomotopyEquiv K.1 K'.1 :=
  HomotopyCategory.homotopyEquivOfIso ((ObjectProperty.ι _).mapIso e)

variable (c) in
/-- Homotopy equivalent complexes give isomorphic functors. -/
def postcompComplexCongr {L L' : BoundedHomComplex a b} (e : HomotopyEquiv L.1 L'.1) :
    postcompComplex c L ≅ postcompComplex c L' :=
  NatIso.ofComponents (fun K => boundedIso
    (hcompComplexHomotopyEquiv (K := boundedComplexOf K) (HomotopyEquiv.refl _) e))
    fun {K K'} f => by
      obtain ⟨φ, rfl⟩ := BoundedHomotopyCategory.exists_homMk_quotient_map f
      rw [postcompComplex_map, postcompComplex_map]
      refine ObjectProperty.hom_ext _ ?_
      change (HomotopyCategory.quotient _ _).map (hcompComplexMap φ (𝟙 L.1)) ≫
          (HomotopyCategory.quotient _ _).map
            (hcompComplexMap (K := boundedComplexOf K') (𝟙 K'.obj.as) e.hom) =
        (HomotopyCategory.quotient _ _).map
            (hcompComplexMap (K := boundedComplexOf K) (𝟙 K.obj.as) e.hom) ≫
          (HomotopyCategory.quotient _ _).map
            (hcompComplexMap (K := boundedComplexOf K) (K' := boundedComplexOf K') φ (𝟙 L'.1))
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          ← hcompComplexMap_comp,
        ← hcompComplexMap_comp]
      simp only [Category.comp_id, Category.id_comp]

variable (c) in
/-- The functor of a composite of complexes is the composite of their functors. -/
def postcompComplexCompIso {e : B} (L : BoundedHomComplex a b) (M : BoundedHomComplex b e) :
    postcompComplex c L ⋙ postcompComplex c M ≅ postcompComplex c (hcompComplex L M) :=
  NatIso.ofComponents (fun K => boundedIso
    (HomotopyEquiv.ofIso (hcompComplexAssociator (boundedComplexOf K) L M)))
    fun {K K'} f => by
      obtain ⟨φ, rfl⟩ := BoundedHomotopyCategory.exists_homMk_quotient_map f
      rw [Functor.comp_map, postcompComplex_map, postcompComplex_map]
      refine (congrArg (· ≫ _) (postcompComplex_map
        (K := (postcompComplex c L).obj K) (K' := (postcompComplex c L).obj K') _)).trans ?_
      refine ObjectProperty.hom_ext _ ?_
      exact ((HomotopyCategory.quotient (c ⟶ e) (ComplexShape.up ℤ)).map_comp _ _).symm.trans
        ((congrArg _ ((hcompComplexAssociator_naturality (K := boundedComplexOf K)
          (K' := boundedComplexOf K') φ (𝟙 L.1) (𝟙 M.1)).trans
            (by rw [hcompComplexMap_id]; rfl))).trans
          (CategoryTheory.Functor.map_comp _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Composing with a 1-morphism in degree `0` is natural. -/
theorem hcompComplexSingleIso_naturality {K K' : BoundedHomComplex a b} (f : b ⟶ c)
    (φ : K.1 ⟶ K'.1) :
    hcompComplexMap φ (𝟙 (singleComplex f).1) ≫ (hcompComplexSingleIso K' f).hom =
      (hcompComplexSingleIso K f).hom ≫
        (letI : ((postcomposing a b c).obj f).Additive := postcomposing_obj_additive a b c f
         ((postcomposing a b c).obj f).mapHomologicalComplex (ComplexShape.up ℤ)).map φ := by
  have := precomposing_additive a b c
  have : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  have : ∀ g : b ⟶ c, ((precomposing a b c).flip.obj g).Additive :=
    fun g => ⟨LocallyPreadditive.add_whiskerRight _ _ g⟩
  have : (precomposing a b c).flip.Additive :=
    ⟨fun {_ _ η θ} => by ext g; exact LocallyPreadditive.whiskerLeft_add g η θ⟩
  have : HasZeroObject (b ⟶ c) := hasZeroObject_of_hasFiniteBiproducts _
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 (singleComplex f).2
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 (singleComplex f).2
  have := hasMapBifunctor_of_isBounded (precomposing a b c).flip (singleComplex f).2 K.2
  have := hasMapBifunctor_of_isBounded (precomposing a b c).flip (singleComplex f).2 K'.2
  have : HasMapBifunctor ((single (b ⟶ c) (ComplexShape.up ℤ) 0).obj f) K.1
      (precomposing a b c).flip (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b c).flip (isBounded_single f 0) K.2
  have : HasMapBifunctor ((single (b ⟶ c) (ComplexShape.up ℤ) 0).obj f) K'.1
      (precomposing a b c).flip (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b c).flip (isBounded_single f 0) K'.2
  have hs : ((((postcomposing a b c).obj f).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) ≫
      (mapBifunctorSingleIso (precomposing a b c).flip f K'.1).hom =
      (mapBifunctorSingleIso (precomposing a b c).flip f K.1).hom ≫
        mapBifunctorMap (𝟙 _) φ (precomposing a b c).flip (ComplexShape.up ℤ) := by
    ext n
    simp [mapBifunctorSingleIso, mapBifunctorSingleHom]
    exact (((precomposing a b c).flip.map
      (singleObjXSelf (ComplexShape.up ℤ) 0 f).inv).naturality_assoc (φ.f n) _)
  have hr : ∀ (K : BoundedHomComplex a b)
      [HasMapBifunctor K.1 (singleComplex f).1 (precomposing a b c) (ComplexShape.up ℤ)],
      (mapBifunctorIsoOfNatIso (ComplexShape.up ℤ) (Iso.refl (precomposing a b c)) K.1
        (singleComplex f).1).hom = 𝟙 _ := fun K _ => by
    ext n i j h
    simp [mapBifunctorIsoOfNatIso, mapBifunctorHomologicalComplexIso,
      HomologicalComplex₂.total.mapIso]
    exact Category.id_comp _
  simp only [hcompComplexSingleIso, mapBifunctorExchangeIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, hs, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [hr, hr]
  erw [Category.id_comp, Category.id_comp]
  exact mapBifunctorFlipIso_hom_naturality (φ₁ := 𝟙 (singleComplex f).1) (φ₂ := φ)
    (F := (precomposing a b c).flip) (ComplexShape.up ℤ)

variable (c) in
/-- The functor of a 1-morphism in degree `0`. -/
def postcompComplexSingleIso (f : a ⟶ b) :
    postcompComplex c (singleComplex f) ≅
      (letI : ((postcomposing c a b).obj f).Additive := postcomposing_obj_additive c a b f
       BoundedHomotopyCategory.mapFunctor ((postcomposing c a b).obj f)) :=
  letI : ((postcomposing c a b).obj f).Additive := postcomposing_obj_additive c a b f
  NatIso.ofComponents (fun K => boundedIso
    (HomotopyEquiv.ofIso (hcompComplexSingleIso (boundedComplexOf K) f)))
    fun {K K'} g => by
      obtain ⟨φ, rfl⟩ := BoundedHomotopyCategory.exists_homMk_quotient_map g
      rw [postcompComplex_map]
      refine ObjectProperty.hom_ext _ ?_
      exact ((HomotopyCategory.quotient (c ⟶ b) (ComplexShape.up ℤ)).map_comp _ _).symm.trans
        ((congrArg _ (hcompComplexSingleIso_naturality (K := boundedComplexOf K)
          (K' := boundedComplexOf K') f φ)).trans
          (CategoryTheory.Functor.map_comp _ _ _))

end FoamCat

end
