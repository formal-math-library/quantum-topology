import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.StableSections.SectionCylinders
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasInvariance

/-!
# Pullback to the atlas on maps out of the structure sheaf

A point `a` over an algebra with spectrum `Y` is a map of prestacks from the points of `Y`, and
the dg points of this map go through the dg points with a map from `a`.  So when maps out of
structure sheaves on the affine schemes of points do not change along a class of maps generating
coproducts with `a₀`, pullback along the map of `a₀` is bijective on maps out of the structure
sheaf.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.pointFunctor X e`, with `dgPointsMap_pointFunctor`;
* `DerivedGeometry.ClassicalPrestack.isHomotopyEquivalence_underlyingPullback_pointFunctor`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry
open InfinityCat InfinityCat.MarkedPair
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemePointOfDgPoint
  isPullback_schemePointOfDgPoint schemeDeRhamPrestackMap)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] (X : ClassicalPrestack k) {Y : Over (Spec (CommRingCat.of k))}
  {a : X.obj} (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a)) ⟶ Y) [IsIso e]

/-- Maps out of a point have a strict section over the points of its scheme. -/
theorem exists_sliceSection : ∃ G, G ⋙ sliceToScheme X e = 𝟭 _ := by
  obtain ⟨hfull, hfaith, hsurj⟩ := full_faithful_surjective_sliceToScheme X e
  choose o ho using hsurj
  refine ⟨{ obj := o
            map := fun {z w} f => (sliceToScheme X e).preimage
              (eqToHom (ho z) ≫ f ≫ eqToHom (ho w).symm)
            map_id := fun z => (sliceToScheme X e).map_injective (by simp)
            map_comp := fun f g => (sliceToScheme X e).map_injective (by simp) },
    CategoryTheory.Functor.ext ho fun z w f => by simp⟩

/-- The pushforwards of a point, as maps out of it, strictly over the points of its scheme. -/
def sliceSection : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements ⥤
    (X.mapsFrom a).Elements :=
  (exists_sliceSection X e).choose

/-- It is a section. -/
theorem sliceSection_comp : sliceSection X e ⋙ sliceToScheme X e = 𝟭 _ :=
  (exists_sliceSection X e).choose_spec

/-- A point as a map from the points of its scheme. -/
def pointFunctor : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ X.toBasedCategory where
  toFunctor := sliceSection X e ⋙ CategoryOfElements.π (X.mapsFrom a)
  w := by
    change (sliceSection X e ⋙ sliceToScheme X e) ⋙ CategoryOfElements.π _ = CategoryOfElements.π _
    rw [sliceSection_comp]
    rfl

/-- On classical points it is the pushforward of the point. -/
theorem dgPointsMap_pointFunctor_classicalPoints :
    Prestack.dgPointsMap (deRhamMap (pointFunctor X e)) ≫ classicalPoints X =
      (schemePointOfDgPoint Y ≫ nerveMap (sliceSection X e)) ≫
        nerveMap (CategoryOfElements.π (X.mapsFrom a)) := by
  ext d x
  rfl

/-- A dg point of the scheme, with the map from the point. -/
def schemeSlice : (Prestack.dgPoints (schemeDeRham Y) : SSet.{u + 1}) ⟶
    (nerveElements (classicalPoints X) (X.mapsFrom a)).left :=
  pullback.lift (Prestack.dgPointsMap (deRhamMap (pointFunctor X e)))
    (schemePointOfDgPoint Y ≫ nerveMap (sliceSection X e))
    (dgPointsMap_pointFunctor_classicalPoints X e)

/-- It is a section of the trivial fibration to the dg points of the scheme. -/
theorem schemeSlice_sliceScheme : schemeSlice X e ≫ sliceScheme X e = 𝟙 _ := by
  refine (isPullback_schemePointOfDgPoint Y).hom_ext ?_ ?_
  · rw [Category.assoc, sliceScheme_point, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (schemePointOfDgPoint Y ≫ ·) ?_).trans
      (Category.comp_id _))
    change nerveMap (sliceSection X e ⋙ sliceToScheme X e) = _
    rw [sliceSection_comp]
    rfl
  · rw [Category.assoc, sliceScheme_algebra, Category.id_comp, ← Category.assoc]
    refine (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_
    exact Prestack.dgPointsMap_algebra _

/-- **The dg points of the map of a point** go through the atlas. -/
theorem dgPointsMap_pointFunctor :
    Prestack.dgPointsMap (deRhamMap (pointFunctor X e)) = schemeSlice X e ≫ slicePoints X a :=
  (pullback.lift_fst _ _ _).symm

end DerivedGeometry.ClassicalPrestack

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The algebras as modules over themselves, in the family of single modules. -/
def unitSectionOne : DGAlgebra k ⟶
    (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  Subcomplex.lift (unitSection k) (range_le_fibre _ _ _ (unitSection_toNFin k))

/-- It is a section. -/
theorem unitSectionOne_proj : unitSectionOne k ≫ moduleOneProj k = 𝟙 _ :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (unitSection_algebra k)

variable {k}

/-- It sends edges to coCartesian edges. -/
theorem isCoCartesianEdge_unitSectionOne [Algebra ℚ k]
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (e : (DGAlgebra k) _⦋1⦌) :
    IsCoCartesianEdge (moduleOneProj k) ((unitSectionOne k).app _ e) :=
  (Straightening.isCoCartesianEdge_app_iff_of_isPullback hM isPullback_moduleOneProj _).1
    (isCoCartesianEdge_unitSection e)

namespace Prestack

/-- The section of the structure sheaf. -/
theorem value_sectionsIso_inv_structureSheaf [Algebra ℚ k]
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (Y : Prestack k) :
    InfinityCat.sectionsAt.value (moduleOneProj k) _ _
        ((sectionsIso hM Y).inv.app _ (structureSheaf Y)) =
      dgPoints.algebra Y ≫ unitSectionOne k := by
  rw [← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (dgPoints.algebra Y ≫ ·) (Subcomplex.lift_ι _ _))).symm
  have h₁ : lift (𝟙 _) (SSet.const ((sectionsIso hM Y).inv.app _ (structureSheaf Y))) =
      lift (𝟙 _) (SSet.const (structureSheaf Y)) ≫
        (dgPoints Y : SSet.{u + 1}) ◁ (sectionsIso hM Y).inv := by
    rw [lift_whiskerLeft, const_comp]
  rw [InfinityCat.sectionsAt.value, h₁, Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) (whiskerLeft_sectionsIso_inv hM Y)).trans ?_
  refine Eq.trans ?_ ((homVertexEquiv _ _).symm_apply_apply _)
  refine Eq.symm ((InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((InfinityCat.coCartesianSections _ _).ι ≫ fst _ _) (structureSheaf Y).1).trans ?_)
  rw [qcohFamily, InfinityCat.MarkedPair.sectionFamily_eq_family, InfinityCat.sectionsAt.family]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  ext d z <;> rfl

/-- Every section is that of a sheaf. -/
theorem exists_sectionsIso_inv_app [Algebra ℚ k] (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (W : Prestack k) (G : (sectionsOver (moduleOneProj k) (dgPoints.algebra W)) _⦋0⦌) :
    ∃ G', (sectionsIso hM W).inv.app _ G' = G :=
  ((isIso_iff_bijective _).1 (inferInstance : IsIso ((sectionsIso hM W).inv.app (op ⦋0⦌)))).2 G

/-- Pullback is a homotopy equivalence on maps between sheaves when restriction is one on their
sections. -/
theorem isHomotopyEquivalence_underlyingPullback_of_restriction [Algebra ℚ k]
    [Quasicategory (DGAlgebra k)] (hM : IsCoCartesianFibration (moduleFamilyProj k))
    {W W' : Prestack k} (f : W ⟶ W') (x y : (QCoh W' : SSet.{u + 1}) _⦋0⦌)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap
      (restriction (moduleOneProj k) (dgPointsMap f) (dgPointsMap_algebra f))
      ((sectionsIso hM W').inv.app _ x) ((sectionsIso hM W').inv.app _ y))) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (underlyingPullback f) x y) := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra W)
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra W')
  have := InfinityCat.quasicategory_of_iso (sectionsIso hM W)
  have := InfinityCat.quasicategory_of_iso (sectionsIso hM W')
  rw [underlyingPullback_eq_restriction hM f]
  exact isHomotopyEquivalence_mapSpaceMap_comp
    (isFullyFaithful_iff.1
      (InfinityCat.isEquivalence_of_isIso (sectionsIso hM W').inv).isFullyFaithful_mapSpace _ _)
    (isHomotopyEquivalence_mapSpaceMap_comp h
      (isFullyFaithful_iff.1
        (InfinityCat.isEquivalence_of_isIso (sectionsIso hM W).hom).isFullyFaithful_mapSpace _ _))

/-- Restriction is a homotopy equivalence on maps between sections when pullback is one on their
sheaves. -/
theorem isHomotopyEquivalence_restriction_of_underlyingPullback [Algebra ℚ k]
    [Quasicategory (DGAlgebra k)] (hM : IsCoCartesianFibration (moduleFamilyProj k))
    {W W' : Prestack k} (f : W ⟶ W') (x y : (QCoh W' : SSet.{u + 1}) _⦋0⦌)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (underlyingPullback f) x y)) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap
      (restriction (moduleOneProj k) (dgPointsMap f) (dgPointsMap_algebra f))
      ((sectionsIso hM W').inv.app _ x) ((sectionsIso hM W').inv.app _ y)) := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra W)
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra W')
  have := InfinityCat.quasicategory_of_iso (sectionsIso hM W)
  have := InfinityCat.quasicategory_of_iso (sectionsIso hM W')
  have h' := isHomotopyEquivalence_mapSpaceMap_comp h
    (isFullyFaithful_iff.1
      (InfinityCat.isEquivalence_of_isIso (sectionsIso hM W).inv).isFullyFaithful_mapSpace _ _)
  rw [underlyingPullback_eq_restriction hM f, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at h'
  exact MappingClass.isHomotopyEquivalence_mapSpaceMap_of_comp_left
    (isFullyFaithful_iff.1
      (InfinityCat.isEquivalence_of_isIso (sectionsIso hM W').inv).isFullyFaithful_mapSpace _ _) h'

end Prestack

namespace ClassicalPrestack

section Restriction

variable {k : Type u} [Field k] {X : ClassicalPrestack k} [Quasicategory (DGAlgebra k)]
  [Quasicategory (Prestack.dgPoints X.deRham : SSet.{u + 1})]
  {M : SSet.{u + 1}} {q : M ⟶ DGAlgebra k} {Y : Over (Spec (CommRingCat.of k))}

/-- Restriction along the dg points of the map of a point is bijective on maps out of a pulled
back section, if it is so along the maps of `Q` on the affine schemes of points. -/
theorem isHomotopyEquivalence_restriction_pointFunctor (hq : IsCoCartesianFibration q)
    {U : DGAlgebra k ⟶ M} (hU : U ≫ q = 𝟙 _) (hUc : ∀ e, IsCoCartesianEdge q (U.app _ e))
    {a₀ : X.obj} (R : ObjectProperty X.obj) (ha₀ : R a₀) (Q : MorphismProperty X.obj)
    (hpairs : ∀ a : X.obj, R a → ∃ (b : X.obj) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b), R b ∧ Q m₁ ∧
      ∀ {y : X.obj} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y), ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)
    (ha : ∀ y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌,
      Nonempty (a₀ ⟶ ((classicalPoints X).app _ y : ComposableArrows X.obj 0).obj 0))
    (hinv : ∀ {a b : X.obj} (m : a ⟶ b), R a → Q m →
      ∀ u G : (sectionsOver q (Prestack.dgPoints.algebra (schemeDeRham (pointSpec a)))) _⦋0⦌,
        InfinityCat.sectionsAt.value q _ _ u =
            Prestack.dgPoints.algebra (schemeDeRham (pointSpec a)) ≫ U →
          InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (restriction q
            (Prestack.dgPointsMap (schemeDeRhamPrestackMap
              ((algSpec (CommRingCat.of k)).map (X.p.map m).op)))
            (Prestack.dgPointsMap_algebra _)) u G))
    (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a₀)) ⟶ Y) [IsIso e]
    (u G : (sectionsOver q (Prestack.dgPoints.algebra X.deRham)) _⦋0⦌)
    (hu : InfinityCat.sectionsAt.value q _ _ u = Prestack.dgPoints.algebra X.deRham ≫ U) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (restriction q
      (Prestack.dgPointsMap (deRhamMap (pointFunctor X e))) (Prestack.dgPointsMap_algebra _))
        u G) := by
  have := quasicategory_sectionsOver hq.1 (Prestack.dgPoints.algebra X.deRham)
  have := quasicategory_sectionsOver hq.1 (Prestack.dgPoints.algebra (schemeDeRham Y))
  have h₀ := isHomotopyEquivalence_restriction_slicePoints hq hU hUc R ha₀ Q hpairs ha hinv u G hu
  have hd : Descends q (slicePoints X a₀ ≫ Prestack.dgPoints.algebra X.deRham)
      (schemeSlice X e) := by
    rw [← show sliceScheme X e ≫ Prestack.dgPoints.algebra _ =
      slicePoints X a₀ ≫ Prestack.dgPoints.algebra X.deRham from sliceScheme_algebra X e]
    exact (descends_of_trivialFibration hq.1 (trivialFibrations_sliceScheme X e)).of_comp_left
      (by rw [schemeSlice_sliceScheme]; exact descends_id hq.1 _)
  have hs : schemeSlice X e ≫ slicePoints X a₀ ≫ Prestack.dgPoints.algebra X.deRham =
      Prestack.dgPoints.algebra (schemeDeRham Y) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (dgPointsMap_pointFunctor X e).symm).trans
      (Prestack.dgPointsMap_algebra (deRhamMap (pointFunctor X e))))
  have hse := (descends_iff_isEquivalence hs).1 hd
  have := hse.1
  have h₁ := isHomotopyEquivalence_mapSpaceMap_comp h₀
    (isFullyFaithful_iff.1 hse.isFullyFaithful_mapSpace _ _)
  rwa [restriction_comp, restriction_congr _ _ (dgPointsMap_pointFunctor X e).symm] at h₁

end Restriction

open Prestack

variable {k : Type u} [Field k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (X : ClassicalPrestack k)
  [Quasicategory (Prestack.dgPoints X.deRham : SSet.{u + 1})]
  {Y : Over (Spec (CommRingCat.of k))} {a₀ : X.obj}
  (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a₀)) ⟶ Y) [IsIso e]

/-- **Pullback to the atlas is bijective on maps out of the structure sheaf**, if it is so along
the maps of `Q` on the affine schemes of points. -/
theorem isHomotopyEquivalence_underlyingPullback_pointFunctor
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (R : ObjectProperty X.obj) (ha₀ : R a₀) (Q : MorphismProperty X.obj)
    (hpairs : ∀ a : X.obj, R a → ∃ (b : X.obj) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b), R b ∧ Q m₁ ∧
      ∀ {y : X.obj} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y), ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)
    (ha : ∀ y : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌,
      Nonempty (a₀ ⟶ ((classicalPoints X).app _ y : ComposableArrows X.obj 0).obj 0))
    (hinv : ∀ {a b : X.obj} (m : a ⟶ b), R a → Q m →
      ∀ G : (QCoh (schemeDeRham (pointSpec a)) : SSet.{u + 1}) _⦋0⦌,
        InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (underlyingPullback
          (schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map (X.p.map m).op)))
          (structureSheaf _) G))
    (G : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (underlyingPullback (deRhamMap (pointFunctor X e)))
        (structureSheaf X.deRham) G) := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  refine isHomotopyEquivalence_underlyingPullback_of_restriction hM _ _ _ ?_
  refine isHomotopyEquivalence_restriction_pointFunctor hq (unitSectionOne_proj k)
    (isCoCartesianEdge_unitSectionOne hM) R ha₀ Q hpairs ha (fun {a b} m hRa hm u G hu => ?_) e _ _
    (value_sectionsIso_inv_structureSheaf hM _)
  obtain rfl : u = (sectionsIso hM _).inv.app _ (structureSheaf _) :=
    eq_of_value_eq (hu.trans (value_sectionsIso_inv_structureSheaf hM _).symm)
  obtain ⟨G, rfl⟩ := exists_sectionsIso_inv_app hM _ G
  exact isHomotopyEquivalence_restriction_of_underlyingPullback hM _ _ _ (hinv m hRa hm G)

end ClassicalPrestack

end DerivedGeometry

end
