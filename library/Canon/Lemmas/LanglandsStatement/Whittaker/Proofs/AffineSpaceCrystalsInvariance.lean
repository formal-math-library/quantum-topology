import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.InverseImageSections
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpaceCrystalsPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsCompact

/-!
# De Rham cohomology does not see free coordinates

In characteristic zero the crystals of the inverse images along a projection of affine spaces
are the restrictions of the crystals, and the derived inverse image is bijective on maps out of
the functions.  So pullback of crystals along the projection is bijective on maps out of the
structure sheaf of the de Rham prestack, for every number of forgotten coordinates.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.homBijective_comapSections`;
* `DerivedGeometry.homBijective_underlyingPullback_of_comapSections`;
* `DerivedGeometry.bijective_underlyingPullback_projection`.
-/

noncomputable section

universe w u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open AlgebraicGeometry
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap toSchemeDeRhamPoints
  toSchemeDeRhamPoints_natural)

namespace CategoryTheory.Functor

variable {A B C A' B' : Type*} [Category A] [Category B] [Category C] [Category A'] [Category B']

/-- Bijectivity on maps out of an object passes along a square of equivalences. -/
theorem homBijective_iff_of_square {F : A ⥤ B} {G : A' ⥤ B'} {P : A ⥤ A'} {Q : B ⥤ B'}
    [P.IsEquivalence] [Q.IsEquivalence] (e : F ⋙ Q ≅ P ⋙ G) (x : A) :
    F.homBijective x ↔ G.homBijective (P.obj x) := by
  have key : ∀ y : A, Function.Bijective (F.map : (x ⟶ y) → _) ↔
      Function.Bijective (G.map : (P.obj x ⟶ P.obj y) → _) := fun y => by
    have hP := (FullyFaithful.ofFullyFaithful P).homEquiv (X := x) (Y := y)
    have h : (fun m : x ⟶ y => G.map (P.map m)) = fun m =>
        (e.app x).inv ≫ Q.map (F.map m) ≫ (e.app y).hom := funext fun m =>
      ((Iso.eq_inv_comp (e.app x)).2 (e.hom.naturality m).symm)
    rw [← Function.Bijective.of_comp_iff (G.map)
        (FullyFaithful.ofFullyFaithful P).homEquiv.bijective,
      ← Function.Bijective.of_comp_iff'
        (((FullyFaithful.ofFullyFaithful Q).homEquiv).trans
          (Iso.homCongr (e.app x) (e.app y))).bijective F.map]
    exact iff_of_eq (congrArg _ h.symm)
  refine ⟨fun h y => ?_, fun h y => (key y).2 (h _)⟩
  exact G.map_bijective_of_iso (Iso.refl _) (P.objObjPreimageIso y) ((key _).1 (h _))

/-- Bijectivity on maps out of an object composes. -/
theorem homBijective_comp {F : A ⥤ B} {G : B ⥤ C} {x : A} (hF : F.homBijective x)
    (hG : G.homBijective (F.obj x)) : (F ⋙ G).homBijective x :=
  fun y => (hG _).comp (hF y)

end CategoryTheory.Functor

namespace InfinityCat

variable {X B K K' K₁ K₂ : SSet.{u}} {q : X ⟶ B} {g : K ⊗ NFin.{u} ⟶ B} {g₁ : K₁ ⊗ NFin.{u} ⟶ B}
  {g₂ : K₂ ⊗ NFin.{u} ⟶ B} {g' : K' ⊗ NFin.{u} ⟶ B}

/-- Restrictions of single sections along a commutative square of indices commute. -/
theorem underlyingMap_restrictTo_square (a : K₁ ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁)
    (b : K' ⟶ K₁) (h' : b ▷ NFin.{u} ≫ g₁ = g') (c : K₂ ⟶ K) (h'' : c ▷ NFin.{u} ≫ g = g₂)
    (d : K' ⟶ K₂) (h₃ : d ▷ NFin.{u} ≫ g₂ = g') (e : b ≫ a = d ≫ c) :
    underlyingMap (coCartesianSectionsRestrictTo q a h)
        (coCartesianSectionsRestrictTo_proj a h) ≫
      underlyingMap (coCartesianSectionsRestrictTo q b h')
        (coCartesianSectionsRestrictTo_proj b h') =
    underlyingMap (coCartesianSectionsRestrictTo q c h'')
        (coCartesianSectionsRestrictTo_proj c h'') ≫
      underlyingMap (coCartesianSectionsRestrictTo q d h₃)
        (coCartesianSectionsRestrictTo_proj d h₃) := by
  rw [← cancel_mono (underlying (coCartesianSectionsProj q g')).ι]
  simp only [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc,
    coCartesianSectionsRestrictTo_comp, e]

/-- A strict square of equivalences carries bijectivity in the homotopy categories. -/
theorem homBijective_hoFunctor_iff {F : X ⟶ B} {G : K ⟶ K'} {P : X ⟶ K} {Q : B ⟶ K'}
    (hP : IsEquivalence P) (hQ : IsEquivalence Q) (e : F ≫ Q = P ≫ G) (x : X _⦋0⦌) :
    (hoFunctor.map F).toFunctor.homBijective (SSet.hoObj x) ↔
      (hoFunctor.map G).toFunctor.homBijective (SSet.hoObj (P.app _ x)) := by
  have := isEquivalence_hoFunctor_map hP
  have := isEquivalence_hoFunctor_map hQ
  exact Functor.homBijective_iff_of_square (F := (hoFunctor.map F).toFunctor)
    (G := (hoFunctor.map G).toFunctor) (P := (hoFunctor.map P).toFunctor)
    (Q := (hoFunctor.map Q).toFunctor) (eqToIso (congrArg Cat.Hom.toFunctor
    (((hoFunctor.map_comp F Q).symm.trans (congrArg hoFunctor.map e)).trans
      (hoFunctor.map_comp P G)))) _

end InfinityCat

namespace DerivedGeometry

namespace SmoothCrystals.PointModels

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Module.Flat R S]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
  [Algebra.FiniteType k S] [∀ n, Module.Finite S (PrincipalParts k S n)]
  [∀ n, Module.Projective S (PrincipalParts k S n)]
  [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k R))]
  [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k S))]
  [Limits.PreservesFiniteLimits (inverseImage k R S)]
  [Limits.PreservesFiniteColimits (inverseImage k R S)]

/-- **Restriction of the sections is bijective on maps out of a crystal when the derived inverse
image is.** -/
theorem homBijective_comapSections {Q : PointModels k R} (hQ : Q.IsResolved)
    (hC : CorepresentsEvaluation hQ)
    (hC' : CorepresentsEvaluation (hQ.comap (structureMap k R S)))
    {K : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    (hK : (inverseImage k R S).mapDerivedCategory.homBijective (DerivedCategory.Q.obj K)) :
    (hoFunctor.map (comapSections (S := S) Q)).toFunctor.homBijective
      (SSet.hoObj ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ K))) := by
  let Q' := Q.comap (structureMap k R S)
  have := Q.isStableCategory_sections.quasicategory
  have := Q'.isStableCategory_sections.quasicategory
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} (differentialOperators k R))
    (ComplexShape.up ℤ)
  let W' := HomologicalComplex.quasiIso (ModuleCat.{u} (differentialOperators k S))
    (ComplexShape.up ℤ)
  let G : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      hoFunctor.obj Q.sections := nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory
    ((truncation 2).map (crystalSections hQ))
  let G' : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ ⥤
      hoFunctor.obj Q'.sections := nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory
    ((truncation 2).map (crystalSections (hQ.comap (structureMap k R S))))
  have : G.IsLocalization W :=
    isLocalization_nerveToHo_comp (isLocalizationAt_crystalSections hQ hC)
  have : G'.IsLocalization W' :=
    isLocalization_nerveToHo_comp (isLocalizationAt_crystalSections _ hC')
  let E := Localization.uniq DerivedCategory.Q G W
  let E' := Localization.uniq DerivedCategory.Q G' W'
  let ι : DerivedCategory.Q ⋙ E.functor ≅ G := Localization.compUniqFunctor _ _ W
  let ι' : DerivedCategory.Q ⋙ E'.functor ≅ G' := Localization.compUniqFunctor _ _ W'
  let Ψ := inverseImage k R S
  let c := (hoFunctor.map (comapSections (S := S) Q)).toFunctor
  obtain ⟨i⟩ := nonempty_iso_crystalSections_inverseImage (S := S) hQ
  let L₁ := DerivedCategory.Q ⋙ Ψ.mapDerivedCategory ⋙ E'.functor
  let L₂ := DerivedCategory.Q ⋙ E.functor ⋙ c
  let : Localization.Lifting DerivedCategory.Q W L₁ (Ψ.mapDerivedCategory ⋙ E'.functor) :=
    ⟨Iso.refl _⟩
  let : Localization.Lifting DerivedCategory.Q W L₂ (E.functor ⋙ c) := ⟨Iso.refl _⟩
  let e₁ : L₁ ≅ inverseImageComplexes k R S ⋙ G' :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Ψ.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ι'
  let e₂ : L₂ ≅ G ⋙ c := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ι c
  let e₃ : G ⋙ c ≅ inverseImageComplexes k R S ⋙ G' :=
    eqToIso (congrArg (nerveToHo ⋙ ·) (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (crystalSections hQ) (comapSections (S := S) Q)).symm)) ≪≫ i
  have h := (Functor.homBijective_iff_of_square (Q := E'.functor) (P := E.functor) (G := c)
    (Localization.liftNatIso DerivedCategory.Q W L₁ L₂ _ _ (e₁ ≪≫ e₃.symm ≪≫ e₂.symm)) _).1 hK
  exact c.homBijective.prop_of_iso (ι.app K) h

end SmoothCrystals.PointModels

namespace SmoothCrystals.ClassicalPoint

variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  (φ : R →ₐ[k] S)

/-- The points of finite type of `S`, as such points of `R`. -/
def comapFiniteType :
    (finiteTypePoints k S).FullSubcategory ⥤ (finiteTypePoints k R).FullSubcategory :=
  ObjectProperty.lift _ ((finiteTypePoints k S).ι ⋙ comap φ) fun z => z.property

variable [CharZero k] {X X' : Over (Spec (CommRingCat.of k))} (f : X' ⟶ X)
  {p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X}
  {p' : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S)) ⟶ X'}

omit [CharZero k] in
/-- Points in the reductions are natural in the algebra. -/
theorem toReductionPoint_map
    (h : p' ≫ f = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op ≫ p) :
    toReductionPoint p' ⋙ ReductionPoint.map f = comapFiniteType φ ⋙ toReductionPoint p := by
  refine CategoryTheory.Functor.ext (fun z => ?_) fun z w g => ?_
  · refine congrArg (Functor.elementsMk _ _) ?_
    show ((algSpec (CommRingCat.of k)).map (reduced z.obj).op ≫ p') ≫ f =
      (algSpec (CommRingCat.of k)).map (reduced ((comap φ).obj z.obj)).op ≫ p
    rw [Category.assoc, h, ← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  · refine (CategoryOfElements.π _).map_injective ?_
    refine Eq.symm ?_
    refine ((CategoryOfElements.π _).map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (eqToHom_map (CategoryOfElements.π _) _)
        (((CategoryOfElements.π _).map_comp _ _).trans
          (congrArg (_ ≫ ·) (eqToHom_map (CategoryOfElements.π _) _)))).trans ?_)
    have h₁ : ((comapFiniteType φ ⋙ toReductionPoint p).map g).1 =
        ObjectProperty.homMk (CommAlgCat.ofHom g.hom.toAlgHom) := rfl
    have h₂ : ((toReductionPoint p' ⋙ ReductionPoint.map f).map g).1 =
        ObjectProperty.homMk (CommAlgCat.ofHom g.hom.toAlgHom) := rfl
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (h₁.trans h₂.symm))

/-- The dg points of the points of finite type are natural in the algebra. -/
theorem toSchemeDeRhamPoints_comap
    (h : p' ≫ f = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op ≫ p) :
    (nerveMap (toReductionPoint p') ≫ toSchemeDeRhamPoints X') ≫
        Prestack.dgPointsMap (schemeDeRhamPrestackMap f) =
      nerveMap (comapFiniteType φ) ≫ nerveMap (toReductionPoint p) ≫ toSchemeDeRhamPoints X := by
  rw [Category.assoc, ← toSchemeDeRhamPoints_natural, ← nerveMap_comp_assoc, ← nerveMap_comp_assoc,
    toReductionPoint_map φ f h]

end SmoothCrystals.ClassicalPoint

open SmoothCrystals in
/-- **Pullback along a map of smooth affine schemes is bijective on maps out of the structure
sheaf when restriction of sections is on maps out of the unit.** -/
theorem homBijective_underlyingPullback_of_comapSections {k R S : Type u} [Field k] [CharZero k]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [Algebra.Smooth k R] [Algebra.Smooth k S]
    {X X' : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X)
    (p' : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S)) ⟶ X') [IsIso p] [IsIso p']
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [LocallyOfFiniteType X'.hom]
    [IsSeparated X'.hom] (hT : InfinityCat.IsEquivalence (toAnimated k)) (f : X' ⟶ X)
    (h : p' ≫ f =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (structureMap k R S)).op ≫ p)
    {a : (PointModels.standard k R).sections _⦋0⦌}
    (ha : sectionsAt.value (moduleFamilyProj k)
        ((PointModels.standard k R).pointAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) a =
      (PointModels.standard k R).pointAlgebras ≫ unitSection k)
    (hb : (hoFunctor.map (PointModels.comapSections (S := S)
      (PointModels.standard k R))).toFunctor.homBijective (SSet.hoObj a)) :
    (hoFunctor.map (Prestack.underlyingPullback
        (schemeDeRhamPrestackMap f))).toFunctor.homBijective
      (SSet.hoObj (Prestack.structureSheaf (schemeDeRham X))) := by
  let Q := PointModels.standard k R
  let Q' := PointModels.standard k S
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  let i := nerveMap (finiteTypePoints k R).ι
  let i' := nerveMap (finiteTypePoints k S).ι
  let j := nerveMap (ClassicalPoint.toReductionPoint p) ≫ toSchemeDeRhamPoints X
  let j' := nerveMap (ClassicalPoint.toReductionPoint p') ≫ toSchemeDeRhamPoints X'
  let r := nerveMap (ClassicalPoint.comapFiniteType (structureMap k R S))
  let g := (i ≫ Q.pointAlgebras) ▷ NFin.{u + 1}
  let g' := (i' ≫ Q'.pointAlgebras) ▷ NFin.{u + 1}
  have hi : i ▷ NFin.{u + 1} ≫ Q.pointAlgebras ▷ NFin.{u + 1} = g :=
    (comp_whiskerRight _ _ _).symm
  have hi' : i' ▷ NFin.{u + 1} ≫ Q'.pointAlgebras ▷ NFin.{u + 1} = g' :=
    (comp_whiskerRight _ _ _).symm
  have hj : j ▷ NFin.{u + 1} ≫
      Prestack.dgPoints.algebra (schemeDeRham X) ▷ NFin.{u + 1} = g :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (ClassicalPoint.toSchemeDeRhamPoints_algebra p))
  have hj' : j' ▷ NFin.{u + 1} ≫
      Prestack.dgPoints.algebra (schemeDeRham X') ▷ NFin.{u + 1} = g' :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (ClassicalPoint.toSchemeDeRhamPoints_algebra p'))
  have hr : r ▷ NFin.{u + 1} ≫ g = g' := (comp_whiskerRight _ _ _).symm
  have hc : nerveMap (ClassicalPoint.comap (structureMap k R S)) ▷ NFin.{u + 1} ≫
      Q.pointAlgebras ▷ NFin.{u + 1} = Q'.pointAlgebras ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm
  have hd : Prestack.dgPointsMap (schemeDeRhamPrestackMap f) ▷ NFin.{u + 1} ≫
      Prestack.dgPoints.algebra (schemeDeRham X) ▷ NFin.{u + 1} =
        Prestack.dgPoints.algebra (schemeDeRham X') ▷ NFin.{u + 1} := by
    rw [← comp_whiskerRight, Prestack.dgPointsMap_algebra]
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have Ei := isEquivalence_underlyingMap_restrictTo hq i hi
    (isEquivalence_restrict_finiteTypePoints Q)
  have Ei' := isEquivalence_underlyingMap_restrictTo hq i' hi'
    (isEquivalence_restrict_finiteTypePoints Q')
  have Ej := isEquivalence_underlyingMap_restrictTo hq j hj
    (ClassicalPoint.isEquivalence_restrict_schemeDeRham p hT)
  have Ej' := isEquivalence_underlyingMap_restrictTo hq j' hj'
    (ClassicalPoint.isEquivalence_restrict_schemeDeRham p' hT)
  have e : j ≫ (homVertexEquiv _ _).symm (Prestack.structureSheaf (schemeDeRham X)).1.1.1 =
      i ≫ (homVertexEquiv _ _).symm a.1.1.1 := by
    rw [sectionsAt.homVertexEquiv_symm_val a, ha]
    refine (congrArg (j ≫ ·) ((homVertexEquiv _ _).symm_apply_apply
      (Prestack.dgPoints.algebra (schemeDeRham X) ≫ unitSection k))).trans ?_
    rw [← Category.assoc, ClassicalPoint.toSchemeDeRhamPoints_algebra, Category.assoc]
  refine (homBijective_hoFunctor_iff Ej Ej'
    (underlyingMap_restrictTo_square (q := moduleFamilyProj k) _ hd j' hj' j hj r hr
      (ClassicalPoint.toSchemeDeRhamPoints_comap _ f h)) _).2 ?_
  rw [underlyingMap_restrictTo_app_eq j hj i hi e]
  exact (homBijective_hoFunctor_iff Ei Ei'
    (underlyingMap_restrictTo_square (q := moduleFamilyProj k) _ hc i' hi' i hi r hr rfl) _).1 hb

section

variable {k : Type u} [Field k] [CharZero k]

namespace ReductionPoint

omit [CharZero k] in
/-- Maps of de Rham prestacks of schemes compose. -/
theorem schemeDeRhamPrestackMap_comp {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    schemeDeRhamPrestackMap (f ≫ g) = schemeDeRhamPrestackMap f ≫ schemeDeRhamPrestackMap g := by
  rw [schemeDeRhamPrestackMap, Functor.map_comp]
  rfl

omit [CharZero k] in
/-- The map of de Rham prestacks of an identity is the identity. -/
theorem schemeDeRhamPrestackMap_id (X : Over (Spec (CommRingCat.of k))) :
    schemeDeRhamPrestackMap (𝟙 X) = 𝟙 (schemeDeRham X) := by
  rw [schemeDeRhamPrestackMap, CategoryTheory.Functor.map_id]
  rfl

end ReductionPoint

/-- Pullback along an isomorphism is bijective on maps out of every sheaf. -/
theorem homBijective_underlyingPullback_of_isIso {X X' : Over (Spec (CommRingCat.of k))}
    (f : X' ⟶ X) [IsIso f]
    (x : (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌) :
    (hoFunctor.map (Prestack.underlyingPullback
      (schemeDeRhamPrestackMap f))).toFunctor.homBijective (SSet.hoObj x) := by
  have : IsIso (schemeDeRhamPrestackMap f) :=
    ⟨schemeDeRhamPrestackMap (inv f),
      by rw [← ReductionPoint.schemeDeRhamPrestackMap_comp, IsIso.hom_inv_id,
        ReductionPoint.schemeDeRhamPrestackMap_id],
      by rw [← ReductionPoint.schemeDeRhamPrestackMap_comp, IsIso.inv_hom_id,
        ReductionPoint.schemeDeRhamPrestackMap_id]⟩
  have : IsIso (Prestack.underlyingPullback (schemeDeRhamPrestackMap f)) :=
    ⟨Prestack.underlyingPullback (inv (schemeDeRhamPrestackMap f)),
      by rw [← Prestack.underlyingPullback_comp, IsIso.inv_hom_id, Prestack.underlyingPullback_id],
      by rw [← Prestack.underlyingPullback_comp, IsIso.hom_inv_id, Prestack.underlyingPullback_id]⟩
  let F := hoFunctor.map (Prestack.underlyingPullback (schemeDeRhamPrestackMap f))
  have : F.toFunctor.IsEquivalence := (Cat.equivOfIso (asIso F)).isEquivalence_functor
  exact fun y => (Functor.FullyFaithful.ofFullyFaithful F.toFunctor).homEquiv.bijective

/-- Pullback along a composite is bijective on maps out of the structure sheaf when the
pullbacks along both maps are. -/
theorem homBijective_underlyingPullback_comp {X₀ X₁ X₂ : Over (Spec (CommRingCat.of k))}
    (g : X₂ ⟶ X₁) (f : X₁ ⟶ X₀)
    (hf : (hoFunctor.map (Prestack.underlyingPullback
      (schemeDeRhamPrestackMap f))).toFunctor.homBijective
        (SSet.hoObj (Prestack.structureSheaf (schemeDeRham X₀))))
    (hg : (hoFunctor.map (Prestack.underlyingPullback
      (schemeDeRhamPrestackMap g))).toFunctor.homBijective
        (SSet.hoObj (Prestack.structureSheaf (schemeDeRham X₁)))) :
    (hoFunctor.map (Prestack.underlyingPullback
      (schemeDeRhamPrestackMap (g ≫ f)))).toFunctor.homBijective
        (SSet.hoObj (Prestack.structureSheaf (schemeDeRham X₀))) := by
  rw [ReductionPoint.schemeDeRhamPrestackMap_comp, Prestack.underlyingPullback_comp,
    hoFunctor.map_comp]
  refine Functor.homBijective_comp hf ?_
  show (hoFunctor.map (Prestack.underlyingPullback
    (schemeDeRhamPrestackMap g))).toFunctor.homBijective (SSet.hoObj
      ((Prestack.underlyingPullback (schemeDeRhamPrestackMap f)).app _
        (Prestack.structureSheaf (schemeDeRham X₀))))
  rw [Prestack.underlyingPullback_structureSheaf]
  exact hg

omit [CharZero k] in
/-- The spectrum of a polynomial ring is locally of finite type. -/
theorem locallyOfFiniteType_algSpec_mvPolynomial (n : ℕ) :
    LocallyOfFiniteType
      ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (show (algebraMap k (MvPolynomial (Fin n) k)).FiniteType from
      RingHom.finiteType_algebraMap.2 inferInstance)

omit [CharZero k] in
/-- The spectrum of a polynomial ring is separated. -/
theorem isSeparated_algSpec_mvPolynomial (n : ℕ) :
    IsSeparated
      ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))).hom := by
  show IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))
  infer_instance

open SmoothCrystals

attribute [local instance] functionsModule

/-- On affine space the crystals corepresent evaluation. -/
theorem corepresentsEvaluation_polynomial (n : ℕ)
    [∀ m, Module.Finite (MvPolynomial (Fin n) k) (PrincipalParts k (MvPolynomial (Fin n) k) m)]
    [∀ m, Module.Projective (MvPolynomial (Fin n) k)
      (PrincipalParts k (MvPolynomial (Fin n) k) m)]
    {Q : PointModels k (MvPolynomial (Fin n) k)} (hQ : Q.IsResolved) :
    PointModels.CorepresentsEvaluation hQ := by
  let ρ := MvPolynomial.renameEquiv k (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n)
  let := ρ.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) (MvPolynomial (Fin n) k) :=
    IsScalarTower.of_algebraMap_eq fun r => (ρ.commutes r).symm
  let e : MvPolynomial (ULift.{u} (Fin n)) k ≃ₐ[MvPolynomial (ULift.{u} (Fin n)) k]
      MvPolynomial (Fin n) k := AlgEquiv.ofBijective (Algebra.ofId _ _) ρ.bijective
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) (MvPolynomial (Fin n) k) :=
    Algebra.FormallyEtale.of_equiv e
  exact PointModels.corepresentsEvaluation (σ := ULift.{u} (Fin n)) hQ

attribute [local instance] projectionAlgebra isScalarTower_projectionAlgebra

/-- **Pullback along the projection forgetting one coordinate is bijective on maps out of the
structure sheaf.** -/
theorem homBijective_underlyingPullback_succ {n : ℕ} {X X' : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ⟶ X)
    (p' : (algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k (MvPolynomial (Fin (n + 1)) k))) ⟶ X') [IsIso p] [IsIso p']
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [LocallyOfFiniteType X'.hom]
    [IsSeparated X'.hom] (hT : InfinityCat.IsEquivalence (toAnimated k)) (f : X' ⟶ X)
    (h : p' ≫ f = (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (MvPolynomial.rename (R := k) (Fin.succ (n := n)))).op ≫ p) :
    (hoFunctor.map (Prestack.underlyingPullback
      (schemeDeRhamPrestackMap f))).toFunctor.homBijective
        (SSet.hoObj (Prestack.structureSheaf (schemeDeRham X))) := by
  let R := MvPolynomial (Fin n) k
  let S := MvPolynomial (Fin (n + 1)) k
  have : Algebra.Smooth k R := {}
  have : Algebra.Smooth k S := {}
  have : Module.Flat R S := AffineDModule.flat_projection
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S)
  let := HasDerivedCategory.standard (ModuleCat.{u} (differentialOperators k R))
  let := HasDerivedCategory.standard (ModuleCat.{u} (differentialOperators k S))
  let Q := PointModels.standard k R
  have hQ := PointModels.isResolved_standard k R
  have := Q.isStableCategory_sections.quasicategory
  obtain ⟨a, ha⟩ := Q.exists_unitSectionVertex
  obtain ⟨i⟩ := PointModels.nonempty_iso_crystalSections_functionsComplex hQ ha
  have h' : p' ≫ f = (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (structureMap k R S)).op ≫ p :=
    h.trans (congrArg (fun φ => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op ≫ p)
      (MvPolynomial.algHom_ext fun j =>
        (MvPolynomial.rename_X _ j).trans (MvPolynomial.aeval_X (R := k)
          (AffineDModule.projection (k := k) (n := n)) j).symm))
  refine homBijective_underlyingPullback_of_comapSections p p' hT f h' ha ?_
  exact ((hoFunctor.map (PointModels.comapSections (S := S) Q)).toFunctor.homBijective).prop_of_iso
    i.symm (PointModels.homBijective_comapSections hQ (corepresentsEvaluation_polynomial n hQ)
      (corepresentsEvaluation_polynomial (n + 1) (hQ.comap (structureMap k R S)))
      homBijective_inverseImage_projection)

omit [CharZero k] in
/-- An injection of finite sets is a permutation after adding constants. -/
theorem exists_perm_addNat {n m : ℕ} {ι : Fin n → Fin (n + m)} (hι : Function.Injective ι) :
    ∃ σ : Equiv.Perm (Fin (n + m)), ∀ i, σ (Fin.addNat i m) = ι i := by
  classical
  have ha : Function.Injective fun i : Fin n => Fin.addNat i m := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  refine ⟨((Equiv.ofInjective _ ha).symm.trans (Equiv.ofInjective ι hι)).extendSubtype,
    fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩, Equiv.trans_apply,
    show (⟨Fin.addNat i m, ⟨i, rfl⟩⟩ : Set.range fun j : Fin n => Fin.addNat j m) =
      Equiv.ofInjective _ ha i from rfl, Equiv.symm_apply_apply]
  rfl

/-- Pullback along the projection forgetting the first coordinates. -/
theorem homBijective_underlyingPullback_addNat {n : ℕ} (m : ℕ)
    {X X' : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ⟶ X)
    (p' : (algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k (MvPolynomial (Fin (n + m)) k))) ⟶ X') [IsIso p] [IsIso p']
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [LocallyOfFiniteType X'.hom]
    [IsSeparated X'.hom] (hT : InfinityCat.IsEquivalence (toAnimated k)) (f : X' ⟶ X)
    (h : p' ≫ f = (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (MvPolynomial.rename (R := k) fun i : Fin n => Fin.addNat i m)).op ≫ p) :
    (hoFunctor.map (Prestack.underlyingPullback
      (schemeDeRhamPrestackMap f))).toFunctor.homBijective
        (SSet.hoObj (Prestack.structureSheaf (schemeDeRham X))) := by
  induction m generalizing X' with
  | zero =>
    have e : CommAlgCat.ofHom (MvPolynomial.rename (R := k) fun i : Fin n => Fin.addNat i 0) =
        𝟙 (CommAlgCat.of k (MvPolynomial (Fin n) k)) :=
      congrArg CommAlgCat.ofHom (MvPolynomial.algHom_ext fun i => MvPolynomial.rename_X _ i)
    rw [e, op_id] at h
    replace h : p' ≫ f = p := h.trans ((congrArg (· ≫ p)
      ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp p))
    have : IsIso (p' ≫ f) := h ▸ ‹IsIso p›
    have := IsIso.of_isIso_comp_left p' f
    exact homBijective_underlyingPullback_of_isIso f _
  | succ m ih =>
    let Y := (algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k (MvPolynomial (Fin (n + m)) k)))
    have : LocallyOfFiniteType Y.hom := locallyOfFiniteType_algSpec_mvPolynomial (n + m)
    have : IsSeparated Y.hom := isSeparated_algSpec_mvPolynomial (n + m)
    let g : X' ⟶ Y := inv p' ≫ (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (MvPolynomial.rename (R := k) (Fin.succ (n := n + m)))).op
    let f₀ : Y ⟶ X := (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (MvPolynomial.rename (R := k) fun i : Fin n => Fin.addNat i m)).op ≫ p
    have e : f = g ≫ f₀ := by
      rw [← cancel_epi p', h]
      simp only [g, f₀, Category.assoc, IsIso.hom_inv_id_assoc]
      rw [← Functor.map_comp_assoc, ← op_comp, ← CommAlgCat.ofHom_comp]
      exact congrArg (fun φ => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op ≫ p)
        (MvPolynomial.algHom_ext fun i => by
          rw [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.rename_X,
            MvPolynomial.rename_X]
          rfl)
    rw [e]
    exact homBijective_underlyingPullback_comp g f₀
      (ih (𝟙 Y) f₀ (Category.id_comp _))
      (homBijective_underlyingPullback_succ (𝟙 Y) p' hT g
        ((IsIso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm))

/-- **Pullback along a projection of affine spaces is bijective on maps out of the structure sheaf
of the de Rham prestack.** -/
theorem bijective_underlyingPullback_projection {n N : ℕ} {ι : Fin n → Fin N}
    (hι : Function.Injective ι) {X X' : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ⟶ X)
    (p' : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin N) k))) ⟶ X')
    [IsIso p] [IsIso p'] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType X'.hom] [IsSeparated X'.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (f : X' ⟶ X)
    (h : p' ≫ f = (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (MvPolynomial.rename (R := k) ι)).op ≫ p)
    (G : hoFunctor.obj (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1})) :
    Function.Bijective ((hoFunctor.map (Prestack.underlyingPullback
      (schemeDeRhamPrestackMap f))).toFunctor.map :
        (SSet.hoObj (Prestack.structureSheaf (schemeDeRham X)) ⟶ G) → _) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = n + m := Nat.exists_eq_add_of_le (by
    simpa using Fintype.card_le_of_injective ι hι)
  obtain ⟨σ, hσ⟩ := exists_perm_addNat hι
  let e := MvPolynomial.renameEquiv k σ
  let q := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom e.symm.toAlgHom).op
  have : IsIso (CommAlgCat.ofHom e.symm.toAlgHom) :=
    (CommAlgCat.isoMk e.symm).isIso_hom
  refine homBijective_underlyingPullback_addNat m p (q ≫ p') hT f ?_ G
  rw [Category.assoc, h, ← Category.assoc, ← Functor.map_comp, ← op_comp,
    ← CommAlgCat.ofHom_comp]
  refine congrArg (fun φ => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op ≫ p)
    (MvPolynomial.algHom_ext fun i => ?_)
  show e.symm (MvPolynomial.rename ι (MvPolynomial.X i)) =
    MvPolynomial.rename (fun j : Fin n => Fin.addNat j m) (MvPolynomial.X i)
  rw [MvPolynomial.rename_X, MvPolynomial.rename_X, AlgEquiv.symm_apply_eq, ← hσ i]
  exact (MvPolynomial.rename_X σ _).symm

end

end DerivedGeometry

end
