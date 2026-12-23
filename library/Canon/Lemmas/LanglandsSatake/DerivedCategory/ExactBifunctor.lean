import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Exact functors of two variables on derived categories

A family of exact functors, natural in a parameter, induces a family of functors of derived
categories natural in the parameter, and these commute with cohomology naturally in both
variables: the exterior product with a fixed module is the example.

## Main definitions

* `LanglandsSatake.derivedBifunctor`
* `LanglandsSatake.derivedBifunctorHomologyIso`

## Main results

* `LanglandsSatake.isZero_of_isZero_homology`
-/

noncomputable section

universe w w' v v' v₀ u u' u₀

open CategoryTheory Limits DerivedCategory

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]

/-- An object of the derived category whose cohomology vanishes is zero. -/
theorem isZero_of_isZero_homology {K : DerivedCategory A}
    (h : ∀ i, IsZero ((homologyFunctor A i).obj K)) : IsZero K := by
  have : IsIso (0 : K ⟶ K) :=
    (DerivedCategory.isIso_iff A _).2 fun i => ⟨0, (h i).eq_of_src _ _, (h i).eq_of_src _ _⟩
  exact (IsZero.iff_id_eq_zero K).2 (by rw [← IsIso.hom_inv_id (0 : K ⟶ K), zero_comp])

variable {C : Type u₀} [Category.{v₀} C] (E : C ⥤ A ⥤ B) [∀ c, (E.obj c).Additive]
  [∀ c, PreservesFiniteLimits (E.obj c)] [∀ c, PreservesFiniteColimits (E.obj c)]

/-- A family of exact functors on derived categories. -/
def derivedBifunctor : C ⥤ DerivedCategory A ⥤ DerivedCategory B where
  obj c := (E.obj c).mapDerivedCategory
  map f := NatTrans.mapDerived (E.map f)
  map_id c := Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    fun K => by
      rw [NatTrans.mapDerived_app, E.map_id, NatTrans.mapHomologicalComplex_id]
      simp
  map_comp f g := Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    fun K => by
      rw [NatTrans.comp_app, NatTrans.mapDerived_app, NatTrans.mapDerived_app,
        NatTrans.mapDerived_app, E.map_comp, NatTrans.mapHomologicalComplex_comp]
      simp

/-- A natural transformation of exact functors commutes with their compatibility with
cohomology. -/
theorem mapDerivedHomologyIso_hom_naturality {c d : C} (f : c ⟶ d) (n : ℤ)
    (K : DerivedCategory A) :
    (homologyFunctor B n).map (((derivedBifunctor E).map f).app K) ≫
        ((E.obj d).mapDerivedHomologyIso n).hom.app K =
      ((E.obj c).mapDerivedHomologyIso n).hom.app K ≫
        (E.map f).app ((homologyFunctor A n).obj K) := by
  let α : (E.obj c).mapDerivedCategory ⋙ homologyFunctor B n ⟶
      (E.obj d).mapDerivedCategory ⋙ homologyFunctor B n :=
    Functor.whiskerRight (NatTrans.mapDerived (E.map f)) _
  suffices α ≫ ((E.obj d).mapDerivedHomologyIso n).hom =
      ((E.obj c).mapDerivedHomologyIso n).hom ≫
        Functor.whiskerLeft (homologyFunctor A n) (E.map f) from congr_app this K
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun L => ?_
  simp only [α, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatTrans.mapDerived_app, Functor.mapDerivedHomologyIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Localization.Lifting.iso, Functor.map_comp, Iso.refl_hom,
    Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    Functor.associator_hom_app, Functor.associator_inv_app]
  rw [← (homologyFunctor B n).map_comp_assoc ((E.obj d).mapDerivedCategoryFactors.inv.app L),
    Iso.inv_hom_id_app]
  simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [(homologyFunctorFactors B n).hom.naturality_assoc]
  rw [(E.map f).naturality]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  change ShortComplex.homologyMap ((L.sc n).mapNatTrans (E.map f)) ≫
      ((L.sc n).mapHomologyIso (E.obj d)).hom =
    ((L.sc n).mapHomologyIso (E.obj c)).hom ≫ (E.map f).app (L.sc n).homology
  rw [NatTrans.app_homology, Iso.hom_inv_id_assoc]

/-- The derived family commutes with cohomology, naturally in both variables. -/
def derivedBifunctorHomologyIso (n : ℤ) :
    Functor.uncurry.obj (derivedBifunctor E) ⋙ homologyFunctor B n ≅
      (𝟭 C).prod (homologyFunctor A n) ⋙ Functor.uncurry.obj E :=
  NatIso.ofComponents (fun j => ((E.obj j.1).mapDerivedHomologyIso n).app j.2) fun {i j} φ => by
    obtain ⟨f, g⟩ := φ
    simp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.map_comp, Iso.app_hom,
      Functor.prod_map, Functor.id_map]
    have hg := ((E.obj j.1).mapDerivedHomologyIso n).hom.naturality g
    simp only [Functor.comp_map] at hg
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (mapDerivedHomologyIso_hom_naturality E f n i.2)).trans (Category.assoc _ _ _))))

end LanglandsSatake

end
