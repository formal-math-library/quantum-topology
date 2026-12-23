import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Center.Basic

/-!
# Images of injective resolutions

The image of an injective resolution of an object `M` under an exact functor `T` is isomorphic to
`T.obj M` in the derived category. The isomorphism commutes with the endomorphisms that come from
endomorphisms of the identity functor, for example with multiplication by scalars.

## Main definitions

* `imageResolution`: the image of an injective resolution, as a complex bounded below.

## Main results

* `exists_iso_imageResolution`: the isomorphism in the derived category.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] [Abelian C] (a : CatCenter C)

/-- An endomorphism of the identity functor acts on complexes. -/
def complexEnd (K : CochainComplex C ℤ) : K ⟶ K where
  f n := a.app (K.X n)
  comm' _ _ _ := (a.naturality _).symm

/-- The action on complexes is natural. -/
theorem complexEnd_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    φ ≫ complexEnd a L = complexEnd a K ≫ φ := by
  ext n
  exact a.naturality (φ.f n)

/-- The action on complexes extends the action on objects. -/
theorem singleFunctor_map_app (M : C) : (CochainComplex.singleFunctor C 0).map (a.app M) =
    complexEnd a ((CochainComplex.singleFunctor C 0).obj M) := by
  ext n
  by_cases hn : n = 0
  · subst hn
    exact (HomologicalComplex.single_map_f_self (.up ℤ) 0 (a.app M)).trans
      ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
        (a.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom)))
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn).eq_of_src _ _

variable {D : Type*} [Category* D] [Abelian D] (T : C ⥤ D) [T.Additive] {M : C}
  (R : InjectiveResolution M)

/-- The image of an injective resolution under a functor. -/
def imageResolution : CochainComplex.Plus D :=
  ⟨(T.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex, 0, inferInstance⟩

/-- An endomorphism of the identity functor acts on the image of a resolution. -/
def imageResolutionEnd : imageResolution T R ⟶ imageResolution T R :=
  ObjectProperty.homMk ((T.mapHomologicalComplex (.up ℤ)).map (complexEnd a R.cochainComplex))

/-- The image of an object under an exact functor is isomorphic to the image of a resolution in the
derived category, and the isomorphism commutes with endomorphisms of the identity functor. -/
theorem exists_iso_imageResolution [T.PreservesHomology] [HasDerivedCategory D] :
    ∃ e : (Plus.singleFunctor D 0).obj (T.obj M) ≅ Plus.Q.obj (imageResolution T R),
      e.hom ≫ Plus.Q.map (imageResolutionEnd a T R) =
        (Plus.singleFunctor D 0).map (T.map (a.app M)) ≫ e.hom := by
  let S := T.mapHomologicalComplex (.up ℤ)
  let s := HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0
  let ψ : S.obj ((HomologicalComplex.single C (.up ℤ) 0).obj M) ⟶ S.obj R.cochainComplex :=
    S.map R.ι'
  have h₁ : QuasiIso ψ := inferInstanceAs (QuasiIso ((T.mapHomologicalComplex (.up ℤ)).map R.ι'))
  have h₂ : ψ ≫ S.map (complexEnd a R.cochainComplex) =
      S.map ((HomologicalComplex.single C (.up ℤ) 0).map (a.app M)) ≫ ψ := by
    refine (S.map_comp _ _).symm.trans (Eq.trans ?_ (S.map_comp _ _))
    exact congrArg S.map ((complexEnd_naturality a R.ι').trans
      (congrArg (· ≫ R.ι') (singleFunctor_map_app a M).symm))
  let φ : (CochainComplex.singleFunctor D 0).obj (T.obj M) ⟶ (imageResolution T R).obj :=
    s.inv.app M ≫ ψ
  have h₃ : QuasiIso φ := quasiIso_comp (s.inv.app M) ψ
  have h₄ : φ ≫ (imageResolutionEnd a T R).hom =
      (CochainComplex.singleFunctor D 0).map (T.map (a.app M)) ≫ φ :=
    (Category.assoc _ _ _).trans ((congrArg (s.inv.app M ≫ ·) h₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) (s.inv.naturality (a.app M)).symm).trans
        (Category.assoc _ _ _))))
  have : IsIso (Q.map φ) := (isIso_Q_map_iff_quasiIso D φ).2 h₃
  let e : Q.obj ((CochainComplex.singleFunctor D 0).obj (T.obj M)) ≅
      Qh.obj ((HomotopyCategory.quotient D _).obj (imageResolution T R).obj) :=
    asIso (Q.map φ) ≪≫ (quotientCompQhIso D).symm.app _
  have he : e.hom ≫ Qh.map ((HomotopyCategory.quotient D _).map (imageResolutionEnd a T R).hom) =
      Q.map ((CochainComplex.singleFunctor D 0).map (T.map (a.app M))) ≫ e.hom := by
    change (Q.map φ ≫ (quotientCompQhIso D).inv.app _) ≫ _ =
      _ ≫ Q.map φ ≫ (quotientCompQhIso D).inv.app _
    rw [Category.assoc, ← Q.map_comp_assoc, ← h₄, Q.map_comp_assoc]
    exact congrArg (Q.map φ ≫ ·) ((quotientCompQhIso D).inv.naturality _).symm
  let e' : Plus.ι.obj ((Plus.singleFunctor D 0).obj (T.obj M)) ≅
    Plus.ι.obj (Plus.Q.obj (imageResolution T R)) := e
  refine ⟨Plus.ι.preimageIso e', Plus.ι.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
  exact he

end ComparisonTheorems.GeometricCanonicalBasis
