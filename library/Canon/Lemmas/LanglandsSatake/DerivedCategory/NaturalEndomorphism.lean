import Canon.Lemmas.LanglandsSatake.Convolution.CompositeOfParts

/-!
# Natural endomorphisms of the identity on derived categories

A natural endomorphism of the identity of an abelian category, applied termwise, gives one of the
derived category, which is the given one on cohomology and commutes with the exact functors that
the given ones commute with. So a right adjoint of an exact functor takes an object fixed by an
endomorphism to one whose cohomology is fixed by the corresponding endomorphism.

## Main definitions

* `LanglandsSatake.derivedEndomorphism`

## Main results

* `LanglandsSatake.homologyFunctor_map_derivedEndomorphism`
* `LanglandsSatake.mapDerivedCategory_map_derivedEndomorphism`
* `LanglandsSatake.app_homology_rightAdjoint_eq_id`
-/

noncomputable section

open CategoryTheory Limits DerivedCategory

universe w w' v v' u u'

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A natural endomorphism applied termwise to complexes. -/
def complexEndomorphism (ε : 𝟭 A ⟶ 𝟭 A) :
    𝟭 (CochainComplex A ℤ) ⟶ 𝟭 (CochainComplex A ℤ) where
  app K := { f := fun i => ε.app (K.X i), comm' := fun _ _ _ => (ε.naturality _).symm }
  naturality _ _ g := HomologicalComplex.hom_ext _ _ fun i => ε.naturality (g.f i)

/-- On cohomology the termwise endomorphism is the given one. -/
theorem homologyMap_complexEndomorphism (ε : 𝟭 A ⟶ 𝟭 A) (K : CochainComplex A ℤ) (i : ℤ) :
    HomologicalComplex.homologyMap ((complexEndomorphism ε).app K) i = ε.app (K.homology i) := by
  have h : HomologicalComplex.cyclesMap ((complexEndomorphism ε).app K) i = ε.app (K.cycles i) :=
    (cancel_mono (K.iCycles i)).1
      ((HomologicalComplex.cyclesMap_i ((complexEndomorphism ε).app K) i).trans
        (ε.naturality (K.iCycles i)))
  have hπ : K.homologyπ i ≫ ε.app (K.homology i) = ε.app (K.cycles i) ≫ K.homologyπ i :=
    ε.naturality (K.homologyπ i)
  refine (cancel_epi (K.homologyπ i)).1 ?_
  exact (HomologicalComplex.homologyπ_naturality ((complexEndomorphism ε).app K) i).trans
    ((congrArg (· ≫ K.homologyπ i) h).trans hπ.symm)

variable [HasDerivedCategory.{w} A]

/-- The endomorphism of the derived category given by a natural endomorphism. -/
def derivedEndomorphism (ε : 𝟭 A ⟶ 𝟭 A) : 𝟭 (DerivedCategory A) ⟶ 𝟭 (DerivedCategory A) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) Q Q (𝟭 _) (𝟭 _)
    (Functor.whiskerRight (complexEndomorphism ε) Q)

/-- The endomorphism on the class of a complex. -/
theorem derivedEndomorphism_app_Q (ε : 𝟭 A ⟶ 𝟭 A) (K : CochainComplex A ℤ) :
    (derivedEndomorphism ε).app (Q.obj K) = Q.map ((complexEndomorphism ε).app K) := by
  simp [derivedEndomorphism, Localization.liftNatTrans_app, Localization.Lifting.iso]

/-- The endomorphism fixes a module in degree zero that the given one fixes. -/
theorem derivedEndomorphism_app_single (ε : 𝟭 A ⟶ 𝟭 A) {M : A} (hM : ε.app M = 𝟙 M) :
    (derivedEndomorphism ε).app ((singleFunctor A 0).obj M) = 𝟙 _ := by
  let e := (singleFunctorIsoCompQ A 0).app M
  have h : (complexEndomorphism ε).app
      ((CochainComplex.singleFunctor A 0).obj M) = 𝟙 _ := by
    refine HomologicalComplex.to_single_hom_ext ?_
    refine (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom).1 ?_
    refine (ε.naturality
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom).symm.trans ?_
    rw [hM]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h' : (derivedEndomorphism ε).app (Q.obj ((CochainComplex.singleFunctor A 0).obj M)) = 𝟙 _ :=
    (derivedEndomorphism_app_Q ε _).trans ((congrArg Q.map h).trans (Q.map_id _))
  refine (cancel_mono e.hom).1 ?_
  exact ((derivedEndomorphism ε).naturality e.hom).symm.trans
    ((congrArg (e.hom ≫ ·) h').trans ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **On cohomology the endomorphism is the given one.** -/
theorem homologyFunctor_map_derivedEndomorphism (ε : 𝟭 A ⟶ 𝟭 A) (X : DerivedCategory A) (i : ℤ) :
    (homologyFunctor A i).map ((derivedEndomorphism ε).app X) =
      ε.app ((homologyFunctor A i).obj X) := by
  let e := Q.objObjPreimageIso X
  let K := Q.objPreimage X
  have key : (homologyFunctor A i).map ((derivedEndomorphism ε).app (Q.obj K)) =
      ε.app ((homologyFunctor A i).obj (Q.obj K)) := by
    rw [derivedEndomorphism_app_Q, ← cancel_mono ((homologyFunctorFactors A i).hom.app K)]
    refine ((homologyFunctorFactors A i).hom.naturality ((complexEndomorphism ε).app K)).trans ?_
    refine (congrArg (_ ≫ ·) (homologyMap_complexEndomorphism ε K i)).trans ?_
    exact ε.naturality ((homologyFunctorFactors A i).hom.app K)
  rw [← cancel_epi ((homologyFunctor A i).map e.hom)]
  refine ((homologyFunctor A i).map_comp _ _).symm.trans ?_
  refine (congrArg (homologyFunctor A i).map ((derivedEndomorphism ε).naturality e.hom)).trans ?_
  refine ((homologyFunctor A i).map_comp _ _).trans ?_
  rw [key]
  exact (ε.naturality ((homologyFunctor A i).map e.hom)).symm

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B] (F : A ⥤ B)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {ε : 𝟭 A ⟶ 𝟭 A}
  {ε' : 𝟭 B ⟶ 𝟭 B} (h : ∀ M, F.map (ε.app M) = ε'.app (F.obj M))

include h

/-- The endomorphisms commute with an exact functor when the given ones do. -/
theorem mapDerivedCategory_map_derivedEndomorphism (X : DerivedCategory A) :
    F.mapDerivedCategory.map ((derivedEndomorphism ε).app X) =
      (derivedEndomorphism ε').app (F.mapDerivedCategory.obj X) := by
  let e := Q.objObjPreimageIso X
  let K := Q.objPreimage X
  have key : F.mapDerivedCategory.map ((derivedEndomorphism ε).app (Q.obj K)) =
      (derivedEndomorphism ε').app (F.mapDerivedCategory.obj (Q.obj K)) := by
    have hK : (F.mapHomologicalComplex (ComplexShape.up ℤ)).map ((complexEndomorphism ε).app K) =
        (complexEndomorphism ε').app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
      HomologicalComplex.hom_ext _ _ fun i => h (K.X i)
    rw [derivedEndomorphism_app_Q, ← cancel_mono (F.mapDerivedCategoryFactors.hom.app K)]
    refine (F.mapDerivedCategoryFactors.hom.naturality ((complexEndomorphism ε).app K)).trans ?_
    refine (congrArg (fun φ => _ ≫ Q.map φ) hK).trans ?_
    rw [← derivedEndomorphism_app_Q]
    exact (derivedEndomorphism ε').naturality (F.mapDerivedCategoryFactors.hom.app K)
  rw [← cancel_epi (F.mapDerivedCategory.map e.hom)]
  refine (F.mapDerivedCategory.map_comp _ _).symm.trans ?_
  refine (congrArg F.mapDerivedCategory.map ((derivedEndomorphism ε).naturality e.hom)).trans ?_
  refine (F.mapDerivedCategory.map_comp _ _).trans ?_
  rw [key]
  exact ((derivedEndomorphism ε').naturality (F.mapDerivedCategory.map e.hom)).symm

/-- **The cohomology of the right adjoint at a fixed module is fixed.** -/
theorem app_homology_rightAdjoint_eq_id {R : DerivedCategory B ⥤ DerivedCategory A}
    (adj : F.mapDerivedCategory ⊣ R) {N : B} (hN : ε'.app N = 𝟙 N) (i : ℤ) :
    ε.app ((homologyFunctor A i).obj (R.obj ((singleFunctor B 0).obj N))) = 𝟙 _ := by
  rw [← homologyFunctor_map_derivedEndomorphism, ← map_endomorphism_of_commutes adj
    (derivedEndomorphism ε) (derivedEndomorphism ε')
    (mapDerivedCategory_map_derivedEndomorphism F h), derivedEndomorphism_app_single ε' hN,
    R.map_id]
  exact (homologyFunctor A i).map_id _

end LanglandsSatake

end
