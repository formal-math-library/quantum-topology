import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionsBaseChange
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Canon.Lemmas.LanglandsTheory.Spherical.ConstantEdge
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Proofs.CrystalPointsLocalisation

/-!
# Crystals on a scheme as complexes of D-modules

Restriction to the points of finite type and the crystals of complexes at these points present
the crystals on a smooth separated scheme of finite type, on the de Rham prestack of its functor
of points, as the localisation of K-flat complexes of quasi-coherent D-modules, with values read
from the modules of the complexes at the points.

## Main results

* `InfinityCat.sectionFamily_fibreMap_restrict`, `InfinityCat.sectionFamily_app_zero`: values of
  restricted sections.
* `LanglandsTheory.CrystalPoint.exists_crystalLocalization`: the localisation with its values.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.MarkedPair AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)

noncomputable section

namespace InfinityCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S T C K : SSet.{u}} {q : X ⟶ S}

/-- The sections of a restriction have the restricted family. -/
theorem sectionFamily_fibreMap_restrict (g : K ⊗ T ⟶ S) (a : C ⟶ K) (t : T _⦋0⦌) :
    C ◁ fibreMap (coCartesianSectionsRestrict q g a) (coCartesianSectionsRestrict_proj q g a) t ≫
      MarkedPair.sectionFamily q (a ▷ T ≫ g) t = a ▷ _ ≫ MarkedPair.sectionFamily q g t := by
  let F := coCartesianSectionsRestrict q g a
  have hF : F ≫ coCartesianSectionsProj q (a ▷ T ≫ g) = coCartesianSectionsProj q g :=
    coCartesianSectionsRestrict_proj q g a
  have e : F ≫ (coCartesianSections q (a ▷ T ≫ g)).ι =
      (coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T :=
    Subcomplex.lift_ι _ _
  have e' : fibreMap F hF t ≫ (fibre (coCartesianSectionsProj q (a ▷ T ≫ g)) t).ι =
      (fibre (coCartesianSectionsProj q g) t).ι ≫ F :=
    Subcomplex.lift_ι _ _
  rw [MarkedPair.sectionFamily, MarkedPair.sectionFamily,
    ← MonoidalClosed.uncurry_natural_left, reassoc_of% e', reassoc_of% e, whiskerRight_fst,
    ← Category.assoc _ (fst _ T), ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, whisker_exchange_assoc, MonoidalClosed.uncurry_eq]

/-- The family of the sections at a vertex gives their values. -/
theorem sectionFamily_app_zero (g : K ⊗ T ⟶ S) (t : T _⦋0⦌) (y : K _⦋0⦌)
    (F : (MarkedPair.sectionsAt q g t : SSet.{u}) _⦋0⦌) :
    (MarkedPair.sectionFamily q g t).app (op ⦋0⦌) (y, F) =
      (coCartesianSectionsEval q g y).app _ F.1 := by
  rw [MarkedPair.sectionFamily, MonoidalClosed.uncurry_natural_left, coCartesianSectionsEval]
  exact congrArg (fun w => (MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app
    (op ⦋0⦌) (w, F.1)) (const_app_zero y F.1).symm

/-- An equation of maps out of products, at a pair of vertices. -/
theorem app_zero_of_whisker {A B C K Y : SSet.{u}} {φ : A ⟶ B} {a : C ⟶ K} {f : C ⊗ B ⟶ Y}
    {f' : K ⊗ A ⟶ Y} (h : C ◁ φ ≫ f = a ▷ A ≫ f') (y : C _⦋0⦌) (x : A _⦋0⦌) :
    f.app (op ⦋0⦌) (y, φ.app _ x) = f'.app (op ⦋0⦌) (a.app _ y, x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) ((y, x) : C _⦋0⦌ × A _⦋0⦌)

/-- The value of a restricted section is the value at the image. -/
theorem sectionFamily_fibreMap_restrict_app_zero (g : K ⊗ T ⟶ S) (a : C ⟶ K) (t : T _⦋0⦌)
    (y : C _⦋0⦌) (F : (MarkedPair.sectionsAt q g t : SSet.{u}) _⦋0⦌) :
    (MarkedPair.sectionFamily q (a ▷ T ≫ g) t).app (op ⦋0⦌) (y,
        (fibreMap (coCartesianSectionsRestrict q g a)
          (coCartesianSectionsRestrict_proj q g a) t).app _ F) =
      (coCartesianSectionsEval q g (a.app _ y)).app _ F.1 :=
  (app_zero_of_whisker (sectionFamily_fibreMap_restrict (q := q) g a t) y F).trans
    (sectionFamily_app_zero g t (a.app _ y) F)

end InfinityCat

namespace LanglandsTheory.CrystalPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k]

/-- The points of finite type lie over their resolved algebras. -/
theorem finiteTypePoints_algebra (X : Over (Spec (CommRingCat.of k))) :
    finiteTypePoints X ≫ Prestack.dgPoints.algebra (schemePrestack X).deRham =
      nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k :=
  (Category.assoc _ _ _).trans (congrArg (nerveMap (ofReductionPoint X) ≫ ·)
    ((Prestack.isPullback_dgPoints (schemePrestack X).deRham).lift_snd _ _ (toDeRham_proj _)))

omit [CharZero k] in
/-- The schemes in question are smooth. -/
theorem smooth_of_fullSubcategory (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    Smooth X.obj.hom :=
  X.property.1

omit [CharZero k] in
/-- The schemes in question are separated. -/
theorem isSeparated_of_fullSubcategory (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    IsSeparated X.obj.hom :=
  X.property.2.1

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable (X : (smoothSeparatedFiniteType k).FullSubcategory)

/-- **Complexes of D-modules localise to crystals.**  A K-flat complex whose module at a point of
finite type has no homology in a degree gives a crystal whose value there has none. -/
theorem exists_crystalLocalization (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ L : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
        (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}),
      IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) L ∧
      ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
        (∀ a, ((tupleOf ((SatakeTheory.SmoothCrystalsLight.ReductionPoint.crystalFamily X).app
            (op ⦋0⦌) (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n) →
          ∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
              (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n := by
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hM.1
  let v : nerve (ReductionPoint X.obj) ⟶ DGAlgebra k :=
    nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k
  let g := Prestack.dgPoints.algebra (schemePrestack X.obj).deRham ▷ NFin.{u + 1}
  let g' : nerve (ReductionPoint X.obj) ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
    finiteTypePoints X.obj ▷ NFin.{u + 1} ≫ g
  have hg' : g' = v ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (finiteTypePoints_algebra X.obj))
  let t : NFin.{u + 1} _⦋0⦌ := NFin.pt.{u + 1} 1
  have hb : baseAt g' t = CartesianMonoidalCategory.lift v (SSet.const t) := by
    rw [hg', baseAt, lift_whiskerRight, Category.id_comp]
  obtain ⟨φ, hφ, hφf⟩ := exists_isIso_sectionsAt_of_isPullback
    (isPullback_moduleOneProj (k := k)) hM (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ v)
    (stdSimplex.obj₀Equiv.symm 0) g' t (by
      rw [hb, baseAt_fst, comp_lift, Category.comp_id, SSet.comp_const])
  have : InnerFibration (moduleOneProj k) :=
    (hM.of_isPullback isPullback_moduleOneProj).1
  let n := SatakeTheory.SmoothCrystalsLight.crystalPointSections X ≫ φ
  have := quasicategory_sectionsOver (q := moduleOneProj k) ‹_› v
  have := quasicategory_sectionsAt (g := g') (t := t) hM.1
  have hn : IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) n :=
    isLocalizationAt_comp_of_isEquivalence
      (SatakeTheory.SmoothCrystalsLight.isLocalizationAt_crystalPointSections X X.property)
      (isEquivalence_of_isIso φ)
  have hΓ : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) g) :=
    hM.isCoCartesianFibration_familiesProj
  have hΓ' : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) g') :=
    hM.isCoCartesianFibration_familiesProj
  have := hΓ.1
  have := hΓ'.1
  let a := coCartesianSectionsRestrict (moduleFamilyProj k) g (finiteTypePoints X.obj)
  have ha := coCartesianSectionsRestrict_proj (moduleFamilyProj k) g (finiteTypePoints X.obj)
  let ρ : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) ⟶
      (MarkedPair.sectionsAt (moduleFamilyProj k) g' t : SSet.{u + 1}) := fibreMap a ha t
  have hρ : InfinityCat.IsEquivalence ρ :=
    ((isEquivalence_restrict_ofReductionPoint X.obj hT).isEquivalenceOver hΓ hΓ'
      ha).isEquivalence_fibreMap t
  obtain ⟨_, hS, G, hG, hG'⟩ := hρ
  have hGeq : InfinityCat.IsEquivalence G :=
    ⟨hS, ‹_›, ρ, hG'.symm, hG.symm⟩
  refine ⟨n ≫ G, isLocalizationAt_comp_of_isEquivalence hn hGeq, fun K z m hm => ?_⟩
  let y : (nerve (ReductionPoint X.obj) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm z
  let E : (MarkedPair.sectionsAt (moduleFamilyProj k) g' t : SSet.{u + 1}) ⟶ moduleFamily k :=
    CartesianMonoidalCategory.lift (SSet.const y) (𝟙 _) ≫ MarkedPair.sectionFamily (moduleFamilyProj k) g' t
  have hE : E ≫ moduleFamilyProj k =
      CartesianMonoidalCategory.lift (SSet.const (v.app _ y)) (SSet.const t) := by
    rw [Category.assoc, MarkedPair.sectionFamily_comp, lift_fst_assoc, hb, comp_lift, SSet.const_comp,
      SSet.comp_const]
  let F := (n ≫ G).app (op ⦋0⦌) (nerveEquiv.symm K)
  have hFval : valueTuple (schemePrestack X.obj).deRham F
      (dgPoint ((ofReductionPoint X.obj).obj z)) = tupleOf (E.app _ (ρ.app _ F)) := by
    have hy : (finiteTypePoints X.obj).app (op ⦋0⦌) y =
        dgPoint ((ofReductionPoint X.obj).obj z) :=
      congrArg ((toDgPoints _).app _) (ComposableArrows.ext₀ rfl)
    rw [← hy]
    refine congrArg tupleOf ?_
    refine (InfinityCat.sectionFamily_fibreMap_restrict_app_zero g (finiteTypePoints X.obj) t y
      F).symm.trans ?_
    exact congrArg (fun w => (MarkedPair.sectionFamily (moduleFamilyProj k) g' t).app (op ⦋0⦌)
      (w, ρ.app _ F)) (const_app_zero y (ρ.app _ F)).symm
  let K₀ : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm K
  have hnK : E.app _ (n.app _ K₀) =
      (SatakeTheory.SmoothCrystalsLight.ReductionPoint.crystalFamily X).app (op ⦋0⦌)
        (nerveEquiv.symm (z, K)) := by
    have h := congrArg
      (nerve (ReductionPoint X.obj) ◁ SatakeTheory.SmoothCrystalsLight.crystalPointSections X ≫ ·)
      hφf
    rw [← MonoidalCategory.whiskerLeft_comp_assoc] at h
    have h' := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (h.trans (SatakeTheory.SmoothCrystalsLight.crystalPointSections_sectionFamily X)) (op ⦋0⦌))
      ((y, K₀) : (nerve (ReductionPoint X.obj) ⊗
        nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌)
    exact h'.trans (congrArg
      ((SatakeTheory.SmoothCrystalsLight.ReductionPoint.crystalFamily X).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))
  rw [hFval]
  rw [← hnK] at hm
  obtain ⟨e, he⟩ := hG'.symm.exists_edge (n.app _ K₀)
  have hqE := congrArg (fun f => f.app (op ⦋1⦌) e.edge) hE
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  have := quasicategory_of_innerFibration (moduleFamilyProj k)
  refine homologyVanishes_of_constantEdge (v := v.app _ y) (e.map E) ?_ ?_ ?_ hm
  · exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k) _
      ((isInvertibleEdge_iff_edge _).1 (he.map E))
  · exact (congrArg Prod.fst hqE).trans (congrArg (fun φ => (DGAlgebra k).map (Quiver.Hom.op φ) _)
      (Subsingleton.elim _ _))
  · exact (congrArg Prod.snd hqE).trans
      (congrArg (fun φ => NFin.{u + 1}.map (Quiver.Hom.op φ) _) (Subsingleton.elim _ _))

end LanglandsTheory.CrystalPoint

end
