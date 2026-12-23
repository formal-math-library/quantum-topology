import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.PerfectStacks.PerfectDualisable
import Canon.Lemmas.InfinityCat.FamilyTensor.ContractibleSections
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction

/-!
# Sheaves that are perfect along a family of points with descent

If coCartesian sections descend along a map of an infinity-category of points to the dg points of
`Y`, as they do along the affines smooth over a stack, then restriction along it is a symmetric
monoidal equivalence on quasi-coherent sheaves.  So a sheaf with perfect values at those points is
dualisable, and perfect at every dg point.

## Main results

* `LanglandsSpectral.isDualisable_of_descends_along`
* `LanglandsSpectral.isPerfectObject_of_descends_along`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  InfinityCat.SymmetricMonoidalInfinityCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (hR : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule R.1.obj),
    M.IsRetractOfFinite → IsDualisable (modProj (algebraVertex R)) (moduleObject R M))
  (Y : Prestack k) {K : SSet.{u + 1}} [Quasicategory K]
  (L : K ⟶ (dgPoints Y : SSet.{u + 1}))
  (hd : MarkedPair.Descends (moduleFamilyProj k)
    (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) L)
  {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
  (hx : ∀ j : K _⦋0⦌, ∀ a,
    ((tupleOf ((evaluation Y (L.app _ j) ≫ (DerivedGeometry.Mod _).ι).app _ x.1)).obj
      a).toDGModule.IsPerfect)

include hR hd hx

/-- **A sheaf with perfect values along levels with descent is dualisable.** -/
theorem isDualisable_of_descends_along : IsDualisable (qcohProj Y) x := by
  have hS : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) := quasicategory_dgPoints Y
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  -- dualisable along the levels
  have levels : ∀ g, g = L ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1} →
      ∀ b : (underlying (coCartesianSectionsProj (moduleFamilyProj k) g) : SSet.{u + 1}) _⦋0⦌,
        (∀ (j : K _⦋0⦌) a, ((tupleOf ((coCartesianSectionsEval (moduleFamilyProj k) g
          j).app _ b.1)).obj a).toDGModule.IsPerfect) →
        IsDualisable (coCartesianSectionsProj (moduleFamilyProj k) g) b := by
    rw [← comp_whiskerRight]
    rintro _ rfl b hb
    refine familyOver.isDualisable_of_forall_value hq
      (D := fun j => ⟨_, modProj ((L ≫ dgPoints.algebra Y).app _ j), hv _⟩)
      (t := fun j => (DerivedGeometry.Mod ((L ≫ dgPoints.algebra Y).app _ j)).ι)
        (fun j => isPullback_mod _) b
      fun j w hw => isDualisable_of_forall_isPerfect hR w fun a => ?_
    revert a
    rw [hw]
    exact hb j
  suffices key : ∀ g, g = (𝟙 (dgPoints Y : SSet.{u + 1})) ▷ NFin.{u + 1} ≫
        dgPoints.algebra Y ▷ NFin.{u + 1} →
      MarkedPair.baseAt g (NFin.pt.{u + 1} 1) =
        MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) →
      ∀ b : (underlying (coCartesianSectionsProj (moduleFamilyProj k) g) : SSet.{u + 1}) _⦋0⦌,
        (∀ (j : K _⦋0⦌) a, ((tupleOf ((coCartesianSectionsEval (moduleFamilyProj k) g
          (L.app _ j)).app _ b.1)).obj a).toDGModule.IsPerfect) →
        IsDualisable (coCartesianSectionsProj (moduleFamilyProj k) g) b by
    refine key _ (by rw [MonoidalCategory.id_whiskerRight, Category.id_comp]) rfl x fun j => ?_
    rw [show coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
      (L.app _ j) = evaluation Y (L.app _ j) ≫ (DerivedGeometry.Mod _).ι from
        (Subcomplex.lift_ι _ _).symm]
    exact hx j
  rintro _ rfl hbase b hb
  obtain ⟨ρ, hρ⟩ := familyOver.exists_isRestriction (hq := hq) (f := dgPoints.algebra Y)
    (h := 𝟙 (dgPoints Y : SSet.{u + 1})) (h' := L) (a := L) (Category.comp_id L)
  let hF := hρ.isSymmetricMonoidalFunctor
  have hfam : K ◁ (underlyingFunctor hF).hom ≫
      MarkedPair.sectionFamily (moduleFamilyProj k)
        (L ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1) =
      L ▷ _ ≫ MarkedPair.sectionFamily (moduleFamilyProj k)
        ((𝟙 _) ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1) := by
    rw [MarkedPair.sectionFamily, MarkedPair.sectionFamily, uncurry_eq_familiesMap,
      uncurry_eq_familiesMap, ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc, ← hρ.family,
      ← whiskerLeft_comp_assoc]
    congr 2
  have hE : IsEquivalence (underlyingFunctor hF).hom :=
    (MarkedPair.Descends.iff_isEquivalence (innerFibration_moduleFamilyProj k) hbase (by
      rw [MarkedPair.baseAt, MarkedPair.baseAt, lift_whiskerRight_assoc, Category.id_comp,
        comp_lift_assoc, Category.comp_id, comp_const]) hfam).2 hd
  refine (isDualisable_iff_exactPairing (C := familyOver.sectionsCategory hq
    (dgPoints.algebra Y) (𝟙 _))).2 (exists_exactPairing_of_isEquivalence hF hE b ?_)
  refine (isDualisable_iff_exactPairing (C := familyOver.sectionsCategory hq
    (dgPoints.algebra Y) L)).1 (levels _ rfl _ fun j => ?_)
  have hval : (coCartesianSectionsEval (moduleFamilyProj k)
      (L ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) j).app _
        ((underlyingFunctor hF).hom.app _ b).1 =
      (coCartesianSectionsEval (moduleFamilyProj k)
        ((𝟙 _) ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) (L.app _ j)).app _ b.1 := by
    have h := ConcreteCategory.congr_hom (C := Type (u + 1))
      (NatTrans.congr_app (underlyingMap_ι ρ hF.1) (op ⦋0⦌)) b
    refine (congrArg (fun z => (coCartesianSectionsEval (moduleFamilyProj k)
      (L ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) j).app _ z) h).trans ?_
    let C := familyOver.sectionsCategory hq (dgPoints.algebra Y) (𝟙 (dgPoints Y : SSet.{u + 1}))
    let a : C.total _⦋0⦌ := b.1
    refine (congrArg ((familiesMap (moduleFamilyProj k)
      (L ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1})).app _)
        (Prod.ext (SSet.const_app_vertex j (ρ.app _ a)) rfl :
          ((lift (SSet.const j) (𝟙 _)).app _ (ρ.app _ a)) = (j, ρ.app _ a))).trans ?_
    refine (ConcreteCategory.congr_hom (C := Type (u + 1))
      (NatTrans.congr_app hρ.family (op ⦋0⦌))
        ((j, a) : (K ⊗ C.total : SSet.{u + 1}) _⦋0⦌)).trans ?_
    exact congrArg ((familiesMap (moduleFamilyProj k)
      ((𝟙 (dgPoints Y : SSet.{u + 1})) ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1})).app _)
        (Prod.ext (SSet.const_app_vertex (L.app _ j) a).symm rfl :
          (L.app _ j, a) = (lift (SSet.const (L.app _ j)) (𝟙 _)).app _ a)
  rw [hval]
  exact hb j

/-- **A sheaf with perfect values along levels with descent is perfect.** -/
theorem isPerfectObject_of_descends_along : IsPerfectObject Y x :=
  isPerfectObject_of_isDualisable Y (isDualisable_of_descends_along hR Y L hd hx)

end LanglandsSpectral
