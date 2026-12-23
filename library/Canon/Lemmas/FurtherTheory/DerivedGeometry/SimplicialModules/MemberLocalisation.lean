import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.TuplesUnit

/-!
# Modules over one simplicial algebra as a localisation

The members of the family of modules over simplicial algebras are localisations of the tuples with
one position at the vertical quasi-isomorphisms, and the free tuple on one point is the unit.

## Main results

* `FurtherTheory.SimplicialModules.exists_isLocalizationAt_fibreUnit`: the localisation;
* `FurtherTheory.SimplicialModules.exists_isLocalizationAt_member`: its unit.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry DerivedGeometry.FurtherTheory
  DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k] (A : SimplicialObject (CommAlgCat.{u} k))

/-- Fibres over equal vertices are isomorphic compatibly with their inclusions. -/
theorem exists_fibre_iso_of_eq {X S : SSet.{u}} (p : X ⟶ S) {s t : S _⦋0⦌} (h : s = t) :
    ∃ φ : (fibre p s : SSet.{u}) ⟶ fibre p t, IsIso φ ∧ φ ≫ (fibre p t).ι = (fibre p s).ι := by
  subst h
  exact ⟨𝟙 _, inferInstance, Category.id_comp _⟩

/-- The modules over a simplicial algebra are a localisation of the tuples with one position, given
in the whole family by the localisation of all tuples. -/
theorem exists_isLocalizationAt_fibreUnit :
    ∃ (_ : Quasicategory
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm A)) :
          SSet.{u + 1}))
      (e : (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) ≅
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm A)) :
          SSet.{u + 1})),
      IsLocalizationAt (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion))
        (fibreUnit A ≫ e.hom) ∧
      (fibreUnit A ≫ e.hom) ≫ (fibre _ _).ι ≫ (fibre _ _).ι =
        nerveMap Functor.Fiber.fiberInclusion ≫
          relativeLocalization.unit (proj k) (quasiIsoEdges k) := by
  let q := simplicialModuleFamilyProj k
  let b : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm A
  have sq := isPullback_familyFibre q b
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := (hq.2 b).isCoCartesianFibration.1
  have hqc : Quasicategory (underlying (familyFibreProj q b) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have hv : fibreVertex A =
      (lift (SSet.const b) (𝟙 NFin.{u + 1})).app (op ⦋0⦌) (NFin.pt.{u + 1} 1) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  obtain ⟨φ, hφ, hφι⟩ := exists_fibre_iso_of_eq q hv
  let i := fibreIsoOfIsPullback sq (NFin.pt.{u + 1} 1)
  let e := asIso φ ≪≫ i.symm
  refine ⟨hqc, e, ?_, ?_⟩
  · have := hq.1.1
    have : Quasicategory (fibre q (fibreVertex A) : SSet.{u + 1}) :=
      quasicategory_fibre q (fibreVertex A)
    exact isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_tuplesUnit A)
      (isEquivalence_of_isIso e.hom)
  · rw [← fibreIsoOfIsPullback_hom_ι sq (NFin.pt.{u + 1} 1)]
    simp only [e, i, Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, hφι]
    exact Subcomplex.lift_ι _ _

/-- **The modules over a simplicial algebra are a localisation of the tuples with one position**,
with the free tuple on one point as unit. -/
theorem exists_isLocalizationAt_member :
    ∃ (_ : Quasicategory
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm A)) :
          SSet.{u + 1}))
      (e : (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) ≅
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm A)) :
          SSet.{u + 1})),
      IsLocalizationAt (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion))
        (fibreUnit A ≫ e.hom) ∧
      IsUnitVertex (familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm A))
        ((fibreUnit A ≫ e.hom).app (op ⦋0⦌) (freeVertex PUnit.{u + 1} A)).1 := by
  let q := simplicialModuleFamilyProj k
  let b : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm A
  have sq := isPullback_familyFibre q b
  obtain ⟨hqc, e, hl, h⟩ := exists_isLocalizationAt_fibreUnit A
  refine ⟨hqc, e, hl, ?_⟩
  let l := fibreUnit A ≫ e.hom
  have hval : (l.app (op ⦋0⦌) (freeVertex PUnit.{u + 1} A)).1.1 =
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌)
        (nerveEquiv.symm ((freeTuples fun _ : Fin 1 => PUnit.{u + 1}).obj A)) := by
    have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (freeVertex PUnit.{u + 1} A)
    exact h₀.trans (congrArg _ (ComposableArrows.ext₀ rfl))
  let w := (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (unitEdgeHom.app A))
  have hw : q.app (op ⦋1⦌) w =
      (lift (SSet.const b) (𝟙 NFin.{u + 1})).app (op ⦋1⦌) (NFin.fold.{u + 1} 0).edge := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app unit_comp_proj (op ⦋1⦌)) _).trans ?_
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (const_app_one b (NFin.fold.{u + 1} 0).edge).symm
      exact ComposableArrows.ext₁ rfl rfl rfl
    · exact ComposableArrows.ext₁ rfl rfl (by
        funext a
        exact (a : Fin 0).elim0)
  obtain ⟨d, he₁, he₂⟩ := exists_app_of_isPullback sq w (NFin.fold.{u + 1} 0).edge hw
  refine ⟨d, he₂, IsCoCartesianEdge.of_isPullback sq
    (he₁.symm ▸ isCoCartesianEdge_unit_app _ (isStronglyCocartesian_unitEdgeHom A)), ?_⟩
  refine Subtype.ext ((SSet.δ_naturality_apply (fibre (q ≫ fst _ _) b).ι 0 d).trans ?_)
  refine (congrArg (SimplicialObject.δ (simplicialModuleFamily k) 0) he₁).trans ?_
  exact (SSet.δ_naturality_apply _ 0 _).symm.trans
    ((congrArg _ (ComposableArrows.ext₀ rfl :
      SimplicialObject.δ (nerve (SimplicialModuleTuple k)) 0
          (ComposableArrows.mk₁ (unitEdgeHom.app A)) =
        nerveEquiv.symm ((freeTuples fun _ : Fin 1 => PUnit.{u + 1}).obj A))).trans hval.symm)

end FurtherTheory.SimplicialModules

end
