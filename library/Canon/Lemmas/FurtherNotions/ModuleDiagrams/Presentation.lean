import Canon.Lemmas.InfinityCat.MappingSimplexDescent
import Canon.Lemmas.InfinityCat.MarkedDescent.NaturalEquivalence
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.Restriction

/-!
# Limits of module categories over the diagram itself

The dg algebras of a diagram of points can be chosen coherently, and for every such choice the
limit of module categories is formed over the diagram itself: it is the infinity-category of the
families of modules over the chosen algebras that base change carries into each other.

## Main results

* `FurtherNotions.exists_presentation`
* `FurtherNotions.exists_isEquivalence_diagramModules_of_presentation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry
open InfinityCat.MarkedPair (Descends baseAt)

namespace FurtherNotions

section Descent

variable {X S B K T : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- Sections descend along a section of a trivial fibration, over any map to the base. -/
theorem descends_section_of_trivialFibrations (hq : IsCoCartesianFibration q) {r : B ⟶ K}
    (hr : trivialFibrations r) {s : K ⟶ B} (hs : s ≫ r = 𝟙 K) (v : B ⟶ S) : Descends q v s := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := exists_invertibleTransformation_of_comp_eq hr
    (f := 𝟙 B) (g := r ≫ s) (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  exact Descends.of_comp_right (MarkedPair.descends_of_trivialFibration hq.1 hr)
    ((MarkedPair.descends_id hq.1 v).of_areNaturallyEquivalent hq ⟨H, h₀, h₁, hH⟩)

omit [Quasicategory S] in
/-- Restriction along a map along which sections descend, over one parameter. -/
theorem exists_isEquivalence_restriction (hq : InnerFibration q) {g : B ⊗ T ⟶ S} {t : T _⦋0⦌}
    {s : K ⟶ B} (hs : Descends q (baseAt g t) s) {g' : K ⊗ T ⟶ S} (hg : s ▷ T ≫ g = g') :
    ∃ e : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) ⟶
        (fibre (coCartesianSectionsProj q g') t : SSet.{u}),
      IsEquivalence e ∧ ∀ κ, e ≫ (fibre _ t).ι ≫ coCartesianSectionsEval q g' κ =
        (fibre _ t).ι ≫ coCartesianSectionsEval q g (s.app _ κ) := by
  subst hg
  refine ⟨fibreMap (coCartesianSectionsRestrict q g s) (coCartesianSectionsRestrict_proj q g s) t,
    (isEquivalence_fibreMap_restrict_iff_descends hq g s t).2 hs, fun κ => ?_⟩
  rw [← coCartesianSectionsRestrict_eval, fibreMap, Subcomplex.lift_ι_assoc, Category.assoc]

end Descent

variable {k : Type u} [CommRing k] (Y : Prestack k) {K : SSet.{u + 1}} (a : K ⟶ Y.points)

/-- **The algebras of a diagram** have a coherent presentation by semifree dg algebras. -/
theorem exists_presentation [Algebra ℚ k] :
    ∃ R : K ⟶ DGAlgebra k, AreNaturallyEquivalent (a ≫ Y.proj) (R ≫ toAnimated k) := by
  obtain ⟨s, hs⟩ :=
    SSet.exists_section_of_trivialFibrations (trivialFibrations_presentedSimplex Y a)
  refine ⟨s ≫ diagramPoints.algebra _, ?_⟩
  have h := ((areNaturallyEquivalent_presented Y a).comp_right Y.proj).comp_left s
  have e₀ : s ≫ (presentedSimplex Y a ≫ a) ≫ Y.proj = a ≫ Y.proj :=
    congrArg (· ≫ a ≫ Y.proj) hs
  have e₁ : s ≫ (Prestack.diagramPointsMap Y (equivalentPoints.map a) ≫ (Prestack.dgPoints Y).ι ≫
      fst _ _) ≫ Y.proj = (s ≫ diagramPoints.algebra _) ≫ toAnimated k := by
    ext d x
    exact (s.app d x).2
  rwa [e₀, e₁] at h

/-- Every presentation of the algebras of a diagram gives presented simplices. -/
theorem exists_section_presentedSimplex {R : K ⟶ DGAlgebra k}
    (hR : AreNaturallyEquivalent (a ≫ Y.proj) (R ≫ toAnimated k)) :
    ∃ s : K ⟶ (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}),
      s ≫ presentedSimplex Y a = 𝟙 K ∧ s ≫ diagramPoints.algebra _ = R := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points Y
  have hY : leftFibrations Y.proj := Y.2
  obtain ⟨H, h₀, h₁, hH⟩ := hR
  -- the equivalence of algebras lifts to the points
  have := leftAnodyne_ι₀ K _ hY
  have sq : CommSq a ι₀ Y.proj H := ⟨h₀.symm⟩
  let G : K ⊗ Δ[1] ⟶ Y.points := sq.lift
  have hG₀ : ι₀ ≫ G = a := sq.fac_left
  have hGH : G ≫ Y.proj = H := sq.fac_right
  have hG : IsInvertibleTransformation G := fun κ => by
    obtain ⟨J⟩ := hY.isInvertibleEdge_of_map
      (e := SSet.yonedaEquiv (lift (SSet.const κ) (𝟙 Δ[1]) ≫ G)) (by
        obtain ⟨I⟩ := (hH κ).nonempty_invStruct
        refine ⟨I.ofEq ?_⟩
        change SSet.yonedaEquiv _ = Y.proj.app _ (SSet.yonedaEquiv _)
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hGH])
    exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  let c := invertibleArrows.ofCylinder G hG
  have hc₀ : c ≫ invertibleArrows.ev Y.points 0 = a :=
    (invertibleArrows.ofCylinder_ev_zero G hG).trans hG₀
  have hc₁ : (c ≫ invertibleArrows.ev Y.points 1) ≫ Y.proj = R ≫ toAnimated k := by
    rw [invertibleArrows.ofCylinder_ev_one G hG, Category.assoc, hGH, h₁]
  refine ⟨Subcomplex.lift (lift (Subcomplex.lift (lift (𝟙 K) c) ?_) R) ?_, rfl, rfl⟩
  · rintro d _ ⟨x, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ d) x).symm
  · rintro d _ ⟨x, rfl⟩
    change Y.proj.app d ((c ≫ invertibleArrows.ev Y.points 1).app d x) =
      (toAnimated k).app d (R.app d x)
    rw [← NatTrans.comp_app_apply, hc₁, NatTrans.comp_app_apply]

/-- **The limit over the diagram itself.** For every presentation `R` of the algebras of a diagram
by semifree dg algebras, the limit of module categories is that of the modules over `R`, taken over
the simplices of the diagram. -/
theorem exists_isEquivalence_diagramModules_of_presentation [Algebra ℚ k] {R : K ⟶ DGAlgebra k}
    (hR : AreNaturallyEquivalent (a ≫ Y.proj) (R ≫ toAnimated k)) :
    ∃ e : Prestack.diagramModules Y a ⟶
        underlying (coCartesianSectionsProj (moduleFamilyProj k) (R ▷ NFin.{u + 1})),
      InfinityCat.IsEquivalence e ∧ ∀ κ, ∃ x, (presentedSimplex Y a).app _ x = κ ∧
        e ≫ (underlying _).ι ≫ coCartesianSectionsEval (moduleFamilyProj k) _ κ =
          (underlying (diagramModulesProj (equivalentPoints.map a ≫ Y.proj))).ι ≫
            coCartesianSectionsEval (moduleFamilyProj k) _ x := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  obtain ⟨s, hs, rfl⟩ := exists_section_presentedSimplex Y a hR
  obtain ⟨e, he, h⟩ := exists_isEquivalence_restriction hq.1
    (descends_section_of_trivialFibrations hq (trivialFibrations_presentedSimplex Y a) hs _)
    (t := NFin.pt.{u + 1} 1) (comp_whiskerRight _ _ _).symm
  exact ⟨e, he, fun κ => ⟨s.app _ κ, ConcreteCategory.congr_hom (NatTrans.congr_app hs _) κ, h κ⟩⟩

end FurtherNotions
