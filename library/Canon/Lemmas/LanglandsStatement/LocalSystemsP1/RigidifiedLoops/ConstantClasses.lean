import Canon.Lemmas.HigherCat.ConnectedFibreProduct
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.ConstantFamily
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystemUnique

/-!
# The component of a rigidified constant family

A map into a mapping object whose adjunct is the projection takes the value of a section to the
component of its constant family.  So the families rigidified at a section along a map with
connected fibre have one component over that of a constant family.

## Main results

* `InfinityCat.mappingFibration.π₀_mk_constantFamilyPoint_eq`
* `InfinityCat.mappingFibration.π₀_mk_rigidified_eq`
* `InfinityCat.mappingFibration.π₀_mk_rigidified_fibre_eq`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet hiding IsWeakEquivalence
open HigherCat

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} [Quasicategory S] {N W T : Over S}

/-- The map into the mapping object with the projection as adjunct takes the value of a section to
the component of its constant family. -/
theorem π₀_mk_constantFamilyPoint_eq (hW : leftFibrations W.hom) {σ : W ⟶ mappingFibration N W}
    (hσ : (uncurry σ).left = pullback.fst W.hom N.hom) (g : Over.mk (𝟙 S) ⟶ W) (s : S _⦋0⦌) :
    π₀.mk ((overFibreMap σ s).app _ (SSet.yonedaEquiv (sectionFibrePoint g s))) =
      π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := N) g s)) := by
  have hid : leftFibrations (Over.mk (𝟙 S)).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.rlp _
  have := hW.innerFibration
  have h : AreNaturallyEquivalentOver (mappingFibration N W).hom (g ≫ σ).left
      (constantsSection N g).left := by
    refine areNaturallyEquivalentOver_of_uncurry hid hW ?_
    have h₁ : (uncurry (g ≫ σ)).left = pullback.fst (Over.mk (𝟙 S)).hom N.hom ≫ g.left := by
      let m : pullback (Over.mk (𝟙 S)).hom N.hom ⟶ pullback W.hom N.hom :=
        pullback.lift (pullback.fst _ _ ≫ g.left) (pullback.snd _ _)
          (by rw [Category.assoc, Over.w g, pullback.condition])
      have : (uncurry (g ≫ σ)).left = m ≫ (uncurry σ).left := by
        simp only [uncurry, Over.comp_left, Over.homMk_left]
        rw [← Category.assoc m]
        refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
        · simp only [m]
          erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
          rw [Category.assoc]
        · simp only [m]
          erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      rw [this, hσ]
      exact pullback.lift_fst _ _ _
    have h₂ : (uncurry (constantsSection N g)).left =
        pullback.fst (Over.mk (𝟙 S)).hom N.hom ≫ g.left := by
      rw [← constTriple_adjunctMap, constantsSection, adjunctMap_ofAdjunct]
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) ?_)
      exact (ArrowRetraction.constTriple_hom _ _).trans
        (pullback.condition.symm.trans (Category.comp_id _))
    rw [h₁, h₂]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have e := congrFun (mapπ₀_overFibreMap_eq h s)
    (π₀.mk (SSet.yonedaEquiv (sectionFibrePoint (𝟙 (Over.mk (𝟙 S))) s)))
  rw [mapπ₀_mk, mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    sectionFibrePoint_comp, sectionFibrePoint_comp, Category.id_comp, Category.id_comp,
    sectionFibrePoint_constantsSection, ← sectionFibrePoint_comp g σ] at e
  rw [← SSet.yonedaEquiv_comp]
  exact e

variable (π : T ⟶ W) (τ : Over.mk (𝟙 S) ⟶ T) (σ₀ : Over.mk (𝟙 S) ⟶ N) (s : S _⦋0⦌)
  [Subsingleton (π₀ (pullback T.hom (SSet.const (X := Δ[0]) s)))]

/-- Two rigidified families whose families lie in the component of a constant one are in one
component. -/
theorem π₀_mk_rigidified_eq (hW : leftFibrations W.hom) (hT : leftFibrations T.hom)
    {v v' : (hoPullback (overFibreMap (evalSection σ₀ W) s) (overFibreMap π s)) _⦋0⦌}
    (h : π₀.mk ((hoPullback.fst _ _).app _ v) =
      π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (τ ≫ π) s)))
    (h' : π₀.mk ((hoPullback.fst _ _).app _ v') =
      π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (τ ≫ π) s))) :
    π₀.mk v = π₀.mk v' := by
  obtain ⟨σ, hσ⟩ := exists_uncurry_eq_fst N W hW
  have := kanComplex_fibre_of_leftFibration hW s
  have := kanComplex_fibre_of_leftFibration hT s
  have := kanComplex_fibre_of_leftFibration (leftFibrations_hom (N := N) hW) s
  have hid : σ ≫ evalSection σ₀ W = 𝟙 W := by
    refine Over.OverMorphism.ext ((comp_evalSection_left σ₀ σ).trans ?_)
    rw [hσ]
    exact pullback.lift_fst _ _ _
  have hid' : overFibreMap σ s ≫ overFibreMap (evalSection σ₀ W) s = 𝟙 _ := by
    rw [← pathFibreProduct.fibreMap_comp, hid]
    exact pullback.hom_ext (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have e : π₀.mk ((overFibreMap π s ≫ overFibreMap σ s).app _
      (SSet.yonedaEquiv (sectionFibrePoint τ s))) =
        π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := N) (τ ≫ π) s)) := by
    rw [← π₀_mk_constantFamilyPoint_eq hW hσ, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
      ← sectionFibrePoint_comp τ π, Category.assoc]
  exact π₀_mk_eq_of_section (overFibreMap σ s) hid' _ (h.trans e.symm) (h'.trans e.symm)

/-- Two points of the fibre of rigidified families whose families lie in the component of a
constant one are in one component. -/
theorem π₀_mk_rigidified_fibre_eq (hW : leftFibrations W.hom) (hT : leftFibrations T.hom)
    {y y' : (pullback (pathFibreProduct (evalSection σ₀ W) π).hom
      (SSet.const (X := Δ[0]) s)) _⦋0⦌}
    (h : π₀.mk ((overFibreMap (pathFibreProduct.fst _ _) s).app _ y) =
      π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (τ ≫ π) s)))
    (h' : π₀.mk ((overFibreMap (pathFibreProduct.fst _ _) s).app _ y') =
      π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (τ ≫ π) s))) :
    π₀.mk y = π₀.mk y' := by
  have hM := leftFibrations_hom (N := N) hW
  have := kanComplex_fibre_of_leftFibration hW s
  have := kanComplex_fibre_of_leftFibration hT s
  have := kanComplex_fibre_of_leftFibration hM s
  have := kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom (evalSection σ₀ W) π hM hT hW) s
  have := kanComplex_hoPullback (overFibreMap (evalSection σ₀ W) s) (overFibreMap π s)
  refine (HigherCat.isWeakEquivalence_of_isIso
    (pathFibreProduct.toFibreHoPullback (evalSection σ₀ W) π s)).bijective_mapπ₀.1 ?_
  have hfst : pathFibreProduct.toFibreHoPullback (evalSection σ₀ W) π s ≫ hoPullback.fst _ _ =
      overFibreMap (pathFibreProduct.fst _ _) s := hoPullback.mk_fst _ _ _ _ _
  have e : ∀ y, (hoPullback.fst _ _).app _
      ((pathFibreProduct.toFibreHoPullback (evalSection σ₀ W) π s).app _ y) =
        (overFibreMap (pathFibreProduct.fst _ _) s).app _ y := fun y =>
    congrArg (fun m => m.app (op ⦋0⦌) y) hfst
  exact π₀_mk_rigidified_eq π τ σ₀ s hW hT ((congrArg _ (e y)).trans h)
    ((congrArg _ (e y')).trans h')

end InfinityCat.mappingFibration

end
