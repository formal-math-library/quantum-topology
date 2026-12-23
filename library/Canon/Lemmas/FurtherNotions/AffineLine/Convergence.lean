import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.TowerSections
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.FurtherNotions.AffineLine.PointFamilies
import Canon.Lemmas.FurtherNotions.AffineLine.TruncationClasses
import Canon.Lemmas.SSet.TowerFilling

/-!
# The affine line is convergent

The points of the affine line over an animated algebra are its elements.  Over a Postnikov tower
the elements of the algebra map to those of the stage `n` bijectively on classes of maps from the
spheres up to dimension `n`, and the elements of the stages have a subtraction.  So the elements of
the algebra are the limit of those of the stages.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, volume I, Chapter 2,
Lemma 1.4.4, for the affine line.

## Main results

* `FurtherNotions.isConvergent_affineLine`: the affine line is convergent, over every ring.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.animatedAlgebras
open HomotopicalAlgebra SSet.modelCategoryQuillen
open FurtherTheory.AnimatedEquivalence (animatedValue)

noncomputable section

namespace FurtherNotions

/-- The inclusion of the tower without its cone point is injective. -/
instance mono_towerInclusion : Mono towerInclusion.{u} := by
  have : (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up :
      AsSmall.{u + 1} ℕᵒᵖ ⥤ AsSmall.{u + 1} (WithInitial ℕᵒᵖ)).Faithful :=
    ⟨fun {a b} _ _ _ => (TowerSections.subsingleton_hom a b).elim _ _⟩
  refine SSet.mono_nerveMap_of_injective _ fun a b h => ?_
  exact ULift.ext _ _ (WithInitial.of.inj (congrArg ULift.down h))

variable {t : towerShape.{u} ⟶ kanComplexNerve.{u}}

/-- If the spaces of a tower have subtractions and the maps to them are bijective on classes of maps
from spheres in a range that grows, restriction of families of pointed spaces to the tower lifts
boundaries. -/
theorem hasLiftingProperty_restriction (ht : ∀ n, ∃ (P Y : Spaces.{u}) (f : P ⟶ Y),
      t.app _ (towerEdge n) =
        (CoherentNerve.ofNerve Spaces.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
      HasSubtraction Y.obj ∧ ∀ i ≤ n, Function.Bijective
        (HigherCat.HomotopyClass.postcomp (∂Δ[i + 1] : SSet.{u}) f.hom)) (m : ℕ) :
    HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u + 1}).Subcomplex).ι
      (mapOver.precomp towerInclusion rfl pointedSpacesProjection : mapOver t _ ⟶ _) := by
  have hq := leftFibrations_pointedSpacesProjection.{u}
  let c := TowerSections.cone (towerInclusion ≫ t) pointedSpacesProjection
  let r : mapOver t pointedSpacesProjection ⟶ c.pt := mapOver.precomp towerInclusion rfl _
  have : Fibration r := hq.fibration_precomp towerInclusion rfl
  refine hasLiftingProperty_boundary_of_tower (c := c) (TowerSections.isLimitCone _ _) r
    (fun n i hi => ?_) m
  obtain ⟨P, Y, f, hf, hY, hb⟩ := ht n
  let s : (TowerSections.stage.{u + 1} n : SSet.{u + 1}) ⟶ towerShape.{u} :=
    (TowerSections.stage n).ι ≫ towerInclusion
  let e : Δ[1] ⟶ towerShape.{u} := SSet.yonedaEquiv.symm (towerEdge n)
  have hs : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ e =
      SSet.yonedaEquiv.symm (TowerSections.top n) ≫ s :=
    SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
  have he : leftAnodyne (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ e) :=
    (congrArg (fun φ : (Δ[0] : SSet.{u + 1}) ⟶ towerShape.{u} => leftAnodyne φ)
      (SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl))).mpr
        (leftAnodyne_const_asSmall (J := WithInitial ℕᵒᵖ) WithInitial.starInitial)
  have hf' : SSet.yonedaEquiv.symm ((CoherentNerve.ofNerve Spaces.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = e ≫ t :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans (hf.symm.trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _))).symm))
  have := hq.kanComplex_mapOver t
  have := hq.kanComplex_mapOver (s ≫ t)
  have : Fibration (mapOver.precomp s rfl pointedSpacesProjection : mapOver t _ ⟶ _) :=
    hq.fibration_precomp s rfl
  exact hasLiftingProperty_boundary_of_bijective
    (mapOver.precomp s rfl pointedSpacesProjection : mapOver t _ ⟶ _)
    (hasSubtraction_families (TowerSections.leftAnodyne_top n) hs hf' hY) (fun j hj =>
      bijective_postcomp_restriction he (TowerSections.leftAnodyne_top n) hs hf'
        (bijective_postcomp_ulift.{u + 1} (hb j hj))) hi

/-- **The affine line is convergent**, over every commutative ring. -/
theorem isConvergent_affineLine (k : Type u) [CommRing k] : (affineLine k).IsConvergent := by
  intro T hT
  let t := T ≫ animatedValue k ⟨1⟩
  have h := hasLiftingProperty_restriction (t := t) fun n => by
    have h := CoherentNerve.eq_ofOrderFunctor_mk₁
      ((animatedValue k ⟨1⟩).app _ (T.app _ (towerEdge n)))
    exact ⟨_, _, _, h, hasSubtraction_of_edge h, fun i hi =>
      bijective_postcomp_of_edge h (hT n).2 hi⟩
  have hq := leftFibrations_pointedSpacesProjection.{u}
  have := hq.kanComplex_mapOver t
  have := hq.kanComplex_mapOver (towerInclusion ≫ t)
  have sq := affineLine.isPullback k
  have e := (isEquivalence_of_trivialFibration _ h).iso_comp_iso (mapOverIsoOfIsPullback sq T)
    (mapOverIsoOfIsPullback sq (towerInclusion ≫ T)).symm
  rw [isLocalAlong_iff_isEquivalence_precomp]
  exact (congrArg IsEquivalence ((Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq _).2 (mapOverIsoOfIsPullback_precomp sq towerInclusion rfl).symm))).mp e

end FurtherNotions
