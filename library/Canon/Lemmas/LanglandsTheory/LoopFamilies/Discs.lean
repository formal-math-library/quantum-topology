import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.SatakeTheory.PointFibre.Charts

/-!
# Coordinates on the discs around a constant rational point

A rational point of a smooth projective curve has a uniformiser; the discs around the point
constant over parameters then have the functions `R⟦T⟧` and `R((T))`, naturally in the parameters,
and a generator of the ideal of the point is the variable up to a unit when `R` is a domain.

## Main results

* `LanglandsTheory.LoopFamilies.exists_uniformizer`: the uniformiser.
* `LanglandsTheory.LoopFamilies.puncturedFunctionsEquiv_naturality`: naturality.
* `LanglandsTheory.LoopFamilies.exists_generator`, `exists_unit_mul_X`: generators of the ideal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData
open SatakeTheory.PointFibre
open scoped PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A rational point of a smooth projective curve has a uniformiser.** -/
theorem exists_uniformizer (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ t, IsUniformizerAt x t := by
  have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  exact exists_isUniformizerAt x

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {D E : PuncturedDiscData X} [Unique {p // p ∈ D.points}] [Unique {p // p ∈ E.points}]
  (hx : pointTuple D default = constantPoint x D.algebra) (hD : D.punctured = ∅)
  (hx' : pointTuple E default = constantPoint x E.algebra) (hE : E.punctured = ∅)

/-- Change of parameters changes the coefficients of the Laurent series. -/
theorem puncturedFunctionsEquiv_naturality (f : D ⟶ E) (f' : allPunctured D ⟶ allPunctured E)
    (hf : f'.map = f.map) :
    (puncturedFunctionsEquiv ht hx' hE).toAlgHom.comp (functionsFunctor.map f').hom =
      (LaurentSeries.mapCoeffAlgHom f.map.hom).comp
        (puncturedFunctionsEquiv ht hx hD).toAlgHom :=
  algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans
    ((puncturedChart_naturality ht hx hD hx' hE f f' hf).trans (algHomEquivSpec_comp _ _).symm))

/-- Functions on the disc restrict to the same functions on the punctured disc. -/
theorem puncturedFunctionsEquiv_toPuncturedAt (r : discRing (pointTuple D)) :
    puncturedFunctionsEquiv ht hx hD
        ((toPuncturedAt (allPunctured D).tuple (allPunctured D).puncturedLabels).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k D.algebra
        (functionsEquiv ht hx hD (restrictFunctions D r)) := by
  refine Eq.trans ?_ (DFunLike.congr_fun (puncturedFunctionsEquiv_comp_puncture ht hx hD) _)
  refine congrArg (puncturedFunctionsEquiv ht hx hD) ?_
  exact (restrictFunctions_apply (allPunctured D) r).symm.trans
    (map_puncture_restrictFunctions D r).symm

/-- The point is cut out by one function. -/
theorem exists_generator (ht : IsUniformizerAt x t)
    (hx : pointTuple D default = constantPoint x D.algebra) (hD : D.punctured = ∅) :
    ∃ ϖ, ∀ i, pointDiscIdeal (pointTuple D) i = Ideal.span {ϖ} := by
  let e := (AlgEquiv.ofBijective (restrictFunctions D)
    (bijective_restrictFunctions D hD)).trans (functionsEquiv ht hx hD)
  refine ⟨e.symm PowerSeries.X, fun i => ?_⟩
  refine (pointDiscIdeal_eq_discKer_of_unique _ i).trans ?_
  have h := map_discKer_functionsEquiv ht hx hD
  refine (Ideal.map_of_equiv e.toRingEquiv).symm.trans ?_
  refine (congrArg (Ideal.map _) (h : (discKer (pointTuple D) 0).map e.toRingEquiv = _)).trans ?_
  rw [Ideal.map_span, Set.image_singleton]
  rfl

/-- **A generator of the ideal of the point is the variable up to a unit.** -/
theorem exists_unit_mul_X [IsDomain D.algebra] {ϖ : discRing (pointTuple D)}
    (hϖ : ∀ i, pointDiscIdeal (pointTuple D) i = Ideal.span {ϖ}) :
    ∃ u : (D.algebra : Type u)⟦X⟧ˣ, puncturedFunctionsEquiv ht hx hD
        ((toPuncturedAt (allPunctured D).tuple (allPunctured D).puncturedLabels).hom ϖ) =
      LaurentSeries.ofPowerSeriesAlgHom k D.algebra
        (PowerSeries.X * (u : (D.algebra : Type u)⟦X⟧)) := by
  have h := map_discKer_functionsEquiv ht hx hD
  rw [← pointDiscIdeal_eq_discKer_of_unique _ default, hϖ, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, hu⟩ := h.symm
  exact ⟨u, (puncturedFunctionsEquiv_toPuncturedAt ht hx hD ϖ).trans
    (congrArg (LaurentSeries.ofPowerSeriesAlgHom k D.algebra) hu.symm)⟩

end LanglandsTheory.LoopFamilies

end
