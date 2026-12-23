/-
The minus complex of the model of a stabilisation from a correspondence of discs.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.Stabilisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.Correspondence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelGradings

/-!
# The minus complex of a model of a stabilisation

Corresponding classes of a doubly pointed diagram and of its model have equal indices and equal
multiplicities at both marked points, so relative gradings of the model are relative gradings of
the diagram.  Hence a correspondence of the orbits of index one at one good path of a valid
diagram, with a path of the model whose low discs are regular, makes their minus complexes
equivalent for all good paths.

## Main results

* `FloerAnalysis.MinusMoves.isRelativeGrading_comp_modelGenerator`: the gradings.
* `FloerAnalysis.MinusMoves.areEquivalentForGoodPaths_modelPointed_of_orbits`: the equivalence.
-/

open Set HeegaardFloer FloerAnalysis.Stab FurtherProofs.RationalSurgery.FloerAnalysis.Stab
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open PointedDiagram

variable {P : DoublyPointed} {c : BoundaryCoordinates P.D.Surface 1}
  {hc : (c.coord 0).target = Metric.ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w)}

/-- **Gradings pull back**: relative gradings of the model are relative gradings of the diagram
at the corresponding generators. -/
theorem isRelativeGrading_comp_modelGenerator (hzs : P.z ∉ (c.coord 0).source)
    (hzoff : P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    {M : (modelPointed P c hc hdis).D.Generator → ℤ}
    {A : (modelPointed P c hc hdis).D.Generator → Fin 1 → ℚ}
    (h : (modelPointed P c hc hdis).IsRelativeGrading M A) :
    P.IsRelativeGrading (M ∘ modelGenerator hc hdis) (A ∘ modelGenerator hc hdis) := by
  obtain ⟨-, -, hw⟩ := notMem_coord_source P.D c hdis
  have hwo := oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hw P.m) P.w_mem_offCurves
  have hzo := oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) hzs hzoff
  refine ⟨fun x y φ μ nw hμ hn => ?_, fun x y φ j nw nz hnw hnz => ?_⟩
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, g, hg, hold, hnew⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (modelPointed P c hc hdis).D.isCurveFamily_lower
      (modelPointed P c hc hdis).D.isCurveFamily_upper (modelPointed P c hc hdis).D.crosses ψ
    obtain rfl : ν = μ := maslovIndex_model_eq x y φ ψ f g μ ν hold hnew hf hg hμ hν
    refine h.1 _ _ ψ ν nw hν fun i => (hg _ hwo.2 _).2 ?_
    rw [(hf _ P.w_mem_offCurves _).1 (hn i)]
    exact (hold _ hwo.1 P.w_mem_offCurves).symm
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, g, hg, hold, -⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    refine h.2 _ _ ψ j nw nz (fun i hi => (hg _ hwo.2 _).2 ?_) fun i hi => (hg _ hzo.2 _).2 ?_
    · rw [(hf _ P.w_mem_offCurves _).1 (hnw i hi)]
      exact (hold _ hwo.1 P.w_mem_offCurves).symm
    · rw [(hf _ hzoff _).1 (hnz i hi)]
      exact (hold _ hzo.1 hzoff).symm

/-- **The model from corresponding discs.**  When the degeneration parities vanish and, for some
good path of a valid diagram, a path of data of its model has regular discs of index at most one
and orbits of index one in bijection, multiplicity by multiplicity, with those of the good path,
the minus complexes of good paths of the diagram and of its model are equivalent. -/
theorem areEquivalentForGoodPaths_modelPointed_of_orbits [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hparity : ∀ R : DoublyPointed, DoublyPointed.IsValid R → ∀ B : AnalyticData R.D, ∀ K,
      R.IsGood B K → ∀ x : R.D.Generator, Degeneration.parity R.D.lower R.D.upper K x = 0)
    (hP : DoublyPointed.IsValid P) (hzs : P.z ∉ (c.coord 0).source) {A : AnalyticData P.D}
    {J : P.Path} (hJ : P.IsGood A J) {A' : AnalyticData (modelPointed P c hc hdis).D}
    {J' : (modelPointed P c hc hdis).Path} (hJ' : A'.IsPath J')
    (hr' : MinusContinuation.HasRegularLowDiscs 3 J')
    (horb : ∀ (x y : P.D.Generator) (n : ℕ),
      Nonempty (P.indexOneOrbits J x y n ≃ (modelPointed P c hc hdis).indexOneOrbits J'
        (modelGenerator hc hdis x) (modelGenerator hc hdis y) n)) :
    P.AreEquivalentForGoodPaths DoublyPointed.IsGood (modelPointed P c hc hdis) :=
  DoublyPointed.areEquivalentForGoodPaths_of_orbits hparity hP
    (isValid_of_isStabilisationAt hP (isStabilisationAt_modelPointed P hc hdis hzs))
    (fun _ _ h => isRelativeGrading_comp_modelGenerator hzs hP.mem_offCurves h) hJ hJ' hr' horb

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

end
