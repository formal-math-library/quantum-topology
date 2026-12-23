/-
Transversally cut out discs of low index are regular.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Gradient
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular

/-!
# Transversality in low index

Transversality asks that the linearised equation be onto between exponentially decaying sections,
regularity that it be onto between Sobolev spaces in a chart.  For a path of the data the former
gives the latter at each disc.  So a path is regular in low index on a set of generators when the
discs of index at most one between these generators are cut out transversally.

## Main results

* `FurtherTheory.FloerNaturality.isRegularDisc_of_isTransverseClass`: one class.
* `FurtherTheory.FloerNaturality.isLowRegular_of_hasRegularLowDiscs`: all classes of low index.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hJ : A.IsPath J)
  (hp : 2 < p) (hp' : p ≠ ⊤)

include hJ hp hp'

/-- **The discs of a transversally cut out class are regular.** -/
theorem isRegularDisc_of_isTransverseClass {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    (htr : IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J φ) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) :
    TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
  obtain ⟨r, hr, hrm, hl, hs⟩ := htr u hu
  obtain ⟨hdisc, rfl⟩ := TR.mem_moduliSpace_iff_isDisc (J := ⟨J, hJ⟩).1 hu
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨J, hJ⟩ u hdisc
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ := GLUA.hasDiscCharts A p ⟨J, hJ⟩ x y u hdisc
  exact FloerTheory.GenericPaths.isRegularDisc_of_surjOn hp hp' hJ.1 hdisc.1 hdisc.2 hsm hends h
    (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) ⟨J, hJ⟩) hξ
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A) ⟨J, hJ⟩ x y u hdisc Φ Ψ V W ρ R h ξ
      hξ).1 hr hrm hl hs

/-- **Transversality in low index is regularity in low index.** -/
theorem isLowRegular_of_hasRegularLowDiscs {S : Set D.Generator}
    (h : HasRegularLowDiscs (range ∘ D.lower) (range ∘ D.upper)
      (Subtype.val '' S) J) : IsLowRegular p S J := fun x hx y hy φ μ hμ hμ1 _ hu _ =>
  isRegularDisc_of_isTransverseClass A hJ hp hp'
    (h x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩ φ μ hμ1 hμ) hu

end FurtherTheory.FloerNaturality

end
