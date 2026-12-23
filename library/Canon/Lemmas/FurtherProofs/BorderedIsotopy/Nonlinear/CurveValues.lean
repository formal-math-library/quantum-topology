/-
A twisted curve is the map of its section.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveValues
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.CurveSection
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Model

/-!
# A twisted curve as the map of a section

Where the exponential maps of a model invert the readings of a twisted curve along the centre, the
curve is the map of its section.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_curve_section`: the section of the curve.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [BorderedRiemannSurface X] [CompactSpace X]

/-- **The curve is the map of its section** in a model in whose charts it is inverted by the
exponential maps, with readings smaller than `δ`. -/
theorem exists_curve_section {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ M.cover.nbhd i,
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤) :
    ∃ η : (M.cover.system h.isStripMap (M.isFrame hbd h.isStripMap)).sections p,
      M.curve η.1 = u ∧ ∀ i, ∀ q ∈ (M.cover.chart i).source,
        CR.rep (η.1 i) (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) =
            M.cover.psi i q • M.cover.fibreReading M.system M.centre i q (u q) ∧
          M.cover.patch (M.cover.frameChange M.centre) η.1 i q =
            M.cover.fibreReading M.system M.centre i q (u q) ∧
          ‖M.cover.fibreReading M.system M.centre i q (u q)‖ < δ := by
  obtain ⟨η, hη⟩ := IsCentre.exists_curveSection M.isCentre (e := M.system) h hJ
    (fun i hi q hq => ⟨M.mapsTo_centre i hq, (hclose i hi q hq).2.1⟩) h.isStripMap
    (M.isFrame hbd h.isStripMap) hp2 hp
  have hval : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ (M.cover.chart i).source,
      u q ∈ (M.cover.readingChart i).source ∧
        ‖flatDifference M.system (M.cover.readingChart i) (M.centre q) (u q)‖ < δ ∧
        M.expMap i (M.cover.readingChart i (M.centre q))
          (flatDifference M.system (M.cover.readingChart i) (M.centre q) (u q)) =
            M.cover.readingChart i (u q) := fun i hi q hq => by
    obtain ⟨hs, -, hz⟩ := hclose i hi q (M.cover.mem_nbhd hq)
    obtain ⟨-, -, h3, h4⟩ := hz (M.cover.readingChart i (u q))
      (by rw [sub_self, norm_zero]; exact hη₀)
    rw [(M.cover.readingChart i).left_inv hs] at h3 h4
    exact ⟨hs, h3, h4⟩
  refine ⟨η, M.curve_eq_of_patch η.1 (fun q _ => rfl) (fun q => h.eq_puncture_iff q)
    (fun i q hq _ => (hη i q hq).2) (fun i q hq => M.cover.mapsTo_readingChart i
      (M.cover.mem_nbhd hq)) (fun i hi q hq => (hval i hi q hq).2.2),
    fun i q hq => ⟨(hη i q hq).1, (hη i q hq).2, ?_⟩⟩
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · rw [SourceCover.fibreReading, norm_scalarEquiv_symm, SourceCover.readingFactor, if_pos hi,
      norm_mul, norm_inv, norm_frame, inv_one, one_mul]
    exact (hval i hi q hq).2.1
  · rw [M.isCentre.reading_east hi (M.cover.mem_nbhd hq), norm_zero]
    exact hδ

end BorderedFloer.Isotopy.CurveModel
