/-
The section of a twisted curve along a centre.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveSection
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Centre

/-!
# A twisted curve as a section

The readings of a twisted curve along a centre form, cut off, a section of the system of a cover,
and the field patched from this section is the reading.

## Main results

* `BorderedFloer.Isotopy.IsCentre.exists_curveSection`: the section of the curve.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}

namespace IsCentre

variable {V : Set H.Surface} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} [BorderedRiemannSurface X]
  {C : SourceCover H.toAnalyticBorderedDiagram u v Pm Pp E r} {u₀ : X → H.Surface}
    {e : FlatSystem H.toAnalyticBorderedDiagram}
  (hu₀ : IsCentre C u₀) (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hnear : ∀ i, Disjoint (C.nbhd i) E → ∀ p ∈ C.nbhd i,
    u₀ p ∈ (C.readingChart i).source ∧ (u₀ p, u p) ∈ e.domain)
include hu₀ h hJ hnear

/-- **The curve is a section along a centre.**  Its field is the reading of the curve. -/
theorem exists_curveSection [CompactSpace X] (hv : IsStripMap v Pm Pp)
    (hL : C.IsFrame (C.frameChange u₀)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤) :
    ∃ η : (C.system hv hL).sections p, ∀ i, ∀ q ∈ (C.chart i).source,
      CR.rep (η.1 i) (Complex.equivRealProdCLM ((C.chart i).toFun q)) =
          C.psi i q • C.fibreReading e u₀ i q (u q) ∧
        C.patch (C.frameChange u₀) η.1 i q = C.fibreReading e u₀ i q (u q) := by
  have hmem : ∀ i, ∀ q ∈ (C.chart i).source, u₀ q ∈ (C.readingChart i).source := fun i q hq => by
    by_cases hi : Disjoint (C.nbhd i) E
    · exact (hnear i hi q (C.mem_nbhd hq)).1
    · rw [hu₀.eqOn_east i (not_disjoint_iff_nonempty_inter.1 hi) (C.mem_nbhd hq)]
      exact C.mapsTo_readingChart i (C.mem_nbhd hq)
  refine C.exists_section_of_fields hv hL (g := fun i q => C.fibreReading e u₀ i q (u q))
    (fun i j q hi hj => ?_) (fun i => contDiffOn_reading hu₀ h (hnear i) hJ)
    (fun i q hq hb => reading_real hu₀ h (hnear i) hq hb) (fun i q hq hqi => ?_) hp2 hp
  · by_cases hE : q ∈ E
    · obtain rfl := C.puncture_unique q (.inr hE) i j (C.mem_nbhd hi) (C.mem_nbhd hj)
      simp
    · exact SourceCover.frameChange_fibreReading (hmem i q hi) (hmem j q hj)
        (fun he => hE ((hu₀.eq_puncture_iff q).1 he)) (u q)
  obtain ⟨ε, hε, -, hhigh, hfar⟩ := C.exists_end_side hv hq hqi
  obtain ⟨R₁, δ, hδ, D, hD⟩ := exists_reading_bounds hu₀ (e := e) h hJ hq hqi hε hhigh
  obtain ⟨R, hR⟩ := hfar R₁
  exact ⟨δ, hδ, R, D, fun a ha haR hT =>
    ⟨(hD a ha (hR a hT haR)).2.2.1, (hD a ha (hR a hT haR)).2.2.2⟩⟩

end IsCentre

end BorderedFloer.Isotopy
