/-
The ramification of the projection of a twisted curve to the strip and the Euler characteristic.
-/
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Tautological

/-!
# Ramification of twisted curves

The projection of a twisted curve is a cover of the strip with `g` sheets, branched inside only, and
by Riemann–Hurwitz the source has Euler characteristic `g` less the ramification over the open
strip.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.fibre_bounds`: the sizes of the fibres.
* `BorderedFloer.Isotopy.IsSimpleCurve.eulerCharacteristic_eq`: Riemann–Hurwitz.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric DiscBranchedCover AlgebraicTopology

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

namespace IsSimpleCurve

/-- There are `g` punctures at the lower end. -/
theorem ncard_bot (h : IsSimpleCurve H J x y ρs Pm Pp E u v) : Pm.ncard = H.genus := by
  rw [← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2, CurveProjection.ncard_generator]

/-- No point of the closed strip has more than `g` preimages, those of the two lines have `g`,
and so have all but finitely many. -/
theorem fibre_bounds (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    (∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.Finite ∧ {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard ≤ H.genus) ∧
    (∀ w : ℂ, w.re = 0 ∨ w.re = 1 → {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus) ∧
    {w : ℂ | w.re ∈ Icc (0 : ℝ) 1 ∧ {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard ≠ H.genus}.Finite := by
  have := h.source.1
  have := h.source.2
  obtain ⟨d, hP, -, hle, hline, B, hB, hBd⟩ := h.isStripMap.exists_degree
  have hd : d = H.genus := by rw [← hP, h.ncard_bot]
  subst hd
  exact ⟨hle, hline, hB.subset fun w hw => by_contra fun hwB => hw.2 (hBd w hw.1 hwB)⟩

/-- **Riemann–Hurwitz.** The source, its punctures filled in, has Euler characteristic `g` less
the ramification over the open strip. -/
theorem eulerCharacteristic_eq (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    eulerCharacteristic X =
      (H.genus : ℤ) - ramification H.1 Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} := by
  have := h.source.1
  have := h.source.2
  exact eulerCharacteristic_eq_of_isStripMap h.isStripMap h.ncard_bot

end IsSimpleCurve

end BorderedFloer.Isotopy
