/-
Twisted curves with a tautological map that a translation fixes.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Tautological
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Translate

/-!
# Twisted curves fixed by a translation

Only a twisted curve whose surface projection takes all its values in one generator has a
tautological map that a translation fixes.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.eq_zero_of_translate_eq`: only trivial curves are fixed.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- If the tautological map of a simple twisted curve is constant, all values of the surface
projection are in the generator at `-∞`. -/
theorem IsSimpleCurve.mem_of_tautological_const (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) (hc : ∀ z z', w z = w z') (q : X) : u q ∈ x.1 := by
  have := h.source.1
  have := h.source.2
  obtain ⟨w', hw', hpts, -, ⟨-, hx⟩, -, hy⟩ := h.exists_isTautological
  obtain rfl := hw.unique hw'
  have hext : ∀ z z' : ℂ, z ∈ closedBall (0 : ℂ) 1 → z' ∈ closedBall (0 : ℂ) 1 →
      diskExtension w z = diskExtension w z' := fun z z' hz hz' => by
    rw [diskExtension, dif_pos hz, diskExtension, dif_pos hz']
    exact hc _ _
  by_cases hq : q ∈ Pm ∪ Pp
  · rcases hq with hq | hq
    · exact h.asymptotic.1.2.subset ⟨q, hq, rfl⟩
    · refine (hx _).1 ?_
      rw [hext (-Complex.I) Complex.I (by simp) (by simp)]
      exact (hy _).2 (h.asymptotic.2.2.subset ⟨q, hq, rfl⟩)
  · have hre := h.strip q hq
    refine (hx _).1 ?_
    rw [hext (-Complex.I) _ (by simp) (StripDisc.stripMap_mem_closedBall (w := v q) hre)]
    have hp := (hpts ((v q).re, (v q).im) hre (u q)).2 ⟨q, hq, (Complex.re_add_im _).symm, rfl⟩
    rw [stripForm] at hp
    rwa [Complex.re_add_im] at hp

/-- **Only trivial curves are fixed by a translation.** -/
theorem IsSimpleCurve.eq_zero_of_translate_eq (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) (hne : ∃ q, u q ∉ x.1) {τ : ℝ}
    (hτ : FloerAnalysis.translate τ w = w) : τ = 0 := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  refine eq_zero_of_comp_diskShift_eq ?_ hτ
  by_contra hc
  push Not at hc
  obtain ⟨q, hq⟩ := hne
  exact hq (h.mem_of_tautological_const hw hc q)

end BorderedFloer.Isotopy
