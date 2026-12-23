/-
Composable chords of neighbouring levels of a twisted curve lie on one sheet.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.CollisionChords
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.CurveOccupancy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.SheetLog

/-!
# Chords that become composed

If a chord of the lower of two nearby levels of a twisted curve ends where a chord of the upper one
begins, then between the levels both sheets run on the arc of this point.  An arc holds one point at
each height, so the two chords are on the same sheet.

## Main results

* `BorderedFloer.Isotopy.East.IsSheetLog.eq_of_composable`: one sheet.
-/

open scoped Manifold Topology Real

open Set Filter Metric HeegaardFloer SectorPuncture

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} {u : X → H.Surface} {σ σ' : ℂ → X} {R R' θ θ' : ℝ} {Q Q' : Finset ℝ}
  {c c' : ℝ → Fin (4 * k) × Fin (4 * k)} {g g' : ℂ → ℂ}

namespace IsSheetLog

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- **Composable chords of nearby levels are on one sheet.** -/
theorem eq_of_composable {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {v : X → ℂ}
    (hc : IsSimpleCurve H J x y ρs Pm Pp E u v) {t : ℝ} (hσ : IsSheet Pm Pp v t R σ)
    (hσ' : IsSheet Pm Pp v t R σ') (h : IsSheetLog H.1 u σ R θ Q c g)
    (h' : IsSheetLog H.1 u σ' R θ' Q' c' g') {q q' : ℝ} (hq : q ∈ Q) (hq' : q' ∈ Q')
    (hlt : q < q') (hnone : ∀ r ∈ Q, q < r → q' ≤ r) (hnone' : ∀ r ∈ Q', r < q' → r ≤ q)
    (hcomp : (c q).2 = (c' q').1)
    (hsrc : ∀ s : ℝ, |s| < R → u (σ s) ∈ H.endChart.source ∧ u (σ' s) ∈ H.endChart.source)
    (hE : ∀ s : ℝ, q < s → s < q' → σ s ∉ E ∧ σ' s ∉ E) :
    ∃ s : ℝ, |s| < R ∧ σ s = σ' s := by
  set s := (q + q') / 2 with hs
  have h1 : q < s := by rw [hs]; linarith
  have h2 : s < q' := by rw [hs]; linarith
  have hsR : |s| < R := abs_lt.2 ⟨by linarith [(abs_lt.1 (h.2.2.2 q hq).1).1],
    by linarith [(abs_lt.1 (h'.2.2.2 q' hq').1).2]⟩
  have hsD : (s : ℂ) ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    ⟨by simpa using hsR, by simp⟩
  obtain ⟨hP, hv⟩ := hσ.lifts _ hsD
  obtain ⟨hP', hv'⟩ := hσ'.lifts _ hsD
  have hval : eastPoint t s = 1 + ((t + s : ℝ) : ℂ) * Complex.I := by
    simp [eastPoint]; ring
  obtain ⟨e, e'⟩ := hE s h1 h2
  refine ⟨s, hsR, (hc.monotone (t + s)).2.2 (Z.matching (c q).2)
    ⟨fun e₁ => e₁.elim hP e, hv.trans hval,
      h.mem_arc_above hq h1 hsR (fun r hr hqr => h2.trans_le (hnone r hr hqr)) (hsrc s hsR).1⟩
    ⟨fun e₁ => e₁.elim hP' e', hv'.trans hval, ?_⟩⟩
  rw [hcomp]
  exact h'.mem_arc_below hq' h2 hsR (fun r hr hrq => (hnone' r hr hrq).trans_lt h1) (hsrc s hsR).2

end IsSheetLog

end BorderedFloer.Isotopy.East
