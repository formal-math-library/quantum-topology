/-
Maps that do not stretch short segments of an orthoscheme complex.
-/
import Canon.Geometry.Metric.OrthoschemeComplex
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Maps that are short on the segments near a point

A broken line between two points near `x` that is little longer than their distance stays near
`x`. So a map that does not stretch the segments in simplices near `x` does not increase the
distances of the points nearer to `x`.

## Main results

* `Geometry.OrthoschemeComplex.edist_le_edist_of_segments`: the bound on the smaller ball.
-/

open scoped ENNReal

namespace Geometry.OrthoschemeComplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}
  {Y : Type*} [PseudoEMetricSpace Y]

/-- A segment is at least as long as the distance of its ends. -/
theorem edist_le_stepLength (p q : OrthoschemeComplex K rank) : edist p q ≤ stepLength p q :=
  iInf_le_of_le [] le_rfl

/-- A map that does not stretch the segments near `x` does not stretch the broken lines that
stay there. -/
theorem edist_le_brokenLength_of_segments {φ : OrthoschemeComplex K rank → Y}
    {x : OrthoschemeComplex K rank} {R : ℝ≥0∞}
    (h : ∀ p q, edist x p ≤ R → edist x q ≤ R →
      (∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t) →
      edist (φ p) (φ q) ≤ ENNReal.ofReal (coordDist p q))
    (l : List (OrthoschemeComplex K rank)) {p q : OrthoschemeComplex K rank}
    (hl : edist x p + brokenLength p l q ≤ R) : edist (φ p) (φ q) ≤ brokenLength p l q := by
  classical
  have step : ∀ p q, edist x p + stepLength p q ≤ R → edist (φ p) (φ q) ≤ stepLength p q :=
    fun p q hpq => by
      have hq : edist x q ≤ R :=
        (edist_triangle x p q).trans ((add_le_add le_rfl (edist_le_stepLength p q)).trans hpq)
      by_cases ht : ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t
      · rw [stepLength, if_pos ht]
        exact h p q (le_self_add.trans hpq) hq ht
      · rw [stepLength, if_neg ht]
        exact le_top
  induction l generalizing p with
  | nil => exact step p q hl
  | cons s l ih =>
    rw [brokenLength] at hl ⊢
    have hs : edist x p + stepLength p s ≤ R :=
      (add_le_add le_rfl le_self_add).trans hl
    refine (edist_triangle _ (φ s) _).trans (add_le_add (step p s hs) (ih ?_))
    refine le_trans ?_ hl
    rw [← add_assoc]
    exact add_le_add
      ((edist_triangle x p s).trans (add_le_add le_rfl (edist_le_stepLength p s))) le_rfl

/-- **A map that does not stretch the segments within `R` of `x` does not increase the distance
of two points `p`, `q` with `d(x, p) + d(p, q) < R`.** -/
theorem edist_le_edist_of_segments {φ : OrthoschemeComplex K rank → Y}
    {x : OrthoschemeComplex K rank} {R : ℝ≥0∞}
    (h : ∀ p q, edist x p ≤ R → edist x q ≤ R →
      (∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t) →
      edist (φ p) (φ q) ≤ ENNReal.ofReal (coordDist p q))
    {p q : OrthoschemeComplex K rank} (hpq : edist x p + edist p q < R) :
    edist (φ p) (φ q) ≤ edist p q := by
  refine le_iInf fun l => ?_
  rcases le_total (edist x p + brokenLength p l q) R with hl | hl
  · exact edist_le_brokenLength_of_segments h l hl
  obtain ⟨l', hl'⟩ : ∃ l', edist x p + brokenLength p l' q < R := by
    by_contra hne
    push Not at hne
    refine not_le.2 hpq ?_
    show R ≤ edist x p + lengthDist p q
    rw [lengthDist, ENNReal.add_iInf]
    exact le_iInf hne
  refine (edist_le_brokenLength_of_segments h l' hl'.le).trans ?_
  have hfin : edist x p ≠ ⊤ := fun e => by simp [e] at hpq
  exact (ENNReal.add_le_add_iff_left hfin).1 (hl'.le.trans hl)

end Geometry.OrthoschemeComplex
