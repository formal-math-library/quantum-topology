/-
The length distance of a space glued from metric pieces.
-/
import Canon.Lemmas.Geometry.Metric.GluedDistance

/-!
# The length distance of a glued space

Let metric spaces be mapped to a set `M`.  The infimum of the lengths of the chains of points with
consecutive ones in one piece is an extended distance on `M`, and a distance when any two points
are joined by a chain.

## Main definitions

* `Metric.Glued.pseudoEMetricSpace κ`: the extended distance.
* `Metric.Glued.pseudoMetricSpace κ h`: the distance, when all points are joined.

## Main results

* `Metric.Glued.edist_le_lengthDist`: it is the largest distance that does not stretch the pieces.
-/

noncomputable section

open scoped ENNReal

namespace Metric.Glued

variable {ι : Type*} {P : ι → Type*} [∀ i, MetricSpace (P i)] {M : Type*} (κ : ∀ i, P i → M)

/-- The extended length distance: the infimum of the lengths of the chains, `∞` without chains. -/
def lengthDist (y z : M) : ℝ≥0∞ := ⨅ (L : ℝ) (_ : Chain κ y z L), ENNReal.ofReal L

variable {κ} {y z w : M}

/-- The length distance is at most the length of a chain. -/
theorem lengthDist_le {L : ℝ} (h : Chain κ y z L) : lengthDist κ y z ≤ ENNReal.ofReal L :=
  iInf₂_le L h

/-- Within a piece the length distance is at most the distance. -/
theorem lengthDist_le_dist (i : ι) (p q : P i) :
    lengthDist κ (κ i p) (κ i q) ≤ ENNReal.ofReal (dist p q) :=
  lengthDist_le (by simpa using Chain.refl.step (κ := κ) i p q)

/-- The length distance is the largest one that does not stretch the pieces. -/
theorem edist_le_lengthDist (d : PseudoEMetricSpace M)
    (h : ∀ i (p q : P i), d.edist (κ i p) (κ i q) ≤ ENNReal.ofReal (dist p q)) (y z : M) :
    d.edist y z ≤ lengthDist κ y z := by
  refine le_iInf₂ fun L hL => ?_
  induction hL with
  | refl => exact (d.edist_self y).trans_le zero_le
  | step i p q hL ih =>
    rw [ENNReal.ofReal_add hL.nonneg dist_nonneg]
    exact (d.edist_triangle _ _ _).trans (add_le_add ih (h i p q))

/-- A number that is at most the length of every chain is at most the glued distance. -/
theorem le_gluedDist (h : ∃ L, Chain κ y z L) {c : ℝ} (hc : ∀ L, Chain κ y z L → c ≤ L) :
    c ≤ gluedDist κ y z :=
  le_csInf h hc

/-- Points whose glued distance is small are joined by a short chain. -/
theorem exists_chain_lt_of_gluedDist (hyz : ∃ L, Chain κ y z L) {c : ℝ}
    (h : gluedDist κ y z < c) : ∃ L < c, Chain κ y z L := by
  obtain ⟨L, hL, hLc⟩ := exists_lt_of_csInf_lt hyz h
  exact ⟨L, hLc, hL⟩

variable (κ)

/-- The glued space with the extended length distance. -/
abbrev pseudoEMetricSpace : PseudoEMetricSpace M where
  edist := lengthDist κ
  edist_self y := le_antisymm ((lengthDist_le .refl).trans_eq ENNReal.ofReal_zero) bot_le
  edist_comm y z := by
    refine le_antisymm ?_ ?_ <;> exact le_iInf₂ fun L hL => lengthDist_le hL.symm
  edist_triangle y z w := by
    rw [lengthDist.eq_def κ y z, ENNReal.iInf₂_add]
    refine le_iInf₂ fun L hL => ?_
    rw [lengthDist.eq_def κ z w, ENNReal.add_iInf₂]
    exact le_iInf₂ fun L' hL' => (lengthDist_le (hL.trans hL')).trans_eq
      (ENNReal.ofReal_add hL.nonneg hL'.nonneg)

/-- The glued space with the length distance, when any two points are joined by a chain. -/
abbrev pseudoMetricSpace (h : ∀ y z, ∃ L, Chain κ y z L) : PseudoMetricSpace M where
  dist := gluedDist κ
  dist_self := gluedDist_self
  dist_comm y z := by
    refine le_antisymm ?_ ?_ <;> exact le_gluedDist (h _ _) fun L hL => gluedDist_le hL.symm
  dist_triangle y z w := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨L, hL, hC⟩ := exists_chain_lt_of_gluedDist (h y z)
      (lt_add_of_pos_right (gluedDist κ y z) (half_pos hε))
    obtain ⟨L', hL', hC'⟩ := exists_chain_lt_of_gluedDist (h z w)
      (lt_add_of_pos_right (gluedDist κ z w) (half_pos hε))
    linarith [gluedDist_le (hC.trans hC')]

end Metric.Glued
