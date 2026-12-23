import Canon.Lemmas.Geometry.Metric.GluedDistance
import Canon.Published2.Metric.Glued

/-!
# The distance of a space glued from metric pieces

The official chains `Published2.Metric.IsChain` and the distance `Published2.Metric.gluedEDist` take
pieces with infinite distances and have lengths in `[0, ∞]`.  `Metric.Glued.Chain` and
`Metric.Glued.gluedDist` are about metric spaces and have real lengths.  For metric spaces the
chains are the same.  The distances agree where a chain exists; without one the official distance
is `∞` and the real number is `0`.

## Main results

* `Published2.Links.Metric.isChain_ofReal_iff`: the chains are the same.
* `Published2.Links.Metric.toReal_gluedEDist`: the distances agree.
-/

open scoped ENNReal
open Metric.Glued (Chain gluedDist)

namespace Published2.Links.Metric

variable {ι M : Type*} {X : ι → Type*}

/-- A step may be added at the end of a chain. -/
theorem isChain_snoc [∀ i, PseudoEMetricSpace (X i)] {κ : ∀ i, X i → M} {L : ℝ≥0∞} {y z : M} (i : ι)
    (p q : X i) (h : Published2.Metric.IsChain κ L y z) (hp : z = κ i p) :
    Published2.Metric.IsChain κ (L + edist p q) y (κ i q) := by
  induction h with
  | nil =>
    rw [hp, zero_add]
    simpa using (Published2.Metric.IsChain.nil (φ := κ) (κ i q)).cons i p q
  | cons j a b _ ih =>
    rw [add_assoc]
    exact (ih hp).cons j a b

variable [∀ i, MetricSpace (X i)] {κ : ∀ i, X i → M} {y z : M}

/-- The official chains between two points, with their lengths. -/
theorem isChain_iff {L : ℝ≥0∞} :
    Published2.Metric.IsChain κ L y z ↔ ∃ l, Chain κ y z l ∧ ENNReal.ofReal l = L := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0, .refl, ENNReal.ofReal_zero⟩
    | cons i p q _ ih =>
      obtain ⟨l, h, rfl⟩ := ih
      refine ⟨_, (Chain.step i p q .refl).trans h, ?_⟩
      rw [zero_add, ENNReal.ofReal_add dist_nonneg h.nonneg, edist_dist]
  · rintro ⟨l, h, rfl⟩
    induction h with
    | refl => simpa using Published2.Metric.IsChain.nil y
    | step i p q h ih =>
      rw [ENNReal.ofReal_add h.nonneg dist_nonneg, ← edist_dist]
      exact isChain_snoc i p q ih rfl

/-- **The two notions of a chain agree** for pieces that are metric spaces. -/
theorem isChain_ofReal_iff {L : ℝ} (hL : 0 ≤ L) :
    Published2.Metric.IsChain κ (ENNReal.ofReal L) y z ↔ Chain κ y z L := by
  refine isChain_iff.trans ⟨?_, fun h => ⟨L, h, rfl⟩⟩
  rintro ⟨l, h, hl⟩
  rwa [← (ENNReal.ofReal_eq_ofReal_iff h.nonneg hL).1 hl]

/-- **The two glued distances agree** for pieces that are metric spaces: the real number is the
official distance, or `0` where this is infinite. -/
theorem toReal_gluedEDist : (Published2.Metric.gluedEDist κ y z).toReal = gluedDist κ y z := by
  have h : Published2.Metric.gluedEDist κ y z = sInf {L | Published2.Metric.IsChain κ L y z} :=
    sInf_eq_iInf.symm
  rw [h, ENNReal.toReal_sInf _ fun L hL => ?_, gluedDist]
  · congr 1
    ext l
    constructor
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨l, hl, rfl⟩ := isChain_iff.1 hL
      rwa [ENNReal.toReal_ofReal hl.nonneg]
    · exact fun h => ⟨_, isChain_iff.2 ⟨l, h, rfl⟩, ENNReal.toReal_ofReal h.nonneg⟩
  · obtain ⟨l, -, rfl⟩ := isChain_iff.1 hL
    exact ENNReal.ofReal_ne_top

end Published2.Links.Metric
