import Canon.Lemmas.Quantum.Lattice.PathTerms
import Canon.Published.QuantumLattice.AdmissibleFamily

/-!
# Admissible families of interactions: the two definitions agree

The conditions on a path of interactions of finite range are written twice in the library. The
distance of the sites is a function `ρ` in `Quantum.Lattice.IsAdmissibleFamily`, where a term
vanishes as soon as two of its sites have distance more than `R`, and it is the distance of a metric
space in `Published.QuantumLattice.IsAdmissibleFamily`, where the terms on sets of diameter more
than `R` vanish. For the distance of a metric space and a range `R ≥ 0` this is the same; a negative
range makes a difference for the term of the empty set alone.

## Main results

* `Published.Links.AdmissibleFamily.isAdmissibleFamily_iff`: the comparison for `R ≥ 0`.
* `Published.Links.AdmissibleFamily.isAdmissibleFamily_iff_and`: the comparison for all `R`.
* `Published.Links.AdmissibleFamily.exists_isAdmissibleFamily_and_not`: an example for `R < 0`.
-/

open Quantum.Lattice Set

namespace Published.Links.AdmissibleFamily

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {R C : ℝ}

omit [DecidableEq V] in
/-- A finite set has diameter more than `R` when two of its points have distance more than `R`, and
also when it is empty and `R` is negative. -/
theorem lt_diam_iff (X : Finset V) : R < Metric.diam (X : Set V) ↔
    (∃ x ∈ X, ∃ y ∈ X, R < dist x y) ∨ X = ∅ ∧ R < 0 := by
  constructor
  · intro h
    rcases X.eq_empty_or_nonempty with rfl | hX
    · exact .inr ⟨rfl, by simpa using h⟩
    · refine .inl ?_
      by_contra! hR
      exact h.not_ge (Metric.diam_le_of_forall_dist_le_of_nonempty hX hR)
  · rintro (⟨x, hx, y, hy, h⟩ | ⟨rfl, h⟩)
    · exact h.trans_le (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy)
    · simpa using h

/-- **The two definitions of an admissible family for any range `R`**: the condition
`Published.QuantumLattice.IsAdmissibleFamily` is `Quantum.Lattice.IsAdmissibleFamily` for the
distance of the metric space, together with the vanishing of the terms of the empty set if `R` is
negative. -/
theorem isAdmissibleFamily_iff_and {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} :
    Published.QuantumLattice.IsAdmissibleFamily R C Φ ↔
      Quantum.Lattice.IsAdmissibleFamily dist R C Φ ∧
        (R < 0 → ∀ s ∈ Icc (0 : ℝ) 1, Φ s ∅ = 0) := by
  constructor
  · exact fun h => ⟨⟨h.isSelfAdjoint,
      fun s hs X hX => h.eq_zero s hs X ((lt_diam_iff X).2 (.inl hX)),
      h.contDiffOn, h.norm_le, h.norm_derivWithin_le⟩,
      fun hR s hs => h.eq_zero s hs ∅ ((lt_diam_iff ∅).2 (.inr ⟨rfl, hR⟩))⟩
  · rintro ⟨h, h0⟩
    refine ⟨h.isSelfAdjoint, fun s hs X hX => ?_, h.contDiffOn, h.norm_le, h.norm_deriv_le⟩
    rcases (lt_diam_iff X).1 hX with hX | ⟨rfl, hR⟩
    exacts [h.eq_zero_of_lt s hs X hX, h0 hR s hs]

/-- **The two definitions of an admissible family agree**: for a metric space of sites and a range
`R ≥ 0` the conditions `Quantum.Lattice.IsAdmissibleFamily` and
`Published.QuantumLattice.IsAdmissibleFamily` are equivalent. -/
theorem isAdmissibleFamily_iff (hR : 0 ≤ R) {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} :
    Quantum.Lattice.IsAdmissibleFamily dist R C Φ ↔
      Published.QuantumLattice.IsAdmissibleFamily R C Φ := by
  simp [isAdmissibleFamily_iff_and, hR.not_gt]

/-- For a negative range the two definitions differ: a constant term of the empty set is admissible
for `Quantum.Lattice.IsAdmissibleFamily` and not for
`Published.QuantumLattice.IsAdmissibleFamily`. -/
theorem exists_isAdmissibleFamily_and_not (hR : R < 0) : ∃ Φ : ℝ → ∀ X : Finset V, VolumeOp d X,
    Quantum.Lattice.IsAdmissibleFamily dist R 1 Φ ∧
      ¬Published.QuantumLattice.IsAdmissibleFamily R 1 Φ := by
  refine ⟨fun _ X => if X = ∅ then 1 else 0, ⟨fun s _ X => ?_, ?_, fun X => contDiffOn_const,
    fun s _ X => ?_, fun s _ X => ?_⟩, fun h => ?_⟩
  · split_ifs
    exacts [IsSelfAdjoint.one (VolumeOp d X), IsSelfAdjoint.zero (VolumeOp d X)]
  · rintro s - X ⟨x, hx, -⟩
    exact if_neg (Finset.ne_empty_of_mem hx)
  · split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · simp
  · simp [derivInteraction]
  · have h0 := (isAdmissibleFamily_iff_and.1 h).2 hR 0 (by simp)
    simp at h0

end Published.Links.AdmissibleFamily
