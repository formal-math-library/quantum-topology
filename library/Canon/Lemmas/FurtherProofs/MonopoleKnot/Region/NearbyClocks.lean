/-
Numbers of trajectories with clocks which agree near their zeros.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.NearbyConditions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Subset
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.MovingCondition

/-!
# Clocks near their zeros

A clock is a condition on the fields on a cylinder with values in a vector space.  Only the zeros of
a clock matter for the number of trajectories, and its values near them.

## Main results

* `FurtherProofs.MonopoleKnot.CountedDatum.isRegular_iff_of_eq`: regular zeros of two clocks.
* `FurtherProofs.MonopoleKnot.CountedDatum.clockEntries_congr`: the numbers for two clocks.
-/

open scoped Topology
open Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

namespace CountedDatum

variable {N : CountedDatum} {s t : N.CriticalClass} {b : (ℝ × N.Slice → PairSpace) → ℝ}

omit [FiniteDimensional ℝ Φ] in
/-- **Conditions which agree near their zeros** are regular at the same zeros. -/
theorem isRegular_iff_of_eq {h c : (ℝ × N.Slice → PairSpace) → Φ}
    (hc : N.spinc.theory.IsCondition fun _ : Unit => c) {r : ℝ} (hr : 0 < r)
    (hch : ∀ v, ‖c v‖ < r → h v = c v) {z : Unit × (ℝ × N.Slice → PairSpace)}
    (hz : N.spinc.theory.IsField z.2) (h0 : c z.2 = 0) :
    (((N.family Unit).problem fun _ => h).IsRegular z ↔
      ((N.family Unit).problem fun _ => c).IsRegular z) ∧
    ((N.family Unit).problem fun _ => h).linearization z =
      ((N.family Unit).problem fun _ => c).linearization z := by
  have h1 : ((N.family Unit).problem fun _ => h).IsLinearization z =
      ((N.family Unit).problem fun _ => c).IsLinearization z := by
    refine funext fun L => propext (Problem.isLinearization_iff_of_eventually rfl rfl hz hc ?_)
    change ∀ᶠ y in 𝓝 (c z.2), ∀ (_ : Unit) A, c A = y → h A = y
    rw [h0]
    exact eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy _ A hA =>
      (hch A (by simpa [hA] using hy)).trans hA
  rw [Problem.IsRegular, Problem.linearization, h1]
  exact ⟨.rfl, rfl⟩

variable (hb : N.spinc.theory.IsCondition fun _ : Unit => b)

include hb

/-- **Conditions which agree near their zeros** give the same number of trajectories. -/
theorem clockEntries_congr {h c : (ℝ × N.Slice → PairSpace) → Φ}
    (hh : N.spinc.theory.IsCondition fun _ : Unit => h)
    (hc : N.spinc.theory.IsCondition fun _ : Unit => c) {r : ℝ} (hr : 0 < r)
    (hch : ∀ v, ‖c v‖ < r → h v = c v) (h0 : ∀ {z}, N.IsTrajectoryOfIndex s t (finrank ℝ Φ) z →
      b (N.pathEquiv (0, z)) < 0 → h (N.pathEquiv (0, z)) = 0 → c (N.pathEquiv (0, z)) = 0) :
    N.clockEntries h b s t = N.clockEntries c b s t := by
  have ho := N.isCoherent_normalSigns.isInvariant (SliceDatum.limits s t)
  have h1 {C : (ℝ × N.Slice → PairSpace) → Φ} {z} (hz : z ∈ ((N.family Unit).problem
      fun _ => C).solutions {z | z.2 ∈ withLimits N.cylinder.toEnd (SliceDatum.limits s t) ∧
        b z.2 < 0}) : z ∈ (N.family Unit).solutions
          (withLimits N.cylinder.toEnd (SliceDatum.limits s t)) :=
    ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2.1⟩
  refine Problem.count_congr (fun z hz w hw => ho.sgn_eq hh (h1 hz) (h1 hw))
    (fun z hz w hw => ho.sgn_eq hc (h1 hz) (h1 hw)) (fun z hz hzr => ?_) fun z hz hzr => ?_
  · obtain ⟨w, hw, hzw⟩ := N.isRegular.exists_isTrajectoryOfIndex hh (x := SliceDatum.limits s t)
      (d := 0) ⟨hz.1, hz.2.1, hzr.hasDimension⟩
    rw [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero, zero_add] at hw
    have h2 : c z.2 = 0 := by
      rw [hc.eq_of_isGaugeEquivalent () hz.1.isField hzw]
      refine h0 hw ?_ ?_
      · rw [← hb.eq_of_isGaugeEquivalent () hz.1.isField hzw]
        exact hz.2.2
      · rw [← hh.eq_of_isGaugeEquivalent () hz.1.isField hzw]
        exact hz.1.condition_eq_zero
    obtain ⟨h3, h4⟩ := isRegular_iff_of_eq hc hr hch hz.1.isField h2
    exact ⟨z, ⟨⟨hz.1.isField, hz.1.equation_eq_zero, h2⟩, hz.2⟩, rfl,
      N.spinc.theory.equivalence.refl _, h3.1 hzr, congrArg _ h4.symm⟩
  · have h2 : c z.2 = 0 := hz.1.condition_eq_zero
    exact ⟨z, ⟨⟨hz.1.isField, hz.1.equation_eq_zero, (hch z.2 (by rwa [h2, norm_zero])).trans h2⟩,
      hz.2⟩, rfl, N.spinc.theory.equivalence.refl _,
        (isRegular_iff_of_eq hc hr hch hz.1.isField h2).1.2 hzr⟩

end CountedDatum

end FurtherProofs.MonopoleKnot
