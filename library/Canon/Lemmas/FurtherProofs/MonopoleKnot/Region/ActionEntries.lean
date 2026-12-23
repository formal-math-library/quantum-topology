/-
The map `U` as a number of trajectories with a clock.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Functions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockEntries

/-!
# The map `U` and trajectories with a clock

The map `U` counts the trajectories of index two on which a generic section of the line bundle of a
basepoint vanishes at time zero.  They are the trajectories with a clock in each region which
contains them.

## Main result

* `FurtherProofs.MonopoleKnot.CountedDatum.exists_clockEntries_eq_integralCut`
-/

open scoped ComplexConjugate
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.CountedDatum

open InstantonKnot

/-- **The map `U` as a number of solutions with a condition.** -/
theorem exists_clockEntries_eq_integralCut {N : CountedDatum} (A : PhaseAtlas N.frame) {p : N.Slice}
    {τ : MonopoleFloer.Field N.Slice → ℂ} (hτ : N.IsBasepointFactor p A.character τ)
    (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}) :
    ∃ f, N.IsEquivariantFunction A.character f ∧
      (∀ {c}, N.IsOnTrajectory 2 c →
        ‖τ c * f c - σ.1 (blowUp N.frame c)‖ ≤ 3 / 4 * ‖σ.1 (blowUp N.frame c)‖) ∧
      ∀ {b : (ℝ × N.Slice → PairSpace) → ℝ}, (N.spinc.theory.IsCondition fun _ : Unit => b) →
      ∀ {g}, N.IsEquivariantFunction A.character g → ∀ {s t}, (∀ {z},
        N.IsTrajectoryOfIndex s t 2 z → (b (N.pathEquiv (0, z)) < 0 → g (z 0) ≠ 0) ∧
          (σ.1 (blowUp N.frame (z 0)) = 0 → b (N.pathEquiv (0, z)) < 0)) →
      let h v := f (N.neck.slice v 0) * conj (g (N.neck.slice v 0))
      (∀ {z}, N.IsTrajectoryOfIndex s t 2 z → b (N.pathEquiv (0, z)) < 0 →
        h (N.pathEquiv (0, z)) = 0 →
          ((N.family Unit).problem fun _ => h).IsRegular ((), N.pathEquiv (0, z))) ∧
        N.clockEntries h b s t =
          frameSign Complex.basisOneI * integralCut N.orientation σ s t := by
  obtain ⟨f, g₀, hf, hg₀, h, hfσ, hz⟩ := N.isRegular.exists_isCutFunction σ.2 hτ
  refine ⟨f, hf, hfσ _, fun {b} hb g hg s t hgb => ?_⟩
  have h1 {z} (hz : N.IsTrajectoryOfIndex s t 2 z) (h0 : f (z 0) = 0) :
      b (N.pathEquiv (0, z)) < 0 := by
    obtain ⟨x, y, hx, hy, hxy, h2⟩ := id hz
    refine (hgb hz).2 ((eq_zero_iff_of_norm_sub_le (hfσ (z 0)
      ⟨x, y, z, hx.isGenerator, hy.isGenerator, hxy, h2.le, rfl⟩)).1 ?_)
    rw [h0, mul_zero]
  obtain ⟨h2, h3⟩ := h.number_mul_conj_eq (by norm_num) N.isRegular hτ hf hg₀ hg
    (N.hasOfficialCutSigns hτ hf hg₀ h) (N.isCoherent_normalSigns.isInvariant _) hb
      (s := s) (t := t) fun hz => ⟨(hgb hz).1, h1 hz⟩
  refine ⟨fun {z} hz' hbz h0 => h2 hz' ?_, h3.trans (congrArg _ ?_)⟩
  · beta_reduce at h0
    rw [SliceDatum.slice_pathEquiv] at h0
    exact (mul_eq_zero.1 h0).resolve_right ((map_ne_zero _).2 ((hgb hz').1 hbz))
  · exact ((if_neg fun h => s.notMem_stableClasses h.1).trans (hz.signedCount_eq N.isRegular
      σ.2.1 (hτ.isBasepointSection hf) N.orientation s t)).symm

end FurtherProofs.MonopoleKnot.CountedDatum
