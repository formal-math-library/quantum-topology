/-
Connections on a cylinder which tend exponentially to their limits.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Class
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection

/-!
# Exponential limits

Two connections on the cylinder over a closed manifold whose difference decays exponentially at both
ends are near each other: their difference is bounded and square-integrable.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.isNear_of_exp`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [BoundarylessManifold I N] {n : ℕ} {T : MetricFrame I N n}
  {F : QuaternionBundle T} {A B : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}

/-- **Connections whose difference decays exponentially** are near each other. -/
theorem QuaternionBundle.isNear_of_exp (hA : F.cylinder.IsConnection A)
    (hB : F.cylinder.IsConnection B) {K δ R : ℝ} (hδ : 0 < δ)
    (h : ∀ t y, R ≤ |t| → ‖A (t, y) - B (t, y)‖ ≤ K * Real.exp (-δ * |t|)) :
    T.cylinder.IsNear A B := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hs := hA.1.sub hB.1
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := N))).exists_bound_of_continuousOn hs.continuous_norm.continuousOn
  set K' := max K (C * Real.exp (δ * R))
  have key (p : ℝ × N) : ‖A p - B p‖ ≤ K' * Real.exp (-δ * |p.1|) := by
    rcases le_total R |p.1| with hp | hp
    · exact (h p.1 p.2 hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have h1 := hC p ⟨abs_le.1 hp, mem_univ _⟩
      rw [norm_norm] at h1
      refine (h1.trans ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right ((norm_nonneg _).trans h1) (Real.one_le_exp ?_)
      nlinarith
  refine ⟨?_, K', fun p => (key p).trans (mul_le_of_le_one_right ((norm_nonneg _).trans
    ((key (0, p.2)).trans_eq (by simp))) (Real.exp_le_one_iff.2 ?_))⟩
  · have h1 : MemLp (fun t : ℝ => K' * Real.exp (-δ * |t|)) 2 := by
      refine MemLp.const_mul ?_ K'
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine (FarTopology.InstantonClosed.Cylinder.integrable_exp_neg_abs_time
        (mul_pos two_pos hδ)).congr (ae_of_all _ fun t => ?_)
      beta_reduce
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [T.volume_cylinder]
    exact (h1.comp_fst T.volume).of_le hs.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun p => (key p).trans (le_abs_self _))
  · nlinarith [abs_nonneg p.1]

end FurtherProofs.InstantonKnot
