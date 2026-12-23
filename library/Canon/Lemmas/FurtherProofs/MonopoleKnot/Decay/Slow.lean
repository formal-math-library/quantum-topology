/-
Trajectories of monopoles with little energy are slow in all norms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Main
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Velocity

/-!
# Slow trajectories

The velocity of a trajectory of monopoles near a time is bounded in every order by the energy near
this time, with one constant for all trajectories that are bounded at some time near it.  For
otherwise there would be a sequence of trajectories for which it fails; in suitable gauges a
subsequence converges, and its velocities are bounded.

## Main result

* `FurtherProofs.MonopoleKnot.exists_pathNormNat_velocity_le_localEnergy`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- **Little energy makes a trajectory slow in all norms.** -/
theorem exists_pathNormNat_velocity_le_localEnergy (k : ℕ) (E R : ℝ) : ∃ C : ℝ,
    ∀ (z : ℝ → MonopoleFloer.Field Y) (t : ℝ), IsFlowOn he u (fun _ => q) (Icc (t - 2) (t + 3)) z →
    localEnergy e z t ≤ E → (∃ s ∈ Icc (t - 1) (t + 2), fieldNorm e k (z s) ≤ R) →
      pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤ C * √(localEnergy e z t) := by
  by_contra! hcon
  choose z t hz hE hs hlt using fun n : ℕ => hcon n
  choose s hs hsR using hs
  -- the translates
  set x : ℕ → ℝ → MonopoleFloer.Field Y := fun n r => z n (r + t n) with hx
  have hxz (n : ℕ) : IsFlowOn he u (fun _ => q) (Icc (-2) 3) (x n) :=
    ((hz n).shift (t n)).mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hxE (n : ℕ) : localEnergy e (x n) 0 = localEnergy e (z n) (t n) := by
    rw [hx, localEnergy_shift, zero_add]
  have hi (x : ℝ → MonopoleFloer.Field Y) (hxs : IsSmoothFamily x) {a b : ℝ} (ha : -2 ≤ a)
      (hab : a ≤ b) (hb : b ≤ 3) :
      ∫ r in a..b, fieldNorm e 0 (timeDeriv 1 x r) ^ 2 ≤ localEnergy e x 0 := by
    refine intervalIntegral.integral_mono_interval (by linarith) hab (by linarith)
      (ae_of_all _ fun r => sq_nonneg _) ?_
    exact (continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hxs 1)
      0).intervalIntegrable _ _
  -- a subsequence converges in suitable gauges
  obtain ⟨φ, hφ, g, hg, w, hw, hlim⟩ := (isTameFamily_const he hu hu0 hq).exists_tendsToPath he hu
    hu0 (J := Icc (-1) 2) isClosed_Icc ordConnected_Icc (nonempty_Icc.2 (by norm_num))
    (E := fun _ _ => E) (z := x) (fun n => (hxz n).1) fun a ha b hb hab => Eventually.of_forall
      fun n => ⟨(hxz n).mono (Icc_subset_Icc (by linarith [ha.1]) (by linarith [hb.2])),
        (hi _ (hxz n).1 (by linarith [ha.1]) (by linarith) (by linarith [hb.2])).trans
          ((hxE n).trans_le (hE n))⟩
  set X : ℕ → ℝ → MonopoleFloer.Field Y := fun n r => gaugeField he u (g n) (x (φ n) r) with hX
  have hn := contMDiff_direction he u hu hu0
  have hXz (n : ℕ) : IsFlowOn he u (fun _ => q) (Icc (-1) 2) (X n) :=
    ((hxz (φ n)).mono (Icc_subset_Icc (by norm_num) (by norm_num))).gaugeField hu hu0 (hg n)
      fun _ _ x hx => apply_gaugeField_of_isTame hq hu0 hn (hg n) hx
  obtain ⟨A, hA⟩ := hlim.exists_pathNormNat_timeDeriv_le hu hu0 hq hw hXz k
  -- the transforms are bounded
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc (-1 : ℝ) 2, fieldNorm e k (X n r) ≤ M := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 2)
      (continuous_fieldNorm_sq he hw k).continuousOn
    refine ⟨1 + √B, (hlim.eventually_fieldNorm_le he (fun n => (hXz n).1) hw (a := -1) (b := 2)
      (by norm_num) (by norm_num) (by norm_num) k one_pos).mono fun n h r hr => ?_⟩
    have h1 := isSmoothField_slice (hXz n).1 r
    have h2 := isSmoothField_slice hw r
    have h3 := fieldNorm_add_le he k (x := X n r - w r) ⟨h1.1.sub h2.1, h1.2.sub h2.2⟩ h2
    rw [sub_add_cancel] at h3
    exact h3.trans (add_le_add (h r hr) (Real.le_sqrt_of_sq_le ((le_abs_self _).trans (hB r hr))))
  obtain ⟨C, hC⟩ := exists_pathNormNat_turnField_le (he := he) hu hu0 k (max R M)
  obtain ⟨n, hn1, hn2⟩ := (hM.and ((tendsto_natCast_atTop_atTop.comp
    hφ.tendsto_atTop).eventually_ge_atTop (|C| * |A|))).exists
  set G : Y → ℂ := fun y => (g n y)⁻¹ with hG
  have hGg : G ∈ gaugeGroup Y := inv_mem_gaugeGroup (hg n)
  have hr : s (φ n) - t (φ n) ∈ Icc (-1 : ℝ) 2 :=
    ⟨by linarith [(hs (φ n)).1], by linarith [(hs (φ n)).2]⟩
  have hg1 : (fun y => g n y * G y) = fun _ => 1 := funext fun y =>
    mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [(hg n).2 y]))
  have h1 : gaugeField he u G (X n (s (φ n) - t (φ n))) = z (φ n) (s (φ n)) := by
    refine (gaugeField_gaugeField hu0 hGg (hg n) _).trans ?_
    rw [hg1, gaugeField_one]
    exact congrArg (z (φ n)) (sub_add_cancel _ _)
  have h2 := hC G hGg (X n (s (φ n) - t (φ n))) (isSmoothField_slice (hXz n).1 _)
    ((hn1 _ hr).trans (le_max_right _ _)) (by rw [h1]; exact (hsR _).trans (le_max_left _ _))
      (timeDeriv 1 (X n)) (MonopoleFloer.isSmoothFamily_timeDeriv (hXz n).1 1)
  have h3 : (fun r => turnField he u G (timeDeriv 1 (X n) r)) =
      fun r => timeDeriv 1 (z (φ n)) (t (φ n) + r) := by
    funext r
    have h4 := turnField_inv (he := he) hu0 hGg (timeDeriv 1 (x (φ n)) r)
    simp only [hG, inv_inv] at h4
    rw [hX, timeDeriv_gaugeField he (g n) (hxz (φ n)).1, h4, hx, timeDeriv_shift, add_comm]
  have h4 : ∫ r in (-1)..2, fieldNorm e 0 (timeDeriv 1 (X n) r) ^ 2 ≤
      localEnergy e (z (φ n)) (t (φ n)) := by
    simp only [hX, timeDeriv_gaugeField he (g n) (hxz (φ n)).1, fieldNorm_zero_turnField hu0 (hg n)]
    exact (hi _ (hxz (φ n)).1 (by norm_num) (by norm_num) (by norm_num)).trans_eq (hxE (φ n))
  rw [h3] at h2
  refine (hlt (φ n)).not_ge (h2.trans ?_)
  calc C * pathNormNat e k (timeDeriv 1 (X n))
      ≤ |C| * pathNormNat e k (timeDeriv 1 (X n)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
    _ ≤ |C| * (|A| * √(localEnergy e (z (φ n)) (t (φ n)))) := by
        refine mul_le_mul_of_nonneg_left ((hA n).trans ?_) (abs_nonneg C)
        exact mul_le_mul (le_abs_self A) (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _) (abs_nonneg A)
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hn2 (Real.sqrt_nonneg _)

end FurtherProofs.MonopoleKnot
