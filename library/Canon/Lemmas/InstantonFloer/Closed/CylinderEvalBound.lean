/-
The derivatives of a cylinder function along a line of connections are bounded.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation
import Canon.Lemmas.InstantonFloer.Closed.HolonomyWeightBound

/-!
# Cylinder functions have bounded derivatives

All derivatives of a cylinder function along a direction `b` with values of norm at most `1` are
bounded, with no condition on the connection.

## Main results

* `InstantonFloer.Closed.CylinderData.exists_bound_iteratedDeriv_eval`.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **The derivatives of a cylinder function are bounded.** -/
theorem CylinderData.exists_bound_iteratedDeriv_eval (D : CylinderData M) (j : ℕ) :
    ∃ K, ∀ A b, IsConnection A → IsConnection b → HasCBound e 0 1 b →
      |_root_.iteratedDeriv j (fun s : ℝ => D.eval e (A + s • b)) 0| ≤ K := by
  set L := 2 * Real.pi + 1 with hL
  have hπ := Real.pi_pos
  set q : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun k p => D.q k p.1 p.2 with hqdef
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k) := D.contMDiff_q
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 with hK
  have hμK : ∀ y ∉ K, D.μ y = 0 := fun y hy => hμ y <| by
    rw [hK, mem_closedBall_zero_iff, not_le] at hy
    linarith
  -- the bound on the integrand
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ A b, IsConnection A → IsConnection b →
      HasCBound e 0 1 b → ∀ y ∈ K,
        |_root_.iteratedDeriv j (fun s : ℝ => D.h (loopHolonomy e L q (A + s • b) y)) 0| ≤ C := by
    rcases isEmpty_or_nonempty (Fin D.l) with hl | ⟨⟨k₀⟩⟩
    · refine ⟨|D.h 0|, abs_nonneg _, fun A b _ _ _ y _ => ?_⟩
      rw [show (fun s : ℝ => D.h (loopHolonomy e L q (A + s • b) y)) = fun _ => D.h 0 from
        funext fun s => by rw [Subsingleton.elim (loopHolonomy e L q (A + s • b) y) 0],
        iteratedDeriv_const]
      split_ifs <;> simp
    have hspeed : ∀ k c, ∃ S, ∀ t ∈ Icc (-L) L ×ˢ K, ‖loopSpeed e (q k) c t‖ ≤ S := fun k c =>
      (isCompact_Icc.prod (isCompact_closedBall 0 1)).exists_bound_of_continuousOn
        (contDiff_loopSpeed e (hq k) c).continuous.continuousOn
    choose S hS using hspeed
    set S₀ : ℝ := ∑ k, ∑ c, |S k c|
    have hF : ContDiff ℝ ∞ fun v : (ℍ[ℝ] × ℍ[ℝ]) × (Fin D.l → ℍ[ℝ] × ℍ[ℝ]) =>
        D.h fun k => (v.2 k).1 * star (v.2 k).2 := D.contDiff_h.comp <| contDiff_pi.2 fun k => by
      have hk : ContDiff ℝ ∞ fun v : (ℍ[ℝ] × ℍ[ℝ]) × (Fin D.l → ℍ[ℝ] × ℍ[ℝ]) => v.2 k :=
        (contDiff_apply ℝ (ℍ[ℝ] × ℍ[ℝ]) k).comp contDiff_snd
      exact hk.fst.mul (LinearTransport.contDiff_quaternion_star.comp hk.snd)
    obtain ⟨C, hC0, hC⟩ :=
      exists_norm_iteratedFDeriv_comp_loopArg_le e hF hq (le_refl L) k₀ 0 j (4 * L * S₀)
    refine ⟨C, hC0, fun A b hA hb hb1 y hy => ?_⟩
    have h := hC A b (0, y) 1 hA hb (by rw [abs_zero]; linarith) one_pos
      (fun k i h1 h2 => absurd h1 (by omega)) (fun k i hi => ?_) 0 le_rfl
    · rw [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h
      exact h
    · obtain rfl : i = 0 := by omega
      have hI : LinearTransport.loopIntegral L 0 (loopPullback e (q k) b) y ≤ 2 * L * S₀ := by
        refine (intervalIntegral.integral_mono_on (by linarith)
          (((contDiff_loopPullback e (hq k) hb).continuous_iteratedFDeriv
            (mod_cast le_top)).norm.comp (by fun_prop) |>.intervalIntegrable _ _)
          (intervalIntegrable_const (μ := volume) (c := S₀)) fun σ hσ => ?_).trans_eq ?_
        · simp only [norm_iteratedFDeriv_zero, loopPullback]
          refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun c _ => ?_)
            (Finset.single_le_sum (f := fun k => ∑ c, |S k c|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
          rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (by simpa [OrientedFrame.iteratedDeriv] using hb1 [] le_rfl c (q k (σ, y)))).trans
              ((hS k c (σ, y) ⟨hσ, hy⟩).trans (le_abs_self _))
        · rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      rw [pow_zero, one_mul]
      calc _ ≤ 2 * L * S₀ + 2 * L * S₀ := add_le_add hI hI
        _ = 4 * L * S₀ := by ring
  -- the derivatives under the integral sign
  refine ⟨C, fun A b hA hb hb1 => ?_⟩
  set F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    D.h (loopHolonomy e L q (A + p.1 • b) p.2) * D.μ p.2 with hF
  have hline := contDiff_loopHolonomy_line e L hq hA hb
  have hFc : ContDiff ℝ ∞ F := (D.contDiff_h.comp hline).mul (D.contDiff_μ.comp contDiff_snd)
  have hev : (fun s : ℝ => D.eval e (A + s • b)) = fun s => ∫ y, F (s, y) := funext fun s =>
    D.eval_eq_loopHolonomy e L fun a => ⟨(hA a).1.add
      ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := s)).smul (hb a).1),
      fun x => by simp [(hA a).2 x, (hb a).2 x]⟩
  rw [hev, PlaneIntegral.iteratedDeriv_integral volume hFc (isCompact_closedBall 0 1)
    (fun s y hy => by simp [hF, hμK y hy]) j 0, ← Real.norm_eq_abs]
  have hμi : Integrable D.μ := D.contDiff_μ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) hμK)
  suffices hb' : ∀ y, ‖_root_.iteratedDeriv j (fun r => F (r, y)) 0‖ ≤ C * D.μ y by
    calc _ ≤ ∫ y, C * D.μ y := norm_integral_le_of_norm_le (hμi.const_mul C) (ae_of_all _ hb')
      _ = C := by rw [integral_const_mul, D.integral_μ, mul_one]
  intro y
  rw [show (fun r => F (r, y)) = fun r => D.h (loopHolonomy e L q (A + r • b) y) * D.μ y from rfl,
    iteratedDeriv_mul_const_field, Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.nonneg_μ y)]
  by_cases hy : y ∈ K
  · exact mul_le_mul_of_nonneg_right (hC A b hA hb hb1 y hy) (D.nonneg_μ y)
  · simp [hμK y hy]

end InstantonFloer.Closed
