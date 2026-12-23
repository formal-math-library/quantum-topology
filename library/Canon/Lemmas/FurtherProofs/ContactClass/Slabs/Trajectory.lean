/-
Trajectories between the bands are closed.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Exit
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Orbit

/-!
# Trajectories are closed

The parts of the trajectories of the Liouville field in a closed set of directions that lie beyond a
given size are closed in the compact part of the disc with bands, if these trajectories run between
the bands.

## Main results

* `FurtherProofs.ContactClass.isClosed_setOf_hasDirection`: the part is closed.
-/

open Set Function Filter Complex Topology FarFloer.Contact.BandedDisc ContactClass
open scoped Manifold ContDiff Real

namespace FurtherProofs.ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- The contraction is continuous across the middle of a band. -/
theorem continuousAt_contraction_abs {t : ℝ} (ht : |t| < 5) :
    ContinuousAt (fun t => contraction |t|) t := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [ContinuousAt, abs_zero]
    refine continuousWithinAt_contraction_zero.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun t => abs_nonneg t⟩)
    simpa using (continuous_abs (G := ℝ)).tendsto 0
  · exact (hasDerivAt_contraction (abs_pos.2 h0) ht).continuousAt.comp continuous_abs.continuousAt

/-- **Trajectories between the bands are closed** in the compact part of the disc with bands. -/
theorem isClosed_setOf_hasDirection (B : BandedPlane e Y) {K : Set Real.Angle} (hK : IsClosed K)
    (hKd : ∀ k : Fin (2 * d), ((π * k / d : ℝ) : Real.Angle) ∉ K) {v : ℝ} (hv : 0 < v) :
    IsClosed {q | 0 ≤ B.height q ∧
      ∃ y' v', HasDirection B q y' v' ∧ (y' : Real.Angle) ∈ K ∧ v ≤ v'} := by
  refine isClosed_of_closure_subset fun q hq => ?_
  have h0 : 0 ≤ B.height q := (isClosed_le continuous_const
    B.contMDiff_height.continuous).closure_subset (closure_mono (fun _ h => h.1) hq)
  replace hq := (mem_closure_iff_frequently.1 hq).mono fun _ h => h.2
  refine ⟨h0, ?_⟩
  rcases B.exists_eq_of_nonneg h0 with ⟨ζ, hζ, rfl⟩ | ⟨i, z, hz, -, rfl⟩
  · rw [← (B.isLocalDiffeomorphAt_disc ζ (by linarith)).map_nhds_eq', frequently_map] at hq
    have h1 : ∃ᶠ ξ in 𝓝 ζ, (ξ.arg : Real.Angle) ∈ K ∧ v ≤ normSq ξ := by
      refine (hq.and_eventually (continuous_normSq.continuousAt.eventually
        (gt_mem_nhds hζ))).mono fun ξ ⟨⟨y', v', h, hyy, hvv⟩, hξ⟩ => ?_
      have hξ0 : ξ ≠ 0 := fun h0 => not_hasDirection_disc (h0 ▸ h)
      obtain ⟨h1, h2⟩ := (hasDirection_disc hξ0 hξ).unique h
      exact ⟨h1 ▸ hyy, hvv.trans_eq h2.symm⟩
    have h2 : v ≤ normSq ζ := by
      by_contra! h2
      exact h1 ((continuous_normSq.continuousAt.eventually (gt_mem_nhds h2)).mono
        fun ξ hξ h => h.2.not_gt hξ)
    have hζ0 : ζ ≠ 0 := normSq_pos.1 (hv.trans_le h2)
    refine ⟨_, _, hasDirection_disc hζ0 hζ, ?_, h2⟩
    by_contra h3
    exact h1 (((continuousAt_arg_coe_angle hζ0).eventually (hK.isOpen_compl.mem_nhds h3)).mono
      fun ξ hξ h => hξ h.1)
  · have hz5 : ∀ {z : ℂ}, z ∈ band d → |z.im| < 5 := fun h => by linarith [h.2]
    rw [← (B.isLocalDiffeomorphAt_strip i z hz).map_nhds_eq', frequently_map] at hq
    obtain ⟨b, hb⟩ : ∃ b : Bool, ∃ᶠ w in 𝓝 z, sideSign b * w.im = |w.im| ∧
        ((π * (e (i, b) : ℕ) / d + contraction |w.im| * (sideSign b * w.re) : ℝ) : Real.Angle) ∈ K ∧
          v ≤ exitSize |w.im| := by
      rw [← frequently_exists]
      refine (hq.and_eventually ((isOpen_band d).mem_nhds hz)).mono
        fun w ⟨⟨y', v', h, hyy, hvv⟩, hw⟩ => ?_
      obtain ⟨b, hb⟩ := exists_sideSign_mul_eq w.im
      obtain ⟨h1, h2⟩ := (hasDirection_strip hw
        (fun h0 => not_hasDirection_strip hw h0 h) hb).unique h
      exact ⟨b, hb, h1 ▸ hyy, hvv.trans_eq h2.symm⟩
    have hc : ContinuousAt (fun w : ℂ => ((π * (e (i, b) : ℕ) / d +
        contraction |w.im| * (sideSign b * w.re) : ℝ) : Real.Angle)) z :=
      Real.Angle.continuous_coe.continuousAt.comp (continuousAt_const.add
        (((continuousAt_contraction_abs (hz5 hz)).comp continuous_im.continuousAt).mul
          (continuous_const.mul continuous_re).continuousAt))
    have h1 : ((π * (e (i, b) : ℕ) / d + contraction |z.im| * (sideSign b * z.re) : ℝ) :
        Real.Angle) ∈ K := by
      by_contra h1
      exact hb ((hc.eventually (hK.isOpen_compl.mem_nhds h1)).mono fun w hw h => hw h.2.1)
    have h2 : z.im ≠ 0 := fun h2 => by
      rw [h2, abs_zero, contraction_zero, zero_mul, add_zero] at h1
      exact hKd _ h1
    have h3 : sideSign b * z.im = |z.im| := by
      by_contra h3
      refine hb ((ContinuousAt.eventually_ne (g := fun w : ℂ => sideSign b * w.im - |w.im|) (y := 0)
        (by fun_prop) (sub_ne_zero.2 h3)).mono fun w hw h => hw (sub_eq_zero.2 h.1))
    refine ⟨_, _, hasDirection_strip hz h2 h3, h1, ?_⟩
    by_contra! h4
    have h5 : ContinuousAt (fun w : ℂ => exitSize |w.im|) z :=
      ContinuousAt.comp (f := fun w : ℂ => |w.im|)
        (hasDerivAt_exitSize (abs_pos.2 h2) (hz5 hz)).continuousAt
        (continuous_abs.comp continuous_im).continuousAt
    exact hb ((h5.eventually (gt_mem_nhds h4)).mono fun w hw h => h.2.2.not_gt hw)

end FurtherProofs.ContactClass
