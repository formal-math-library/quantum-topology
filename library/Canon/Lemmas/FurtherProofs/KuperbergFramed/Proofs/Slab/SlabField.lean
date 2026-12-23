/-
The direction of a fan on both sides of one of its discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DirectionLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slab.FanField
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slab.TowardsDisc

/-!
# A direction to turn around near a disc of a fan

Near a disc of a fan, on both sides, the direction of the fan is a continuous field up to the
surface. There it is the normal which the first vector of a framing must avoid on its way.

## Main results

* `FurtherProofs.KuperbergFramed.exists_slabField`: the field and what it differs from.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT Canon.Chartwise
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) M}

/-- **Near a disc of a fan** there is a continuous field on both sides, the direction of the fan up
to the surface, which is neither the first vector of the framing nor the direction outwards and
towards the disc. -/
theorem exists_slabField (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F)
    (hp : IsSidePinned h σ γ χ δ F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : Continuous χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (he : IsMeridianChart (fun p => σ * h p) e)
    (hD : ∀ᶠ q in 𝓝ˢ (meridianDisc e),
      q ∈ Θ '' {v | 0 < σ * v 2} ↔ 0 < σ * h q ∧ q ∉ meridianDisc e)
    (hχD : Disjoint (χ '' startBall σ) (meridianDisc e)) :
    ∃ τ > 0, slab τ ⊆ e.source ∧ (∀ z ∈ slab τ, z.2 ≠ 0 → e z ∉ sideZeros γ χ σ) ∧
      ∃ W : ℂ × ℝ → VecThree, ContinuousOn W {z ∈ slab τ | ‖z.1‖ ≤ 1 ∧ z.2 ≠ 0} ∧
        ∀ z ∈ slab τ, ‖z.1‖ ≤ 1 → z.2 ≠ 0 → ‖W z‖ = 1 ∧ W z ≠ EuclideanSpace.single 0 1 ∧
          (∀ r : ℝ, 0 < r → W z ≠ r • towardsDisc F e z) ∧
          (h (e z) = 0 → W z = σ • unitNormal F h (e z)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨V, hV, hV0, hVc⟩ := exists_fanField hσ hF hh hreg hχ.continuousAt hΘ
  have hcχ : χ !₂[0, σ / 2, 0] ∈ χ '' startBall σ :=
    mem_image_of_mem χ (mem_closedBall_self (by norm_num))
  -- the points at which the framing is prescribed, off the disc
  let A : Set M := χ '' startBall σ ∪ (range (fun j => γ j 1) \ meridianDisc e)
  have hA : IsClosed A := ((isCompact_closedBall _ _).image hχ).isClosed.union
    ((finite_range _).subset sdiff_subset).isClosed
  have hgood : ∀ᶠ z in 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)), z ∈ e.source ∧ e z ∉ A ∧
      (e z ∈ Θ '' {v | 0 < σ * v 2} ↔ 0 < σ * h (e z) ∧ e z ∉ meridianDisc e) ∧
      (‖z.1‖ < 1 → z.2 ≠ 0 → ∀ v, 0 < σ * v 2 → Θ v = e z → ∀ r : ℝ, 0 < r →
        σ • fanVelocity F Θ v ≠ r • towardsDisc F e z) ∧
      (‖z.1‖ = 1 → ∀ s ∈ Icc (-1 : ℝ) 1, σ * fderiv ℝ (h ∘ e) z (z.1, s) < 0) := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨w₀, s₀⟩ ⟨hw₀, hs₀⟩
    obtain rfl : s₀ = 0 := hs₀
    have hz₀ : (w₀, (0 : ℝ)) ∈ e.source := he.disc_subset ⟨hw₀, rfl⟩
    have hzD : e (w₀, 0) ∈ meridianDisc e := ⟨_, ⟨hw₀, rfl⟩, rfl⟩
    have hec := e.continuousAt hz₀
    have hw1 := mem_closedBall_zero_iff.1 hw₀
    have hD' := hD.filter_mono (nhds_le_nhdsSet hzD)
    have hzA : e (w₀, 0) ∉ A := fun h1 => h1.elim (fun h2 => disjoint_left.1 hχD h2 hzD)
      fun h2 => h2.2 hzD
    have hs : ∀ᶠ z in 𝓝 (w₀, (0 : ℝ)), z ∈ e.source := e.open_source.mem_nhds hz₀
    refine hs.and ((hec.eventually (hA.isOpen_compl.mem_nhds hzA)).and
      ((hec.eventually hD').and ((eventually_fan_ne hσ hF hh hreg hχ.continuousAt hΘ he hw1 hD'
        fun h1 => hzA (.inl (h1 ▸ hcχ))).and ?_)))
    rcases hw1.lt_or_eq with hw | hw
    · filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds hw)] with z hz hz1
      exact absurd hz1 hz.ne
    · filter_upwards [eventually_fderiv_neg_rim hσ0 hh he hw (hreg _
        ((mul_eq_zero.1 ((he.eq_zero_iff _ hz₀).2 hw)).resolve_left hσ0))] with z hz _ using hz
  obtain ⟨U, hU, hDU, hUP⟩ := mem_nhdsSet_iff_exists.1 hgood
  obtain ⟨τ, hτ, hτU⟩ := exists_slab_subset hU hDU
  have hP := fun z (hz : z ∈ slab τ) => hUP (hτU τ le_rfl hz)
  have hoff : ∀ z ∈ slab τ, z.2 ≠ 0 → e z ∉ meridianDisc e := fun z hz hz2 hzD => by
    obtain ⟨x, hx, hxz⟩ := hzD
    exact hz2 (e.injOn (he.disc_subset hx) (hP z hz).1 hxz ▸ hx.2)
  have hzero : ∀ z ∈ slab τ, z.2 ≠ 0 → e z ∉ sideZeros γ χ σ := fun z hz hz2 h1 =>
    (hP z hz).2.1 (h1.elim (fun h2 => .inr ⟨h2, hoff z hz hz2⟩) .inl)
  have hin : ∀ z ∈ slab τ, ‖z.1‖ ≤ 1 → z.2 ≠ 0 → e z ∈ Θ '' {v | 0 < σ * v 2} ∧ ‖z.1‖ < 1 ∨
      h (e z) = 0 ∧ ‖z.1‖ = 1 := fun z hz hz1 hz2 => by
    rcases hz1.lt_or_eq with h1 | h1
    · exact .inl ⟨(hP z hz).2.2.1.2 ⟨(he.pos_iff z (hP z hz).1).2 h1, hoff z hz hz2⟩, h1⟩
    · exact .inr ⟨(mul_eq_zero.1 ((he.eq_zero_iff z (hP z hz).1).2 h1)).resolve_left hσ0, h1⟩
  refine ⟨τ, hτ, fun z hz => (hP z hz).1, hzero, fun z => σ • V (e z), ?_,
    fun z hz hz1 hz2 => ?_⟩
  · rintro z ⟨hz, hz1, hz2⟩
    refine (ContinuousWithinAt.comp (g := V) (t := Θ '' {v | 0 < σ * v 2} ∪ {p | h p = 0})
      (hVc _ ?_) (e.continuousAt (hP z hz).1).continuousWithinAt fun x hx =>
        (hin x hx.1 hx.2.1 hx.2.2).imp And.left And.left).const_smul σ
    refine (hin z hz hz1 hz2).imp And.left fun h1 => ⟨h1.1, fun h2 => ?_, fun j h2 => ?_⟩
    · exact hzero z hz hz2 (.inr (h2 ▸ hcχ))
    · exact hzero z hz hz2 (.inl ⟨j, h2.symm⟩)
  · rcases hin z hz hz1 hz2 with ⟨⟨v, hv, hvz⟩, h1⟩ | ⟨h0, h1⟩
    · have h2 := norm_pos_iff.2 (fanVelocity_ne_zero (F := F) (hΘ.2.2.2.1 v hv).1)
      have h3 : V (e z) = ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v := hvz ▸ hV v hv
      beta_reduce
      rw [h3]
      refine ⟨?_, fun h4 => ?_, fun r hr h4 => ?_, fun h4 => ?_⟩
      · rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne', hσ1, one_mul]
      · have h5 : σ * (‖fanVelocity F Θ v‖⁻¹ * fanVelocity F Θ v 0) = 1 := by
          simpa using congrArg (· 0) h4
        have h6 : σ * fanVelocity F Θ v 0 < ‖fanVelocity F Θ v‖ := hΘ.2.2.2.2.2.2.1 v hv
        rw [mul_left_comm, inv_mul_eq_one₀ h2.ne'] at h5
        exact h6.ne h5.symm
      · refine (hP z hz).2.2.2.1 h1 hz2 v hv hvz (‖fanVelocity F Θ v‖ * r) (mul_pos h2 hr) ?_
        rw [mul_smul, ← h4, smul_comm σ, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
      · have h5 := (he.pos_iff z (hP z hz).1).2 h1
        rw [h4, mul_zero] at h5
        exact absurd h5 (lt_irrefl 0)
    · have hN : gradVec F h (e z) ≠ 0 := gradVec_ne_zero (hreg _ h0)
      beta_reduce
      rw [hV0 _ h0]
      refine ⟨?_, fun h4 => ?_, fun r hr h4 => ?_, fun h4 => rfl⟩
      · rw [norm_smul, norm_unitNormal hN, hσ1, one_mul]
      · have h5 : σ * unitNormal F h (e z) 0 = 1 := by simpa using congrArg (· 0) h4
        have h6 : unitNormal F h (e z) 0 = σ := by
          rw [← one_mul (unitNormal F h (e z) 0), ← hσσ, mul_assoc, h5, mul_one]
        have h7 := (unitNormal_eq_iff hσ).1 h6
        exact hzero z hz hz2 (hp.mem _ h0 h7.1 h7.2)
      · have h5 := (hP z hz).2.2.2.2 h1 (-SignType.sign z.2) (by
          rcases lt_trichotomy z.2 0 with h | h | h <;> simp [h])
        rw [← inner_gradVec_meridian (F := F) he (hP z hz).1 (hh.mdifferentiableAt (by simp))] at h5
        have h6 := mul_neg_of_pos_of_neg hr h5
        rw [mul_left_comm, ← real_inner_smul_right] at h6
        have h7 : 0 < σ * inner ℝ (gradVec F h (e z)) (σ • unitNormal F h (e z)) := by
          rw [real_inner_smul_right, ← mul_assoc, hσσ, one_mul]
          nth_rw 1 [← norm_smul_unitNormal hN]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitNormal hN]
          simpa using hN
        rw [h4] at h7
        exact h7.not_gt h6

end FurtherProofs.KuperbergFramed
