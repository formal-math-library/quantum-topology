/-
A chart of a surface changes outside a ball such that its image contains the ball of a bend.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendRoom
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ChangeChart

/-!
# Room for a bend in a given chart

A chart which straightens a surface is kept near its unit ball and changed outside, so that its
image contains the ball in which the surface is bent.

## Main result

* `FurtherProofs.KuperbergFramed.exists_isSurfaceChart_eventuallyEq`: the new chart.
-/

open Set Filter Metric Kuperberg Manifold
open Canon.BirthModel (Space flat)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {ψ : OpenPartialHomeomorph M Space}

/-- **Room for a bend in a given chart.** A chart of the surface is kept near its unit ball and
changed outside, so that its image contains the ball of a bend. -/
theorem exists_isSurfaceChart_eventuallyEq (hχ : IsSurfaceChart o h χ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall 0 128 ⊆ ψ.target)
    (hs : ∀ y ∈ closedBall (0 : Space) 128,
      SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y))
    {K : Set M} (hK : IsClosed K) (hψK : Disjoint ψ.source K)
    (hχK : Disjoint (χ '' closedBall 0 1) K) (hχψ : Disjoint ψ.source (χ '' closedBall 0 1))
    (hcomp : ψ.symm 0 ∈ connectedComponentIn ({p | h p = 0} \ K) (χ 0)) :
    ∃ χ', IsSurfaceChart o h χ' ∧ (∀ᶠ v in 𝓝ˢ (closedBall 0 1), χ' v = χ v) ∧
      Disjoint (range χ') K ∧ ψ.symm '' closedBall 0 64 ⊆ range χ' := by
  have hsub : closedBall (0 : Space) 64 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  obtain ⟨χ₁, hχ₁, h0, hχ₁K, hrange⟩ :=
    exists_isSurfaceChart_of_mem_component o hh hreg hψ hball hs hK hψK hcomp
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := hχ.2.2.1.isLocalDiffeomorph hχ.1
  -- a larger ball off the closed set and the ball of the bend
  obtain ⟨R, hR, hoff⟩ : ∃ R > 1, ∀ v, ‖v‖ ≤ R → χ v ∉ K ∪ ψ.symm '' closedBall 0 64 := by
    have hU : IsOpen (χ ⁻¹' (K ∪ ψ.symm '' closedBall 0 64)ᶜ) :=
      (hK.union ((isCompact_closedBall _ _).image_of_continuousOn
        (ψ.continuousOn_symm.mono hsub)).isClosed).isOpen_compl.preimage hχ.1.continuous
    obtain ⟨δ, hδ, hsub'⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      |>.exists_cthickening_subset_open hU fun v hv => by
        rintro (hv' | ⟨y, hy, e⟩)
        · exact disjoint_left.1 hχK (mem_image_of_mem χ hv) hv'
        · exact disjoint_left.1 hχψ (ψ.map_target (hsub hy)) (e ▸ mem_image_of_mem χ hv)
    rw [cthickening_closedBall hδ.le zero_le_one] at hsub'
    exact ⟨δ + 1, by linarith, fun v hv => hsub' (mem_closedBall_zero_iff.2 hv)⟩
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hr0 : 0 < r := one_pos.trans hr
  -- the two charts agree on a small ball after an isotopy
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨfix, hΨs, he⟩ := exists_isotopy_of_surfaceCharts hχ hχ₁ h0
  obtain ⟨ρ, hρ, hball'⟩ := Metric.eventually_nhds_iff_ball.1 he
  have hc : 0 < min 1 (ρ / (2 * r)) := lt_min one_pos (by positivity)
  -- the small ball is enlarged
  obtain ⟨Ξ, hΞ, hΞ0, hΞfix, hray, hin⟩ :=
    exists_chartShrink hloc hχ.2.1 hc (min_le_left _ _) hr0 hrR
  set c := min 1 (ρ / (2 * r))
  let T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := (Ξ 1).trans (Ψ 1)
  have hT : o.Preserves o T :=
    (Orientation.preserves_of_diffeomorph_family o Ψ hΨ (Diffeomorph.ext hΨ0) 1).comp
      (Orientation.preserves_of_diffeomorph_family o Ξ hΞ (Diffeomorph.ext hΞ0) 1)
      ((Ψ 1).contMDiff.mdifferentiable (by simp)) ((Ξ 1).contMDiff.mdifferentiable (by simp))
  have hTs (p : M) : SignType.sign (h (T p)) = SignType.sign (h p) := by
    refine (hΨs 1 (Ξ 1 p)).trans ?_
    by_cases hp : p ∈ χ '' closedBall 0 R
    · obtain ⟨v, -, rfl⟩ := hp
      obtain ⟨a, ha, e⟩ := hray 1 v
      rw [e, hχ.2.2.2, hχ.2.2.2, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos ha, one_mul]
    · rw [hΞfix 1 p hp]
  have hTfix : ∀ p ∈ K ∪ ψ.symm '' closedBall 0 64, T p = p := fun p hp => by
    have hp' : p ∉ χ '' closedBall 0 R := by
      rintro ⟨v, hv, rfl⟩
      exact hoff v (mem_closedBall_zero_iff.1 hv) hp
    refine (congrArg (Ψ 1) (hΞfix 1 p hp')).trans (hΨfix 1 p fun h => hp' (image_mono ?_ h))
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall hR.le)
  obtain ⟨h1, h2, h3, h4⟩ := isSurfaceChart_comp_smul hχ₁ hc
  refine ⟨fun v => T.symm (χ₁ (c • v)), ⟨T.symm.contMDiff.comp h1, T.symm.injective.comp h2,
    (hT.of_inverse T.apply_symm_apply (T.contMDiff.mdifferentiable (by simp))
      (T.symm.contMDiff.mdifferentiable (by simp))).comp h3
        (T.symm.contMDiff.mdifferentiable (by simp)) (h1.mdifferentiable (by simp)), fun v => ?_⟩,
    ?_, disjoint_left.2 ?_, fun x hx => ?_⟩
  · rw [← h4, ← hTs, T.apply_symm_apply]
  · filter_upwards [isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball hr)] with v hv
    rw [mem_ball_zero_iff] at hv
    have hcv : c • v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le]
      calc c * ‖v‖ ≤ ρ / (2 * r) * r :=
            mul_le_mul (min_le_right _ _) hv.le (norm_nonneg v) (by positivity)
        _ = ρ / 2 := by field_simp
        _ < ρ := half_lt_self hρ
    have e : T (χ v) = χ₁ (c • v) := (congrArg (Ψ 1) (hin v hv.le)).trans (hball' _ hcv).symm
    rw [← e, T.symm_apply_apply]
  · rintro _ ⟨v, rfl⟩ hv
    have e := hTfix _ (.inl hv)
    rw [T.apply_symm_apply] at e
    exact disjoint_left.1 hχ₁K (mem_range_self (c • v)) (e ▸ hv)
  · obtain ⟨v, rfl⟩ := hrange hx
    refine ⟨c⁻¹ • v, ?_⟩
    simp only [smul_inv_smul₀ hc.ne']
    nth_rw 1 [← hTfix _ (.inr hx)]
    exact T.symm_apply_apply _

end FurtherProofs.KuperbergFramed
