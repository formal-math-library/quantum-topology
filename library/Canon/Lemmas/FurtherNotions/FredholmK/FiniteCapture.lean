import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact families of compact operators

A continuous family of compact operators over a compact space has its images near a subspace of
finite dimension.

## Main results

* `FurtherNotions.exists_orthonormal_capture`: finitely many orthonormal vectors capture the images.
-/

open scoped InnerProductSpace Topology

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The values of a continuous family of compact operators over a compact space on the unit ball
have a finite net. -/
lemma exists_finite_net {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {K : Y → E →L[ℂ] E}
    (hc : Continuous K) (hK : ∀ y, IsCompactOperator (K y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Set E, t.Finite ∧ ∀ y v, ‖v‖ ≤ 1 → ∃ w ∈ t, ‖K y v - w‖ < δ := by
  have h1 : ∀ y, ∃ t : Set E, t.Finite ∧
      ∀ᶠ y' in 𝓝 y, ∀ v, ‖v‖ ≤ 1 → ∃ w ∈ t, ‖K y' v - w‖ < δ := by
    intro y
    have hb : TotallyBounded (K y '' Metric.closedBall 0 1) :=
      ((hK y).isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
    obtain ⟨t, ht, hs⟩ := Metric.totallyBounded_iff.1 hb (δ / 2) (half_pos hδ)
    refine ⟨t, ht, ?_⟩
    have hev : ∀ᶠ y' in 𝓝 y, dist (K y') (K y) < δ / 2 :=
      Metric.tendsto_nhds.1 (hc.tendsto y) _ (half_pos hδ)
    refine hev.mono fun y' hy' v hv => ?_
    obtain ⟨w, hw, hd⟩ := Set.mem_iUnion₂.1 (hs ⟨v, by simpa using hv, rfl⟩)
    refine ⟨w, hw, ?_⟩
    have e1 : ‖K y' v - K y v‖ < δ / 2 := by
      rw [← sub_apply]
      refine ((K y' - K y).le_of_opNorm_le_of_le le_rfl hv).trans_lt ?_
      rwa [mul_one, ← dist_eq_norm]
    have e2 : ‖K y v - w‖ < δ / 2 := by rwa [← dist_eq_norm]
    calc ‖K y' v - w‖ = ‖(K y' v - K y v) + (K y v - w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < δ := by linarith
  choose t ht hev using h1
  obtain ⟨S, hS⟩ := isCompact_univ.elim_nhds_subcover
    (fun y => {y' | ∀ v, ‖v‖ ≤ 1 → ∃ w ∈ t y, ‖K y' v - w‖ < δ}) fun y _ => hev y
  refine ⟨⋃ y ∈ S, t y, S.finite_toSet.biUnion fun y _ => ht y, fun y v hv => ?_⟩
  obtain ⟨y₀, hy₀, hy⟩ := Set.mem_iUnion₂.1 (hS.2 (Set.mem_univ y))
  obtain ⟨w, hw, hd⟩ := hy v hv
  exact ⟨w, Set.mem_iUnion₂.2 ⟨y₀, hy₀, hw⟩, hd⟩

/-- **Finitely many orthonormal vectors capture a compact family of compact operators.** -/
theorem exists_orthonormal_capture {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {K : Y → E →L[ℂ] E} (hc : Continuous K) (hK : ∀ y, IsCompactOperator (K y)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (r : ℕ) (f : Fin r → E), Orthonormal ℂ f ∧
      ∀ y v, ‖K y v‖ ^ 2 ≤ ∑ i, ‖⟪f i, K y v⟫_ℂ‖ ^ 2 + δ * ‖v‖ ^ 2 := by
  obtain ⟨t, ht, hnet⟩ := exists_finite_net hc hK (Real.sqrt_pos.2 hδ)
  let V := Submodule.span ℂ t
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ ht
  let b := stdOrthonormalBasis ℂ V
  refine ⟨_, fun i => (b i : E), b.orthonormal.comp_linearIsometry V.subtypeₗᵢ, fun y v => ?_⟩
  have hb : ∀ w : E, ∑ i, ‖⟪(b i : E), w⟫_ℂ‖ ^ 2 = ‖V.starProjection w‖ ^ 2 := fun w => by
    rw [V.starProjection_apply, ← Submodule.coe_norm, ← b.sum_sq_norm_inner_right]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hp : ∀ w : E, ‖w‖ ^ 2 = ‖V.starProjection w‖ ^ 2 + ‖w - V.starProjection w‖ ^ 2 :=
    fun w => by
      rw [V.norm_sq_eq_add_norm_sq_starProjection w, V.starProjection_orthogonal]
      rfl
  have hm : ∀ w : E, ∀ z ∈ V, ‖w - V.starProjection w‖ ≤ ‖w - z‖ := fun w z hz => by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ (⟨z, hz⟩ : V)
  have h1 : ‖K y v - V.starProjection (K y v)‖ ≤ Real.sqrt δ * ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    set c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) with hc'
    have hcn : ‖c‖ = ‖v‖⁻¹ := by rw [hc', Complex.norm_real, norm_inv, norm_norm]
    obtain ⟨w, hw, hd⟩ := hnet y (c • v) (by rw [norm_smul, hcn, inv_mul_cancel₀ hv'.ne'])
    have h2 := (hm (K y (c • v)) w (Submodule.subset_span hw)).trans hd.le
    rw [map_smul, map_smul, ← smul_sub, norm_smul, hcn, inv_mul_le_iff₀ hv'] at h2
    rwa [mul_comm]
  rw [hb, hp (K y v)]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, Real.sq_sqrt hδ.le] at h3
  linarith

end FurtherNotions
