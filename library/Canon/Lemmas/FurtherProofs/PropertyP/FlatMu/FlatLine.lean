/-
Lines of connections through a flat connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionBound

/-!
# Lines through a flat connection

## Main results

* `FurtherProofs.PropertyP.norm_le_of_hasDerivAt`: derivatives of functions of which one bounds
  the other.
* `FurtherProofs.PropertyP.exists_norm_curvature_add_smul_le`: the curvature near a flat
  connection.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Derivatives of functions with the value zero, of which one bounds the other. -/
theorem norm_le_of_hasDerivAt {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → V} {g : ℝ → W} {f' : V} {g' : W}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    {C δ K : ℝ} (h : ∀ r ∈ Ioo (0 : ℝ) 1, ‖f r‖ ≤ ‖g r‖ + C * (r * δ + r ^ 2 * K)) :
    ‖f'‖ ≤ ‖g'‖ + C * δ := by
  have h1 : Tendsto (fun r : ℝ => r⁻¹ • f r) (𝓝[>] 0) (𝓝 f') := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hf).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun r hr => (mem_Ioi.1 hr).ne')
    simpa [hf0] using this
  have h2 : Tendsto (fun r : ℝ => r⁻¹ • g r) (𝓝[>] 0) (𝓝 g') := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hg).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun r hr => (mem_Ioi.1 hr).ne')
    simpa [hg0] using this
  have h3 : Tendsto (fun r : ℝ => ‖r⁻¹ • g r‖ + C * (δ + r * K)) (𝓝[>] 0)
      (𝓝 (‖g'‖ + C * (δ + 0 * K))) :=
    h2.norm.add (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const K).const_add δ
      |>.const_mul C)
  rw [zero_mul, add_zero] at h3
  refine le_of_tendsto_of_tendsto h1.norm h3 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hr0 : 0 < r⁻¹ := inv_pos.2 hr.1
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le]
  refine (mul_le_mul_of_nonneg_left (h r hr) hr0.le).trans_eq ?_
  rw [mul_add, mul_left_comm r⁻¹ C]
  congr 2
  field_simp [hr.1.ne']

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {B a : Fin 3 → N → ℍ[ℝ]} {δ : ℝ}

/-- The curvature near a flat connection. -/
theorem exists_norm_curvature_add_smul_le [CompactSpace N] (hB : IsConnection I q B)
    (hB0 : ∀ i j y, curvature he B i j y = 0) (ha : IsConnection I q a)
    (hδ : ∀ i j y, ‖covExtDeriv he B a i j y‖ ≤ δ) : ∃ K, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → ∀ i j y,
      ‖curvature he (B + r • a) i j y‖ ≤ r * δ + r ^ 2 * K := by
  have h1 : ∀ i, ∃ K, ∀ y, ‖a i y‖ ≤ K := fun i => by
    obtain ⟨K, hK⟩ := (isCompact_range (ha i).1.continuous.norm).bddAbove
    exact ⟨K, fun y => hK ⟨y, rfl⟩⟩
  choose K hK using h1
  refine ⟨2 * (∑ i, |K i|) ^ 2, by positivity, fun r hr i j y => ?_⟩
  have h2 : ∀ i, ‖a i y‖ ≤ ∑ i, |K i| := fun i => (hK i y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  have hd : ∀ k l, frameDeriv e k (r • a l) y = r • frameDeriv e k (a l) y := fun k l =>
    frameDeriv_clm_apply e k (r • ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((ha l).1.mdifferentiable (by simp) y)
  have h3 : covExtDeriv he B (r • a) i j y = r • covExtDeriv he B a i j y := by
    simp only [covExtDeriv, extDeriv, Pi.smul_apply, hd, Ring.lie_def, smul_sub, smul_add,
      Finset.smul_sum, smul_comm r, mul_smul_comm, smul_mul_assoc]
  have h4 : ‖⁅a i y, a j y⁆‖ ≤ 2 * (∑ i, |K i|) ^ 2 := by
    rw [Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul (h2 i) (h2 j) (norm_nonneg _) ((norm_nonneg _).trans (h2 i))]
  rw [curvature_add he (a := r • a) (fun i => (hB i).1.mdifferentiable (by simp) y)
    fun i => ((ha i).1.mdifferentiable (by simp) y).const_smul r, hB0, zero_add, h3]
  have h5 : ⁅(r • a) i y, (r • a) j y⁆ = r ^ 2 • ⁅a i y, a j y⁆ := by
    simp only [Pi.smul_apply, Ring.lie_def, smul_mul_smul_comm, ← sq, smul_sub]
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg (sq_nonneg r)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hδ i j y) hr)
    (mul_le_mul_of_nonneg_left h4 (sq_nonneg r))

end FurtherProofs.PropertyP
