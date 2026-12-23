/-
Small terms which are not negative do not change the spectral flow.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.KernelGap
import Canon.Lemmas.FurtherProofs.PropertyP.Index.JumpingFunction

/-!
# Small terms which are not negative

Let `T` be a symmetric operator with compact resolvent, which may have a kernel, and let `K` be a
bounded symmetric operator which is small and not negative.  Then the kernel of `T + K` consists of
the elements of the kernel of `T` on which `K` vanishes.  So there is no spectral flow from `T + δ`,
for a small positive number `δ`, to `T + K` if it has no kernel.

## Main results

* `FurtherProofs.PropertyP.exists_forall_apply_eq_zero`: the kernel.
* `FurtherProofs.PropertyP.exists_forall_boundedFlow_eq_zero`: the flow.
-/

open Set AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- A symmetric operator which is not negative is bounded by its quadratic form. -/
theorem norm_sq_le_mul_inner {K : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) (hK0 : ∀ v, 0 ≤ ⟪K v, v⟫)
    {μ : ℝ} (hμ : 0 < μ) (hKμ : ‖K‖ ≤ μ) (v : 𝓗) : ‖K v‖ ^ 2 ≤ μ * ⟪K v, v⟫ := by
  have h1 := hK0 (μ • v - K v)
  have h2 : ⟪K (K v), K v⟫ ≤ μ * ‖K v‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((K.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hKμ (norm_nonneg _))) (norm_nonneg _)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, hK (K v) (μ • v), map_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h1
  nlinarith

variable [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- **The kernel of the sum** with a small term which is not negative. -/
theorem exists_forall_apply_eq_zero (hT : CompactResolvent j T) : ∃ μ > 0, ∀ K ∈ symmOps 𝓗,
    (∀ v, 0 ≤ ⟪K v, v⟫) → ‖K‖ ≤ μ → ∀ x, perturbed j T K x = 0 → K (j x) = 0 := by
  obtain ⟨C, hC, hTC⟩ := exists_norm_le_of_orthogonal_ker hT
  refine ⟨(C + 1)⁻¹, by positivity, fun K hK hK0 hKμ x hx => ?_⟩
  have h0 : T x = -K (j x) := eq_neg_of_add_eq_zero_left hx
  have h1 : ∀ v, T v = 0 → ⟪j v, T x⟫ = 0 := fun v hv => by
    rw [← hT.symm, hv, inner_zero_left]
  obtain ⟨y, hy, hy0⟩ := hT.exists_apply_eq h1
  have h2 : ⟪K (j x), j x⟫ = ⟪K (j x), j y⟫ := by
    have h3 := h1 (x - y) (by rw [map_sub, hy, sub_self])
    rw [h0, inner_neg_right, neg_eq_zero, real_inner_comm, map_sub, inner_sub_right] at h3
    exact sub_eq_zero.1 h3
  have h3 := hTC y hy0
  rw [hy, h0, norm_neg] at h3
  have h4 := norm_sq_le_mul_inner hK hK0 (by positivity) hKμ (j x)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), h2] at h4
  have h5 := real_inner_le_norm (K (j x)) (j y)
  have h6 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (K (j x)))
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (K (j x))])

/-- **There is no flow** from a small positive number to a small term which is not negative. -/
theorem exists_forall_boundedFlow_eq_zero (hT : CompactResolvent j T) : ∃ μ > 0, ∀ δ ∈ Ioc 0 μ,
    Function.Injective (perturbed j T (δ • ContinuousLinearMap.id ℝ 𝓗)) ∧
      ∀ K ∈ symmOps 𝓗, (∀ v, 0 ≤ ⟪K v, v⟫) → ‖K‖ ≤ μ → Function.Injective (perturbed j T K) →
        boundedFlow j T (δ • ContinuousLinearMap.id ℝ 𝓗) K = 0 := by
  obtain ⟨μ, hμ, h⟩ := exists_forall_apply_eq_zero hT
  refine ⟨μ, hμ, fun δ hδ => ?_⟩
  set Z := δ • ContinuousLinearMap.id ℝ 𝓗
  have hZv : ∀ v, Z v = δ • v := fun v => rfl
  have hZ : Z ∈ symmOps 𝓗 := fun v w => by
    rw [hZv, hZv, real_inner_smul_left, real_inner_smul_right]
  have hZ0 : ∀ v, ⟪Z v, v⟫ = δ * ‖v‖ ^ 2 := fun v => by
    rw [hZv, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hZμ : ‖Z‖ ≤ μ := ContinuousLinearMap.opNorm_le_bound _ hμ.le fun v => by
    rw [hZv, norm_smul, Real.norm_of_nonneg hδ.1.le]
    exact mul_le_mul_of_nonneg_right hδ.2 (norm_nonneg v)
  have hZi : Function.Injective (perturbed j T Z) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have h1 := h Z hZ (fun v => by rw [hZ0]; exact mul_nonneg hδ.1.le (sq_nonneg _)) hZμ x hx
    exact hT.injective (((smul_eq_zero.1 h1).resolve_left hδ.1.ne').trans (map_zero _).symm)
  refine ⟨hZi, fun K hK hK0 hKμ hKi => boundedFlow_eq_zero hT hZ hK fun t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · rwa [lineMap_apply_one]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hinner : ∀ v, ⟪lineMap Z K t v, v⟫ = (1 - t) * (δ * ‖v‖ ^ 2) + t * ⟪K v, v⟫ := fun v => by
    rw [lineMap_apply_module, ← hZ0]
    simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, real_inner_smul_left]
  have h0 : ∀ v : 𝓗, 0 ≤ (1 - t) * (δ * ‖v‖ ^ 2) := fun v =>
    mul_nonneg (sub_nonneg.2 ht.2) (mul_nonneg hδ.1.le (sq_nonneg _))
  have h1 := h (lineMap Z K t) (convex_symmOps.lineMap_mem hZ hK ht) (fun v => by
    rw [hinner]
    exact add_nonneg (h0 v) (mul_nonneg ht.1 (hK0 v))) (mem_closedBall_zero_iff.1
      ((convex_closedBall (0 : 𝓗 →L[ℝ] 𝓗) μ).lineMap_mem (mem_closedBall_zero_iff.2 hZμ)
        (mem_closedBall_zero_iff.2 hKμ) ht)) x hx
  have h2 := hinner (j x)
  rw [h1, inner_zero_left] at h2
  have h3 : (1 - t) * (δ * ‖j x‖ ^ 2) = 0 := by
    linarith [h0 (j x), mul_nonneg ht.1 (hK0 (j x))]
  refine hT.injective (Eq.trans ?_ (map_zero _).symm)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 ((mul_eq_zero.1
    h3).resolve_left (sub_pos.2 ht1).ne')).resolve_left hδ.1.ne'))

end FurtherProofs.PropertyP
