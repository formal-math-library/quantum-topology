/-
Small terms which are not positive and the spectral flow.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallTerms

/-!
# Small terms which are not positive

Let `T + L` be a symmetric operator with compact resolvent, which may have a kernel, and let `K` be
a bounded symmetric operator which is not positive, such that `T + L + K` has no kernel.  Then there
is no spectral flow from `T + L - δ` to `T + L + κ K`, for small positive `κ`, if the positive
eigenvalues of `T + L` are larger than `δ`.

## Main result

* `FurtherProofs.PropertyP.exists_boundedFlow_smul_eq_zero`: the flow.
-/

open Set AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗} {L : 𝓗 →L[ℝ] 𝓗}

/-- There is no flow from very small negative numbers. -/
private theorem exists_forall_boundedFlow_smul_eq_zero (hT : CompactResolvent j T)
    (hL : L ∈ symmOps 𝓗) :
    ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ, ∀ K ∈ symmOps 𝓗, (∀ v, ⟪K v, v⟫ ≤ 0) →
      Function.Injective (perturbed j T (L + K)) → ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀,
        Function.Injective (perturbed j T (L + κ • K)) ∧
          boundedFlow j T (L + -δ • ContinuousLinearMap.id ℝ 𝓗) (L + κ • K) = 0 := by
  obtain ⟨μ, hμ, h⟩ := exists_forall_apply_eq_zero
    (compactResolvent_neg (compactResolvent_perturbed hT hL))
  have h' : ∀ K ∈ symmOps 𝓗, (∀ v, ⟪K v, v⟫ ≤ 0) → ‖K‖ ≤ μ → ∀ x, perturbed j T (L + K) x = 0 →
      K (j x) = 0 := fun K hK hK0 hKμ x hx => by
    have h1 := h ((-1 : ℝ) • K) (smul_mem_symmOps hK _) (fun v => by
      rw [_root_.smul_apply, real_inner_smul_left]
      linarith [hK0 v]) (by simpa using hKμ) x (by
        simp only [perturbed_apply, _root_.neg_apply, _root_.add_apply, _root_.smul_apply] at hx ⊢
        rw [← neg_zero, ← hx]
        module)
    simpa using h1
  refine ⟨μ, hμ, fun δ hδ K hK hK0 hKi => ?_⟩
  set Z := -δ • ContinuousLinearMap.id ℝ 𝓗
  have hZv : ∀ v, Z v = -δ • v := fun v => rfl
  have hZ : Z ∈ symmOps 𝓗 := fun v w => by
    rw [hZv, hZv, real_inner_smul_left, real_inner_smul_right]
  have hZ0 : ∀ v, ⟪Z v, v⟫ = -(δ * ‖v‖ ^ 2) := fun v => by
    rw [hZv, real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul]
  have hδ0 : ∀ v : 𝓗, 0 ≤ δ * ‖v‖ ^ 2 := fun v => mul_nonneg hδ.1.le (sq_nonneg _)
  have hZμ : ‖Z‖ ≤ μ := ContinuousLinearMap.opNorm_le_bound _ hμ.le fun v => by
    rw [hZv, norm_smul, norm_neg, Real.norm_of_nonneg hδ.1.le]
    exact mul_le_mul_of_nonneg_right hδ.2 (norm_nonneg v)
  have hinj : ∀ K ∈ symmOps 𝓗, (∀ v, ⟪K v, v⟫ ≤ 0) → ‖K‖ ≤ μ → ∀ t ∈ Ico (0 : ℝ) 1,
      Function.Injective (perturbed j T (L + lineMap Z K t)) := fun K hK hK0 hKμ t ht => by
    have ht' := Ico_subset_Icc_self ht
    refine (injective_iff_map_eq_zero _).2 fun x hx => hT.injective (Eq.trans ?_ (map_zero _).symm)
    have hinner : ∀ v, ⟪lineMap Z K t v, v⟫ = -((1 - t) * (δ * ‖v‖ ^ 2)) + t * ⟪K v, v⟫ :=
      fun v => by
        rw [lineMap_apply_module, ← mul_neg, ← hZ0]
        simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, real_inner_smul_left]
    have h0 : ∀ v : 𝓗, 0 ≤ (1 - t) * (δ * ‖v‖ ^ 2) := fun v =>
      mul_nonneg (sub_nonneg.2 ht.2.le) (hδ0 v)
    have h1 := h' (lineMap Z K t) (convex_symmOps.lineMap_mem hZ hK ht') (fun v => by
      rw [hinner]
      linarith [h0 v, mul_nonpos_of_nonneg_of_nonpos ht.1 (hK0 v)]) (mem_closedBall_zero_iff.1
        ((convex_closedBall (0 : 𝓗 →L[ℝ] 𝓗) μ).lineMap_mem (mem_closedBall_zero_iff.2 hZμ)
          (mem_closedBall_zero_iff.2 hKμ) ht')) x hx
    have h2 := hinner (j x)
    rw [h1, inner_zero_left] at h2
    have h3 : (1 - t) * (δ * ‖j x‖ ^ 2) = 0 := by
      linarith [h0 (j x), mul_nonpos_of_nonneg_of_nonpos ht.1 (hK0 (j x))]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 ((mul_eq_zero.1
      h3).resolve_left (sub_pos.2 ht.2).ne')).resolve_left hδ.1.ne'))
  refine ⟨μ / (‖K‖ + 1), by positivity, fun κ hκ => ?_⟩
  have hκK := smul_mem_symmOps hK κ
  have hκ0 : ∀ v, ⟪(κ • K) v, v⟫ ≤ 0 := fun v => by
    rw [_root_.smul_apply, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hκ.1.le (hK0 v)
  have hκμ : ‖κ • K‖ ≤ μ := by
    have h1 := hκ.2
    rw [le_div_iff₀ (by positivity)] at h1
    rw [norm_smul, Real.norm_of_nonneg hκ.1.le]
    nlinarith [hκ.1]
  have hi : Function.Injective (perturbed j T (L + κ • K)) :=
    (injective_iff_map_eq_zero _).2 fun x hx => (injective_iff_map_eq_zero _).1 hKi x (by
      have h1 := h' _ hκK hκ0 hκμ x hx
      rw [_root_.smul_apply, smul_eq_zero, or_iff_right hκ.1.ne'] at h1
      simpa [perturbed_apply, h1] using hx)
  refine ⟨hi, boundedFlow_eq_zero hT (add_mem_symmOps hL hZ) (add_mem_symmOps hL hκK)
    fun t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · rwa [lineMap_apply_one]
  · have h1 : lineMap (L + Z) (L + κ • K) t = L + lineMap Z (κ • K) t := by
      simp only [lineMap_apply_module]
      module
    exact h1 ▸ hinj _ hκK hκ0 hκμ t ⟨ht.1, ht1⟩

/-- **There is no flow** from a negative number to small terms which are not positive, if no
eigenvalue lies on the way. -/
theorem exists_boundedFlow_smul_eq_zero (hT : CompactResolvent j T) (hL : L ∈ symmOps 𝓗) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ s ∈ Ioc 0 δ,
      Function.Injective (perturbed j T (L + -s • ContinuousLinearMap.id ℝ 𝓗)))
    {K : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) (hK0 : ∀ v, ⟪K v, v⟫ ≤ 0)
    (hKi : Function.Injective (perturbed j T (L + K))) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, Function.Injective (perturbed j T (L + κ • K)) ∧
      boundedFlow j T (L + -δ • ContinuousLinearMap.id ℝ 𝓗) (L + κ • K) = 0 := by
  obtain ⟨μ, hμ, h⟩ := exists_forall_boundedFlow_smul_eq_zero hT hL
  set ε := min μ δ
  have hε : 0 < ε := lt_min hμ hδ
  obtain ⟨κ₀, hκ₀, h1⟩ := h ε ⟨hε, min_le_left _ _⟩ K hK hK0 hKi
  have hZ : ∀ s : ℝ, L + -s • ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 := fun s =>
    add_mem_symmOps hL (smul_mem_symmOps (fun _ _ => rfl) _)
  refine ⟨κ₀, hκ₀, fun κ hκ => ⟨(h1 κ hκ).1, ?_⟩⟩
  rw [← boundedFlow_add hT (hZ δ) (hZ ε) (add_mem_symmOps hL (smul_mem_symmOps hK κ)),
    (h1 κ hκ).2, add_zero]
  refine boundedFlow_eq_zero hT (hZ δ) (hZ ε) fun t ht => ?_
  have h2 : lineMap (L + -δ • ContinuousLinearMap.id ℝ 𝓗) (L + -ε • ContinuousLinearMap.id ℝ 𝓗) t =
      L + -(lineMap δ ε t) • ContinuousLinearMap.id ℝ 𝓗 := by
    simp only [lineMap_apply_module, smul_eq_mul]
    module
  have h3 := (convex_Ioc (0 : ℝ) δ).lineMap_mem ⟨hδ, le_rfl⟩ ⟨hε, min_le_right _ _⟩ ht
  exact h2 ▸ hgap _ h3

end FurtherProofs.PropertyP
