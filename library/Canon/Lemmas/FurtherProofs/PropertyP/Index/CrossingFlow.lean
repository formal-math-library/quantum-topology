/-
The spectral flow across a degenerate operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.MonotoneFlow
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.FlowJump
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EvenPart
import Canon.Lemmas.SpectralFlow.RegularScale.Solve

/-!
# The flow across a degenerate operator

Let `A` be an operator with compact resolvent, and let `P` be a bounded symmetric operator without
negative values.  If the operators `A + c P` have no kernel for all numbers `c` from `-1` to `1` but
zero, then only the kernel of `A` passes zero on the way from `A - P` to `A + P`.

## Main results

* `FurtherProofs.PropertyP.boundedFlow_neg_eq_finrank_ker`: the spectral flow.
* `FurtherProofs.PropertyP.finrank_ker_of_solvableOperator`: the kernel of the closure.
-/

open scoped Topology RealInnerProductSpace
open Set Filter Module
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace FurtherProofs.PropertyP

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {j A : X →L[ℝ] 𝓗}

/-- **The flow across a degenerate operator**: from `A - P` to `A + P`, if `P` is not negative and
the operators `A + c P` have no kernel for `c ≠ 0`, the kernel of `A` passes zero. -/
theorem boundedFlow_neg_eq_finrank_ker [CompleteSpace X] [CompleteSpace 𝓗]
    (hA : CompactResolvent j A) {P : 𝓗 →L[ℝ] 𝓗} (hP : P ∈ symmOps 𝓗) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫)
    (hi : ∀ c ∈ Icc (-1 : ℝ) 1, c ≠ 0 → Function.Injective (perturbed j A (c • P))) :
    boundedFlow j A (-P) P = finrank ℝ (LinearMap.ker A.toLinearMap) := by
  have hid (s : ℝ) : s • ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 :=
    smul_mem_symmOps (fun _ _ => rfl) s
  have h1 : Reduces j A (ContinuousLinearMap.id ℝ 𝓗) :=
    ⟨fun _ => rfl, fun _ _ => rfl, fun a => ⟨a, rfl, rfl⟩⟩
  obtain ⟨μ, hμ, h2⟩ := h1.exists_boundedFlow_eq_finrank hA
  have h3 (δ : ℝ) (hδ : δ ∈ Ioc 0 μ) : boundedFlow j A (-δ • ContinuousLinearMap.id ℝ 𝓗)
      (δ • ContinuousLinearMap.id ℝ 𝓗) = finrank ℝ (LinearMap.ker A.toLinearMap) := by
    obtain ⟨ε, hε, h2⟩ := h2 δ hδ
    obtain ⟨-, -, h3⟩ := h2 0 zero_mem_symmOps (norm_zero.trans_le hε.le)
    rwa [zero_sub, ← neg_smul, ← add_smul, two_mul, neg_add_cancel_left,
      inf_eq_left.2 fun _ _ => sub_self _] at h3
  set J := ContinuousLinearMap.id ℝ 𝓗
  have h4 {a b : ℝ} (hab : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ Icc (-1 : ℝ) 1 ∧
      AffineMap.lineMap a b t ≠ (0 : ℝ)) : boundedFlow j A (a • P) (b • P) = 0 := by
    have h5 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        eigenCount (toPMap j (perturbed j A (AffineMap.lineMap (a • P) (b • P) t))) {0} = 0 := by
      refine eigenCount_singleton_zero hA.injective ?_
      rw [show AffineMap.lineMap (a • P) (b • P) t = (AffineMap.lineMap a b t : ℝ) • P by
        simp only [AffineMap.lineMap_apply_module', smul_eq_mul]
        module]
      exact hi _ (hab t ht).1 (hab t ht).2
    refine segmentFlow_eq_zero (S := perturbed j A) (C := symmOps 𝓗) convex_symmOps
      (continuous_perturbed j A).continuousOn (fun p hp => compactResolvent_perturbed hA hp)
      (smul_mem_symmOps hP a) (smul_mem_symmOps hP b) fun t ht => (h5 t ht).trans ?_
    have h6 := h5 0 (left_mem_Icc.2 zero_le_one)
    rw [AffineMap.lineMap_apply_zero] at h6
    exact h6.symm
  obtain ⟨c, hc0, hc1, hcP⟩ : ∃ c > (0 : ℝ), c ≤ 1 ∧ c * ‖P‖ ≤ μ := by
    refine ⟨min 1 (μ / (‖P‖ + 1)), by positivity, min_le_left _ _, ?_⟩
    calc min 1 (μ / (‖P‖ + 1)) * ‖P‖ ≤ μ / (‖P‖ + 1) * (‖P‖ + 1) := by gcongr <;> simp
      _ = μ := div_mul_cancel₀ _ (by positivity)
  have hPc (v : 𝓗) : c * ⟪P v, v⟫ ≤ μ * ⟪v, v⟫ := by
    rw [real_inner_self_eq_norm_sq]
    calc c * ⟪P v, v⟫ ≤ c * (‖P‖ * ‖v‖ * ‖v‖) := by
          gcongr
          exact (real_inner_le_norm _ _).trans (by gcongr; exact P.le_opNorm v)
      _ = c * ‖P‖ * ‖v‖ ^ 2 := by ring
      _ ≤ μ * ‖v‖ ^ 2 := by gcongr
  have hadd {K L M : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗) (hM : M ∈ symmOps 𝓗) :=
    boundedFlow_add hA hK hL hM
  -- from above
  have h5 : boundedFlow j A (-c • P) (c • P) ≤ finrank ℝ (LinearMap.ker A.toLinearMap) := by
    have h6 := boundedFlow_nonneg hA (hid (-μ)) (smul_mem_symmOps hP (-c)) fun v => by
      simpa [J, inner_smul_left] using hPc v
    have h7 := boundedFlow_nonneg hA (smul_mem_symmOps hP c) (hid μ) fun v => by
      simpa [J, inner_smul_left] using hPc v
    have h8 := h3 μ ⟨hμ, le_rfl⟩
    rw [← hadd (hid (-μ)) (smul_mem_symmOps hP c) (hid μ),
      ← hadd (hid (-μ)) (smul_mem_symmOps hP (-c)) (smul_mem_symmOps hP c)] at h8
    linarith
  -- from below
  have h6 (b ε : ℝ) (hb : b ∈ Icc (-1 : ℝ) 1) (hb0 : b ≠ 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      boundedFlow j A 0 (b • P + (ε * s) • J) = boundedFlow j A 0 (b • P) := by
    have h7 : Tendsto (fun s : ℝ => b • P + (ε * s) • J) (𝓝[>] 0) (𝓝[symmOps 𝓗] (b • P)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨?_, .of_forall fun s => add_mem_symmOps (smul_mem_symmOps hP b) (hid _)⟩
      exact ((by fun_prop : Continuous fun s : ℝ => b • P + (ε * s) • J).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    exact h7.eventually (eventually_segmentFlow_eq (S := perturbed j A) (C := symmOps 𝓗)
      convex_symmOps (continuous_perturbed j A).continuousOn
      (fun p hp => compactResolvent_perturbed hA hp) zero_mem_symmOps (smul_mem_symmOps hP b)
      (hi b hb hb0))
  obtain ⟨s, ⟨h7, h8⟩, hs⟩ := (((h6 c 1 ⟨by linarith, hc1⟩ hc0.ne').and
    (h6 (-c) (-1) ⟨by linarith, by linarith⟩ (by linarith))).and (Ioc_mem_nhdsGT hμ)).exists
  have h9 := boundedFlow_nonneg hA (hid s)
    (add_mem_symmOps (smul_mem_symmOps hP c) (hid (1 * s))) fun v => by
      simpa [J, inner_add_left, inner_smul_left] using mul_nonneg hc0.le (h0 v)
  have h10 := boundedFlow_nonneg hA (add_mem_symmOps (smul_mem_symmOps hP (-c)) (hid (-1 * s)))
    (hid (-s)) fun v => by
      simpa [J, inner_add_left, inner_smul_left] using mul_nonneg hc0.le (h0 v)
  have h11 := hadd zero_mem_symmOps (hid s) (add_mem_symmOps (smul_mem_symmOps hP c) (hid (1 * s)))
  have h12 := hadd zero_mem_symmOps (add_mem_symmOps (smul_mem_symmOps hP (-c)) (hid (-1 * s)))
    (hid (-s))
  have h13 := hadd zero_mem_symmOps (hid (-s)) (hid s)
  have h14 := hadd zero_mem_symmOps (smul_mem_symmOps hP (-c)) (smul_mem_symmOps hP c)
  have h15 := hadd (smul_mem_symmOps hP (-1)) (smul_mem_symmOps hP (-c)) (smul_mem_symmOps hP 1)
  have h16 := hadd (smul_mem_symmOps hP (-c)) (smul_mem_symmOps hP c) (smul_mem_symmOps hP 1)
  have h17 := h4 (a := -1) (b := -c) fun t ht => by
    rw [AffineMap.lineMap_apply_ring']
    exact ⟨⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, by nlinarith [ht.1, ht.2]⟩
  have h18 := h4 (a := c) (b := 1) fun t ht => by
    rw [AffineMap.lineMap_apply_ring']
    exact ⟨⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, by nlinarith [ht.1, ht.2]⟩
  rw [h3 s hs] at h13
  rw [neg_one_smul] at h15 h17
  rw [one_smul] at h15 h16 h18
  linarith

/-- **The kernel of the closure** of a solvable operator consists of smooth sections. -/
theorem finrank_ker_of_solvableOperator (hA : CompactResolvent j A) {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D : Module.End ℝ S} (hD : SolvableOperator D)
    (ι : S →ₗᵢ[ℝ] 𝓗) (hι : DenseRange ι) {J : S → X} (hJ : ∀ u, j (J u) = ι u)
    (h : ∀ u, A (J u) = ι (D u)) :
    finrank ℝ (LinearMap.ker A.toLinearMap) = finrank ℝ (LinearMap.ker D) := by
  set K := LinearMap.ker D
  have hK : FiniteDimensional ℝ K := by
    have h3 := hD.finiteDimensional_ker_sub 0
    rwa [zero_smul, sub_zero] at h3
  suffices h3 : (LinearMap.ker A.toLinearMap).map j.toLinearMap = K.map ι.toLinearMap by
    rw [(Submodule.equivMapOfInjective _ hA.injective _).finrank_eq, h3]
    exact (Submodule.equivMapOfInjective _ ι.injective _).finrank_eq.symm
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, q, hq, hq'⟩ :=
      (K.map ι.toLinearMap).exists_add_mem_mem_orthogonal (j a)
    have h3 : q = j (a - J v) := by
      rw [map_sub, hJ]
      exact eq_sub_of_add_eq' hq'.symm
    have h4 : A (a - J v) = 0 := by
      rw [map_sub, h, LinearMap.mem_ker.1 hv, map_zero, sub_zero]
      exact ha
    suffices h5 : q = 0 from ⟨v, hv, by rw [h5, add_zero] at hq'; exact hq'.symm⟩
    refine hι.eq_zero_of_inner_left ℝ fun w => ?_
    obtain ⟨w₀, h5, w₁, h6, rfl⟩ := K.exists_add_mem_mem_orthogonal w
    obtain ⟨u, hu, -⟩ := hD.exists_apply_sub_eq 0 (f := w₁) fun z hz =>
      Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_ker.2 (hz.trans (zero_smul ℝ z))) h6
    rw [zero_smul, sub_zero] at hu
    have h7 : ⟪q, ι w₀⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem h5) hq
    rw [map_add, inner_add_right, h7, zero_add, ← hu, ← h, h3, ← hA.symm, h4, inner_zero_left]
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨J v, (h v).trans (by rw [LinearMap.mem_ker.1 hv, map_zero]), hJ v⟩

end FurtherProofs.PropertyP
