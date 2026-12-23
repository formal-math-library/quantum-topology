/-
Functions of self-adjoint operators which jump like an index are spectral flows.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow
import Canon.Lemmas.SpectralFlow.CompactResolvent.Crossing

/-!
# Functions which jump where an eigenvalue passes zero

Let `F` be an integer-valued function of the bounded symmetric terms `K` for which `T + K` has no
kernel.  If `F` is locally constant and drops by one when a term of rank one makes a positive
eigenvalue negative, then `F K₁ - F K₀` is the spectral flow from `T + K₀` to `T + K₁`.  The terms
may be restricted to a linear space which contains the identity and the projections on the
eigenvectors.  The index of an operator on a manifold with a cylindrical end is such a function of
the operator on the slices of the end.

## Main definitions

* `FurtherProofs.PropertyP.IsJumping j T 𝒦 F`: the properties of `F`.

## Main results

* `FurtherProofs.PropertyP.IsJumping.sub_eq_boundedFlow`: the difference is the flow.
-/

open Filter Topology Set AffineMap ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow SpectralFlow.CompactResolvent FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The operator `w ↦ ⟪v, w⟫ v` is symmetric. -/
theorem rankOne_mem_symmOps (v : 𝓗) : rankOne ℝ v v ∈ symmOps 𝓗 := fun w w' => by
  simp only [rankOne_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm v w]
  ring

/-- Differences of symmetric operators are symmetric. -/
private theorem sub_mem_symmOps {K L : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗) :
    K - L ∈ symmOps 𝓗 := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ L]
  exact add_mem_symmOps hK (smul_mem_symmOps hL _)

section Eigenvector

variable {j T : X →L[ℝ] 𝓗} {K : 𝓗 →L[ℝ] 𝓗} {a : X} {μ : ℝ}

/-- An eigenvector of an operator with a term of rank one at an eigenvector `a` is orthogonal to
`a` unless its eigenvalue is that of `a`. -/
private theorem inner_eq_zero_of_eigen (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫)
    (hK : K ∈ symmOps 𝓗) (ha : ‖j a‖ = 1) (hTa : perturbed j T K a = μ • j a) {t ν : ℝ} {x : X}
    (hx : perturbed j T (K - t • rankOne ℝ (j a) (j a)) x = ν • j x) (hne : μ - t ≠ ν) :
    ⟪j a, j x⟫ = 0 := by
  have h1 : ⟪perturbed j T K a, j x⟫ = ⟪j a, perturbed j T K x⟫ := by
    simp only [perturbed_apply, inner_add_left, inner_add_right, hsymm, hK (j a) (j x)]
  have h2 : perturbed j T K x = ν • j x + t • ⟪j a, j x⟫ • j a := by
    rw [← hx]
    simp only [perturbed_apply, _root_.sub_apply, _root_.smul_apply, rankOne_apply]
    abel
  rw [hTa, h2, real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, ha] at h1
  have h3 : (μ - t - ν) * ⟪j a, j x⟫ = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)

/-- An eigenvector orthogonal to `a` does not see the term of rank one. -/
private theorem perturbed_eq_of_inner_eq_zero {t : ℝ} {x : X} (h : ⟪j a, j x⟫ = 0) :
    perturbed j T (K - t • rankOne ℝ (j a) (j a)) x = perturbed j T K x := by
  simp [perturbed_apply, h]

/-- The term of rank one makes a kernel only where it cancels the eigenvalue. -/
private theorem injective_sub_rankOne (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫)
    (hK : K ∈ symmOps 𝓗) (ha : ‖j a‖ = 1) (hTa : perturbed j T K a = μ • j a)
    (hinj : Function.Injective (perturbed j T K)) {t : ℝ} (ht : t ≠ μ) :
    Function.Injective (perturbed j T (K - t • rankOne ℝ (j a) (j a))) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h0 := inner_eq_zero_of_eigen hsymm hK ha hTa (t := t) (ν := 0) (by rw [hx, zero_smul])
    (sub_ne_zero.2 ht.symm)
  rw [perturbed_eq_of_inner_eq_zero h0] at hx
  exact hinj (hx.trans (map_zero _).symm)

end Eigenvector

variable [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- A segment without kernels has no flow. -/
theorem boundedFlow_eq_zero (hT : CompactResolvent j T) {K L : 𝓗 →L[ℝ] 𝓗}
    (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (perturbed j T (lineMap K L t))) :
    boundedFlow j T K L = 0 := by
  unfold boundedFlow
  refine segmentFlow_eq_zero (S := perturbed j T) (C := symmOps 𝓗) convex_symmOps
    (continuous_perturbed j T).continuousOn (fun p hp => compactResolvent_perturbed hT hp) hK hL
    fun t ht => ?_
  rw [eigenCount_singleton_zero hT.injective (hinj t ht), eigenCount_singleton_zero hT.injective]
  simpa using hinj 0 (by simp)

/-- The flow from zero is locally constant where the operator has no kernel. -/
private theorem eventually_boundedFlow_eq (hT : CompactResolvent j T) {K : 𝓗 →L[ℝ] 𝓗}
    (hK : K ∈ symmOps 𝓗) (hinj : Function.Injective (perturbed j T K)) :
    ∀ᶠ L in 𝓝[symmOps 𝓗] K, boundedFlow j T 0 L = boundedFlow j T 0 K := by
  unfold boundedFlow
  exact eventually_segmentFlow_eq (S := perturbed j T) (C := symmOps 𝓗) convex_symmOps
    (continuous_perturbed j T).continuousOn (fun p hp => compactResolvent_perturbed hT hp)
    zero_mem_symmOps hK hinj

/-- Moving a positive eigenvalue below zero by a term of rank one has flow minus one. -/
private theorem boundedFlow_sub_rankOne (hT : CompactResolvent j T) {K : 𝓗 →L[ℝ] 𝓗}
    (hK : K ∈ symmOps 𝓗) (hinj : Function.Injective (perturbed j T K)) {a : X} {μ θ : ℝ}
    (ha : ‖j a‖ = 1) (hTa : perturbed j T K a = μ • j a) (hμ : 0 < μ) (hθ : μ < θ) :
    boundedFlow j T K (K - θ • rankOne ℝ (j a) (j a)) = -1 := by
  set P := rankOne ℝ (j a) (j a) with hP
  have hKP : ∀ t : ℝ, K - t • P ∈ symmOps 𝓗 := fun t =>
    sub_mem_symmOps hK (smul_mem_symmOps (rankOne_mem_symmOps _) t)
  have hline : ∀ s t r : ℝ, lineMap (K - s • P) (K - t • P) r = K - (s + r * (t - s)) • P :=
    fun s t r => by
      rw [lineMap_apply_module']
      module
  have hzero : ∀ s t : ℝ, (∀ r ∈ Icc (0 : ℝ) 1, s + r * (t - s) ≠ μ) →
      boundedFlow j T (K - s • P) (K - t • P) = 0 := fun s t h =>
    boundedFlow_eq_zero hT (hKP s) (hKP t) fun r hr => by
      rw [hline]
      exact injective_sub_rankOne hT.symm hK ha hTa hinj (h r hr)
  -- the crossing
  set T₀ := perturbed j T (K - μ • P) with hT₀
  have hpert : ∀ t : ℝ, T₀ + t • (P ∘L j) = perturbed j T (K - (μ - t) • P) := fun t => by
    ext x
    simp only [hT₀, perturbed_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply]
    module
  have hcross := eventually_isSpectralFlow_crossing (j := j) (T := T₀) (Q := P ∘L j) (p := a)
    (fun t => by
      rw [hpert]
      exact compactResolvent_perturbed hT (hKP _))
    (by
      have h : perturbed j T (K - μ • P) a = perturbed j T K a - μ • P (j a) := by
        simp [perturbed_apply, add_sub_assoc]
      rw [hT₀, h, hTa, hP, rankOne_apply, real_inner_self_eq_norm_sq, ha]
      simp)
    (fun x hx => by
      refine ⟨⟪j a, j x⟫, hinj ?_⟩
      have h : perturbed j T (K - μ • P) x = perturbed j T K x - μ • P (j x) := by
        simp [perturbed_apply, add_sub_assoc]
      rw [hT₀, h, sub_eq_zero] at hx
      rw [hx, map_smul, hTa, hP, rankOne_apply, smul_comm])
    (by
      rw [ContinuousLinearMap.comp_apply, hP, rankOne_apply, real_inner_self_eq_norm_sq, ha]
      simp [ha])
  obtain ⟨ε, hε, hε0⟩ := (hcross.and (Ioo_mem_nhdsGT (lt_min hμ (sub_pos.2 hθ)))).exists
  have hε1 : ε < μ := hε0.2.trans_le (min_le_left _ _)
  have hε2 : ε < θ - μ := hε0.2.trans_le (min_le_right _ _)
  have hup : boundedFlow j T (K - (μ + ε) • P) (K - (μ - ε) • P) = 1 := by
    refine segmentFlow_eq (hε.congr_family fun t _ => ?_)
    rw [hpert, hline]
    congr 4
    ring
  have h1 : boundedFlow j T K (K - (μ - ε) • P) = 0 := by
    have h := hzero 0 (μ - ε) fun r hr h => by nlinarith [hr.1, hr.2, hε0.1]
    rwa [zero_smul, sub_zero] at h
  have h2 : boundedFlow j T (K - (μ + ε) • P) (K - θ • P) = 0 :=
    hzero (μ + ε) θ fun r hr h => by nlinarith [hr.1, hr.2, hε0.1]
  have h3 := boundedFlow_add hT (hKP (μ - ε)) (hKP (μ + ε)) (hKP (μ - ε))
  rw [boundedFlow_self hT (hKP _), hup] at h3
  have h4 := boundedFlow_add hT hK (hKP (μ - ε)) (hKP (μ + ε))
  have h5 := boundedFlow_add hT hK (hKP (μ + ε)) (hKP θ)
  omega

/-- The function `F` of the symmetric terms in `𝒦` is locally constant on lines where `T + K` has no
kernel and drops by one where a term of rank one changes a positive eigenvalue to its negative. -/
structure IsJumping (j T : X →L[ℝ] 𝓗) (𝒦 : Submodule ℝ (𝓗 →L[ℝ] 𝓗)) (F : (𝓗 →L[ℝ] 𝓗) → ℤ) :
    Prop where
  compactResolvent : CompactResolvent j T
  mem_symmOps (K : 𝓗 →L[ℝ] 𝓗) : K ∈ 𝒦 → K ∈ symmOps 𝓗
  id_mem : ContinuousLinearMap.id ℝ 𝓗 ∈ 𝒦
  rankOne_mem (K : 𝓗 →L[ℝ] 𝓗) (a : X) (μ : ℝ) : K ∈ 𝒦 → ‖j a‖ = 1 →
    perturbed j T K a = μ • j a → rankOne ℝ (j a) (j a) ∈ 𝒦
  eventually_eq (K L : 𝓗 →L[ℝ] 𝓗) : K ∈ 𝒦 → L ∈ 𝒦 → Function.Injective (perturbed j T K) →
    ∀ᶠ s in 𝓝 (0 : ℝ), F (K + s • L) = F K
  jump (K : 𝓗 →L[ℝ] 𝓗) (a : X) (μ : ℝ) : K ∈ 𝒦 → Function.Injective (perturbed j T K) →
    ‖j a‖ = 1 → perturbed j T K a = μ • j a → 0 < μ →
    F (K - (2 * μ) • rankOne ℝ (j a) (j a)) = F K - 1

namespace IsJumping

variable {𝒦 : Submodule ℝ (𝓗 →L[ℝ] 𝓗)} {F : (𝓗 →L[ℝ] 𝓗) → ℤ} {K L : 𝓗 →L[ℝ] 𝓗}

/-- Near an operator without kernel the function less the flow is constant on lines. -/
private theorem eventually_sub_eq (h : IsJumping j T 𝒦 F) (hK : K ∈ 𝒦) (hL : L ∈ 𝒦)
    (hinj : Function.Injective (perturbed j T K)) : ∀ᶠ s in 𝓝 (0 : ℝ),
      F (K + s • L) - boundedFlow j T 0 (K + s • L) = F K - boundedFlow j T 0 K := by
  have hlim : Tendsto (fun s : ℝ => K + s • L) (𝓝 0) (𝓝[symmOps 𝓗] K) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s =>
      h.mem_symmOps _ (𝒦.add_mem hK (𝒦.smul_mem s hL))⟩
    have h0 : Continuous fun s : ℝ => K + s • L := by fun_prop
    simpa using h0.tendsto 0
  filter_upwards [h.eventually_eq K L hK hL hinj,
    hlim.eventually (eventually_boundedFlow_eq h.compactResolvent (h.mem_symmOps K hK) hinj)]
    with s h1 h2
  rw [h1, h2]

/-- Along a segment without kernels the function less the flow is constant. -/
private theorem eq_of_segment (h : IsJumping j T 𝒦 F) (hK : K ∈ 𝒦) (hL : L ∈ 𝒦)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (perturbed j T (K + t • L))) :
    F K - boundedFlow j T 0 K = F (K + L) - boundedFlow j T 0 (K + L) := by
  have := isPreconnected_Icc.constant
    (f := fun t : ℝ => F (K + t • L) - boundedFlow j T 0 (K + t • L)) (fun t ht => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · simpa using this
  have h1 := h.eventually_sub_eq (𝒦.add_mem hK (𝒦.smul_mem t hL)) hL (hinj t ht)
  have h2 : Tendsto (fun s => s - t) (𝓝[Icc 0 1] t) (𝓝 0) :=
    ((continuous_sub_right t).tendsto' t 0 (sub_self t)).mono_left nhdsWithin_le_nhds
  refine tendsto_const_nhds.congr' ((h2.eventually h1).mono fun s hs => ?_)
  rw [add_assoc, ← add_smul, add_sub_cancel] at hs
  exact hs.symm

/-- A shift of the operator which leaves it without kernel keeps the function less the flow. -/
private theorem eq_of_shift_pos (h : IsJumping j T 𝒦 F) {c : ℝ} (hc : 0 < c) (hK : K ∈ 𝒦)
    (hinj : Function.Injective (perturbed j T K))
    (hinjc : Function.Injective (perturbed j T (K - c • ContinuousLinearMap.id ℝ 𝓗))) :
    F K - boundedFlow j T 0 K = F (K - c • ContinuousLinearMap.id ℝ 𝓗) -
      boundedFlow j T 0 (K - c • ContinuousLinearMap.id ℝ 𝓗) := by
  have hT := h.compactResolvent
  have hshift : ∀ (K : 𝓗 →L[ℝ] 𝓗) (d : ℝ) x,
      perturbed j T (K - d • ContinuousLinearMap.id ℝ 𝓗) x = perturbed j T K x - d • j x :=
    fun K d x => by simp [perturbed_apply, add_sub_assoc]
  induction hn : Module.finrank ℝ (spectralSubspace (toPMap j (perturbed j T K)) (Ioo 0 c))
    using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  by_cases hex : ∃ μ ∈ Ioo 0 c, ∃ a, a ≠ 0 ∧ perturbed j T K a = μ • j a
  · obtain ⟨μ, hμ, b, hb0, hb⟩ := hex
    have hjb : j b ≠ 0 := fun h0 => hb0 (hT.injective (h0.trans (map_zero j).symm))
    set a : X := ‖j b‖⁻¹ • b with ha_def
    have ha : ‖j a‖ = 1 := by
      rw [ha_def, map_smul]
      exact norm_smul_inv_norm hjb
    have hTa : perturbed j T K a = μ • j a := by rw [ha_def, map_smul, map_smul, hb, smul_comm]
    set P := rankOne ℝ (j a) (j a) with hP_def
    have hP : P ∈ 𝒦 := h.rankOne_mem K a μ hK ha hTa
    have hsymm := h.mem_symmOps K hK
    have hKc : K - c • ContinuousLinearMap.id ℝ 𝓗 ∈ 𝒦 := 𝒦.sub_mem hK (𝒦.smul_mem _ h.id_mem)
    have hTac : perturbed j T (K - c • ContinuousLinearMap.id ℝ 𝓗) a = (μ - c) • j a := by
      rw [hshift, hTa, sub_smul]
    have hinj1 : Function.Injective (perturbed j T (K - (2 * μ) • P)) :=
      injective_sub_rankOne hT.symm hsymm ha hTa hinj (by linarith [hμ.1])
    have hinj2 : ∀ t : ℝ, 0 ≤ t →
        Function.Injective (perturbed j T (K - c • ContinuousLinearMap.id ℝ 𝓗 - t • P)) :=
      fun t ht => injective_sub_rankOne hT.symm (h.mem_symmOps _ hKc) ha hTac hinjc
        (by linarith [hμ.2])
    have hswap : K - (2 * μ) • P - c • ContinuousLinearMap.id ℝ 𝓗 =
        K - c • ContinuousLinearMap.id ℝ 𝓗 - (2 * μ) • P := by abel
    -- the window of the moved operator is smaller
    have hle : spectralSubspace (toPMap j (perturbed j T (K - (2 * μ) • P))) (Ioo 0 c) ≤
        (ℝ ∙ j a)ᗮ ⊓ spectralSubspace (toPMap j (perturbed j T K)) (Ioo 0 c) := by
      refine iSup₂_le fun ν hν => ?_
      rw [eigenspace_toPMap hT.injective]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : perturbed j T (K - (2 * μ) • P) x = ν • j x := by
        simpa [sub_eq_zero] using hx
      have h0 : ⟪j a, j x⟫ = 0 := inner_eq_zero_of_eigen hT.symm hsymm ha hTa hx'
        (by linarith [hμ.1, hν.1])
      refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.2 h0,
        eigenspace_le_spectralSubspace _ hν ?_⟩
      rw [perturbed_eq_of_inner_eq_zero h0] at hx'
      rw [eigenspace_toPMap hT.injective]
      exact ⟨x, by simpa [sub_eq_zero] using hx', rfl⟩
    have hlt : Module.finrank ℝ
        (spectralSubspace (toPMap j (perturbed j T (K - (2 * μ) • P))) (Ioo 0 c)) < n := by
      have := (compactResolvent_perturbed hT hsymm).finiteDimensional_spectralSubspace 0 c
      have : FiniteDimensional ℝ (spectralSubspace (toPMap j (perturbed j T K)) (Ioo 0 c)) :=
        Submodule.finiteDimensional_of_le (spectralSubspace_mono _ Ioo_subset_Icc_self)
      rw [← hn]
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hle.trans inf_le_right) ?_)
      intro heq
      have hmem : j a ∈ spectralSubspace (toPMap j (perturbed j T K)) (Ioo 0 c) := by
        refine eigenspace_le_spectralSubspace _ hμ ?_
        rw [eigenspace_toPMap hT.injective]
        exact ⟨a, by simpa [sub_eq_zero] using hTa, rfl⟩
      rw [← heq] at hmem
      have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hmem).1
      rw [real_inner_self_eq_norm_sq, ha] at h0
      norm_num at h0
    have hKP := 𝒦.sub_mem hK (𝒦.smul_mem (2 * μ) hP)
    have h1 := ih _ hlt hKP hinj1 (hswap ▸ hinj2 (2 * μ) (by linarith [hμ.1])) rfl
    have h2 := h.eq_of_segment hKc (𝒦.smul_mem (-(2 * μ)) hP) fun t ht => by
      rw [smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg]
      exact hinj2 _ (mul_nonneg ht.1 (by linarith [hμ.1]))
    have h3 := boundedFlow_sub_rankOne hT hsymm hinj ha hTa hμ.1 (θ := 2 * μ) (by linarith [hμ.1])
    have h4 := boundedFlow_add hT zero_mem_symmOps hsymm (h.mem_symmOps _ hKP)
    have h5 := h.jump K a μ hK hinj ha hTa hμ.1
    rw [neg_smul, ← sub_eq_add_neg] at h2
    rw [hswap] at h1
    rw [← hP_def] at h3 h5
    omega
  · push Not at hex
    have := h.eq_of_segment hK (𝒦.smul_mem (-c) h.id_mem) fun t ht => ?_
    · rwa [neg_smul, ← sub_eq_add_neg] at this
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      rw [smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg, hshift, sub_eq_zero] at hx
      by_contra hx0
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_smul] at hx
        exact hx0 (hinj (hx.trans (map_zero _).symm))
      rcases ht.2.eq_or_lt with h1 | h1
      · rw [h1, one_mul] at hx
        exact hx0 (hinjc ((hshift _ _ _).trans (by rw [hx, sub_self, map_zero])))
      · exact hex _ ⟨by positivity, by nlinarith⟩ x hx0 hx

/-- Two shifts without kernel have one value of the function less the flow. -/
private theorem eq_of_shift (h : IsJumping j T 𝒦 F) {c d : ℝ} (hK : K ∈ 𝒦)
    (hc : Function.Injective (perturbed j T (K - c • ContinuousLinearMap.id ℝ 𝓗)))
    (hd : Function.Injective (perturbed j T (K - d • ContinuousLinearMap.id ℝ 𝓗))) :
    F (K - c • ContinuousLinearMap.id ℝ 𝓗) -
        boundedFlow j T 0 (K - c • ContinuousLinearMap.id ℝ 𝓗) =
      F (K - d • ContinuousLinearMap.id ℝ 𝓗) -
        boundedFlow j T 0 (K - d • ContinuousLinearMap.id ℝ 𝓗) := by
  wlog hcd : c ≤ d generalizing c d
  · exact (this hd hc (le_of_not_ge hcd)).symm
  rcases hcd.eq_or_lt with rfl | hlt
  · rfl
  have heq : K - d • ContinuousLinearMap.id ℝ 𝓗 = K - c • ContinuousLinearMap.id ℝ 𝓗 -
      (d - c) • ContinuousLinearMap.id ℝ 𝓗 := by module
  rw [heq] at hd ⊢
  exact h.eq_of_shift_pos (sub_pos.2 hlt) (𝒦.sub_mem hK (𝒦.smul_mem _ h.id_mem)) hc hd

/-- **The difference is the flow**: a function which jumps like an index differs between two terms
by the spectral flow. -/
theorem sub_eq_boundedFlow (h : IsJumping j T 𝒦 F) (hK : K ∈ 𝒦) (hL : L ∈ 𝒦)
    (hinjK : Function.Injective (perturbed j T K))
    (hinjL : Function.Injective (perturbed j T L)) :
    F L - F K = boundedFlow j T K L := by
  have hT := h.compactResolvent
  set I := ContinuousLinearMap.id ℝ 𝓗
  have hLK := 𝒦.sub_mem hL hK
  set γ : ℝ → 𝓗 →L[ℝ] 𝓗 := fun t => K + t • (L - K) with hγ_def
  have hmem : ∀ t, γ t ∈ 𝒦 := fun t => 𝒦.add_mem hK (𝒦.smul_mem t hLK)
  have hex : ∀ t, ∃ c : ℝ, Function.Injective (perturbed j T (γ t - c • I)) := fun t => by
    obtain ⟨c, -, hc⟩ := (compactResolvent_perturbed hT
      (h.mem_symmOps _ (hmem t))).exists_lt_injective 0
    refine ⟨c, ?_⟩
    convert hc using 2
    ext x
    simp [perturbed_apply, I, add_sub_assoc]
  choose c hc using hex
  have hconst : F (γ 0 - c 0 • I) - boundedFlow j T 0 (γ 0 - c 0 • I) =
      F (γ 1 - c 1 • I) - boundedFlow j T 0 (γ 1 - c 1 • I) := by
    refine isPreconnected_univ.constant
      (f := fun t => F (γ t - c t • I) - boundedFlow j T 0 (γ t - c t • I))
      (fun t _ => ?_) (mem_univ 0) (mem_univ 1)
    have hct : γ t - c t • I ∈ 𝒦 := 𝒦.sub_mem (hmem t) (𝒦.smul_mem _ h.id_mem)
    have hlim : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) :=
      (continuous_sub_right t).tendsto' t 0 (sub_self t)
    have hline : ∀ s, γ t - c t • I + (s - t) • (L - K) = γ s - c t • I := fun s => by
      simp only [hγ_def]
      module
    have h1 := hlim.eventually (h.eventually_sub_eq hct hLK (hc t))
    have h2 : ∀ᶠ s in 𝓝 t, Function.Injective (perturbed j T (γ s - c t • I)) := by
      have h0 : Continuous fun s => perturbed j T (γ s - c t • I) :=
        (continuous_perturbed j T).comp (by fun_prop)
      have h' := (compactResolvent_perturbed hT (h.mem_symmOps _ hct)).eventually_injective
        (h0.tendsto t) (c := 0) (by simpa using hc t)
      simpa using h'
    rw [continuousWithinAt_univ]
    refine tendsto_const_nhds.congr' ((h1.and h2).mono fun s hs => ?_)
    rw [hline] at hs
    exact hs.1.symm.trans (h.eq_of_shift (hmem s) hs.2 (hc s))
  have h0 := h.eq_of_shift (c := 0) (d := c 0) (hmem 0)
    (by simpa [γ] using hinjK) (hc 0)
  have h1 := h.eq_of_shift (c := 0) (d := c 1) (hmem 1)
    (by simpa [γ] using hinjL) (hc 1)
  have hadd := boundedFlow_add hT zero_mem_symmOps (h.mem_symmOps K hK) (h.mem_symmOps L hL)
  simp only [zero_smul, sub_zero] at h0 h1
  rw [← h0, ← h1] at hconst
  simp only [hγ_def, zero_smul, add_zero, one_smul, add_sub_cancel] at hconst
  omega

end IsJumping

end FurtherProofs.PropertyP
