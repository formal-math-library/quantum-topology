/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral

/-!
# Finite-dimensional invariant subspaces of a representation of a compact group

A strongly continuous isometric representation of a compact group on a Hilbert space has a dense
set of vectors that lie in finite-dimensional invariant subspaces: for a vector orthogonal to all
of them, the average of the rank one projections onto its translates is a compact self-adjoint
operator commuting with the group, whose eigenspaces for nonzero eigenvalues are such subspaces.
So a compact operator is approximated in norm by its compressions to such subspaces.

## Main results

* `KTheory.topologicalClosure_iSup_finiteInvariant`: they span a dense subspace.
* `KTheory.exists_forall_norm_compress_lt`: compressions approximate compact operators.
-/

open MeasureTheory InnerProductSpace

namespace KTheory

variable {E : Type*} [Group E] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {W : E →* (𝓗 →L[ℂ] 𝓗)}

/-- The finite-dimensional subspaces invariant under the operators `W e`. -/
abbrev FiniteInvariant (W : E →* (𝓗 →L[ℂ] 𝓗)) : Type _ :=
  {V : Submodule ℂ 𝓗 // FiniteDimensional ℂ V ∧ ∀ e, ∀ v ∈ V, W e v ∈ V}

instance (V : FiniteInvariant W) : FiniteDimensional ℂ V.1 := V.2.1

instance : Nonempty (FiniteInvariant W) :=
  ⟨⟨⊥, inferInstance, fun e v hv => by simp [(Submodule.mem_bot ℂ).1 hv]⟩⟩

/-- Two invariant subspaces lie in one. -/
theorem FiniteInvariant.directed (V V' : FiniteInvariant W) :
    ∃ U : FiniteInvariant W, V ≤ U ∧ V' ≤ U := by
  refine ⟨⟨V.1 ⊔ V'.1, inferInstance, fun e x hx => ?_⟩, le_sup_left (a := V.1), le_sup_right
    (b := V'.1)⟩
  obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (V.2.2 e v hv) (V'.2.2 e v' hv')

/-- The operators `W e` are invertible. -/
theorem apply_inv_apply (e : E) (x : 𝓗) : W e (W e⁻¹ x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    one_apply_eq_self]

/-- An isometric representation preserves the inner product. -/
theorem inner_apply_apply (hiso : ∀ e v, ‖W e v‖ = ‖v‖) (e : E) (x y : 𝓗) :
    inner ℂ (W e x) (W e y) = inner ℂ x y :=
  (LinearMap.norm_map_iff_inner_map_map (W e)).1 (hiso e) x y

/-- An operator of an isometric representation moves to its inverse across the inner product. -/
theorem inner_apply_left (hiso : ∀ e v, ‖W e v‖ = ‖v‖) (e : E) (x y : 𝓗) :
    inner ℂ (W e x) y = inner ℂ x (W e⁻¹ y) := by
  conv_lhs => rw [← apply_inv_apply (W := W) e y, inner_apply_apply hiso]

/-- The projection onto an invariant subspace commutes with the representation. -/
theorem FiniteInvariant.starProjection_comm (hiso : ∀ e v, ‖W e v‖ = ‖v‖)
    (V : FiniteInvariant W) (e : E) (x : 𝓗) :
    V.1.starProjection (W e x) = W e (V.1.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (V.2.2 e _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
  rw [← map_sub, inner_apply_left hiso, Submodule.starProjection_inner_eq_zero _ _ (V.2.2 _ w hw)]

variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [CompleteSpace 𝓗]

/-- The finite-dimensional invariant subspaces span a dense subspace. -/
theorem topologicalClosure_iSup_finiteInvariant (hW : ∀ v, Continuous fun e => W e v)
    (hiso : ∀ e v, ‖W e v‖ = ‖v‖) :
    (⨆ V : FiniteInvariant W, V.1).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  borelize E
  let μ : Measure E := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := E) (K₀ := ⊤)⟩
  let f : E → 𝓗 →L[ℂ] 𝓗 := fun e => rankOne ℂ (W e v) (W e v)
  have hfc : Continuous f :=
    (ContinuousLinearMap.smulRightL ℂ 𝓗 𝓗).continuous₂.comp
      (((innerSL ℂ).continuous.comp (hW v)).prodMk (hW v))
  have hf : Integrable f μ :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set A : 𝓗 →L[ℂ] 𝓗 := ∫ e, f e ∂μ with hA
  have hAapp : ∀ x, A x = ∫ e, inner ℂ (W e v) x • W e v ∂μ := fun x => by
    rw [hA, ContinuousLinearMap.integral_apply hf]; rfl
  have hcpt : IsCompactOperator A := by
    have hconv : Convex ℝ {T : 𝓗 →L[ℂ] 𝓗 | IsCompactOperator T} :=
      ((compactOperator (RingHom.id ℂ) 𝓗 𝓗).restrictScalars ℝ).convex
    refine hconv.integral_mem isClosed_setOfPred_isCompactOperator (ae_of_all _ fun e => ?_) hf
    refine (isCompactOperator_of_locallyCompactSpace_rng
      (T := (ContinuousLinearMap.toSpanSingleton ℂ (W e v)))).comp_clm (innerSL ℂ (W e v))
  have hint : ∀ x, Integrable (fun e => inner ℂ (W e v) x • W e v) μ := fun x =>
    (((hW v).inner continuous_const).smul (hW v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsymm : A.IsSymmetric := fun x y => by
    change inner ℂ (A x) y = inner ℂ x (A y)
    rw [← inner_conj_symm (A x) y, hAapp, hAapp, ← integral_inner (hint x), ← integral_inner
      (hint y), ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    simp only [inner_smul_right, map_mul, inner_conj_symm]
    ring
  have hcomm : ∀ h x, A (W h x) = W h (A x) := fun h x => by
    rw [hAapp, hAapp, ← (W h).integral_comp_comm (hint x),
      ← integral_mul_left_eq_self (fun e => inner ℂ (W e v) (W h x) • W e v) h]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    simp only [map_smul, map_mul, mul_apply_eq_comp, inner_apply_apply hiso]
  have hzero : ∀ V : FiniteInvariant W, ∀ x ∈ V.1, A x = 0 := fun V x hx => by
    rw [hAapp]
    refine integral_eq_zero_of_ae (ae_of_all _ fun e => ?_)
    have h0 : inner ℂ v (W e⁻¹ x) = 0 :=
      (Submodule.mem_orthogonal' _ _).1 hv _ (Submodule.mem_iSup_of_mem V (V.2.2 _ x hx))
    simp [inner_apply_left hiso, h0]
  have hA0 : A = 0 := by
    refine (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hcpt hsymm).1
      fun c hc => ?_
    by_contra h
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    have hinv : ∀ e, ∀ y ∈ Module.End.eigenspace (A : Module.End ℂ 𝓗) c,
        W e y ∈ Module.End.eigenspace (A : Module.End ℂ 𝓗) c := fun e y hy => by
      rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe] at hy ⊢
      rw [hcomm, hy, map_smul]
    have hxA := hx.apply_eq_smul
    rw [ContinuousLinearMap.coe_coe,
      hzero ⟨_, ContinuousLinearMap.finite_dimensional_eigenspace hcpt c h, hinv⟩ x hx.1] at hxA
    exact hx.2 ((smul_eq_zero.1 hxA.symm).resolve_left h)
  have hg : Continuous fun e => ‖inner ℂ (W e v) v‖ ^ 2 :=
    (((hW v).inner continuous_const).norm).pow 2
  have hgi : Integrable (fun e => ‖inner ℂ (W e v) v‖ ^ 2) μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : ∫ e, ‖inner ℂ (W e v) v‖ ^ 2 ∂μ = 0 := by
    have h : inner ℂ v (A v) = 0 := by simp [hA0]
    rw [hAapp, ← integral_inner (hint v)] at h
    have heq : ∀ e, inner ℂ v (inner ℂ (W e v) v • W e v) =
        ((‖inner ℂ (W e v) v‖ ^ 2 : ℝ) : ℂ) := fun e => by
      rw [inner_smul_right, ← inner_conj_symm v (W e v), RCLike.mul_conj]
      norm_cast
    simp_rw [heq, integral_complex_ofReal, Complex.ofReal_eq_zero] at h
    exact h
  have h1 := congrFun ((hg.ae_eq_iff_eq μ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun e => by positivity) hgi).1 h0)) 1
  simp only [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm] at h1
  have h2 : (‖v‖ ^ 2) ^ 2 = 0 := h1
  exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero h2))

/-- A compact operator is nearly fixed by the projections onto large invariant subspaces. -/
theorem exists_forall_norm_starProjection_mul_sub_le (hW : ∀ v, Continuous fun e => W e v)
    (hiso : ∀ e v, ‖W e v‖ = ‖v‖) {T : 𝓗 →L[ℂ] 𝓗} (hT : IsCompactOperator T) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V₀ : FiniteInvariant W, ∀ V, V₀ ≤ V → ‖V.1.starProjection * T - T‖ ≤ ε := by
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact
    (hT.isCompact_closure_image_closedBall (f := (T : 𝓗 →ₗ[ℂ] 𝓗)) 1) hε2
  have : IsDirected (FiniteInvariant W) (· ≤ ·) := ⟨FiniteInvariant.directed⟩
  have hnear : ∀ y : 𝓗, ∃ V : FiniteInvariant W, ∃ z ∈ V.1, ‖y - z‖ < ε / 2 := fun y => by
    have hy : y ∈ closure ((⨆ V : FiniteInvariant W, V.1 : Submodule ℂ 𝓗) : Set 𝓗) := by
      rw [← Submodule.topologicalClosure_coe,
        topologicalClosure_iSup_finiteInvariant hW hiso]
      trivial
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy _ hε2
    obtain ⟨V, hV⟩ :=
      (Submodule.mem_iSup_of_directed _ fun a b => FiniteInvariant.directed a b).1 hz
    exact ⟨V, z, hV, by rwa [← dist_eq_norm]⟩
  choose Vf zf hzV hz using hnear
  obtain ⟨V₀, hV₀⟩ := Finset.exists_le (ht.toFinset.image Vf)
  refine ⟨V₀, fun V hV => ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx => ?_⟩
  have hTx : T x ∈ closure ((T : 𝓗 →ₗ[ℂ] 𝓗) '' Metric.closedBall 0 1) :=
    subset_closure ⟨x, by simp [hx], rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover hTx)
  have hzmem : zf y ∈ V.1 :=
    hV (hV₀ _ (Finset.mem_image_of_mem _ (ht.mem_toFinset.2 hy)) (hzV y))
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have hmin : ‖T x - V.1.starProjection (T x)‖ ≤ ‖T x - zf y‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨zf y, hzmem⟩ : V.1)
  calc ‖(V.1.starProjection * T - T) x‖ = ‖T x - V.1.starProjection (T x)‖ := by
        rw [sub_apply, mul_apply_eq_comp, norm_sub_rev]
    _ ≤ ‖T x - y‖ + ‖y - zf y‖ := hmin.trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ ε := by linarith [hz y]

/-- A compact operator is approximated by its compressions to large invariant subspaces. -/
theorem exists_forall_norm_compress_lt (hW : ∀ v, Continuous fun e => W e v)
    (hiso : ∀ e v, ‖W e v‖ = ‖v‖) {T : 𝓗 →L[ℂ] 𝓗} (hT : IsCompactOperator T) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V₀ : FiniteInvariant W, ∀ V, V₀ ≤ V →
      ‖V.1.starProjection * T * V.1.starProjection - T‖ < ε := by
  have h4 : (0 : ℝ) < ε / 4 := by linarith
  obtain ⟨V₁, hV₁⟩ := exists_forall_norm_starProjection_mul_sub_le hW hiso hT h4
  have hS : IsCompactOperator (star T * V₁.1.starProjection) := by
    change IsCompactOperator (⇑(star T) ∘ V₁.1.starProjection)
    refine IsCompactOperator.clm_comp ?_ _
    exact (isCompactOperator_of_locallyCompactSpace_rng (T := V₁.1.subtypeL)).comp_clm
      V₁.1.orthogonalProjectionOnto
  obtain ⟨V₂, hV₂⟩ := exists_forall_norm_starProjection_mul_sub_le hW hiso hS h4
  obtain ⟨V₀, h₁, h₂⟩ := FiniteInvariant.directed V₁ V₂
  refine ⟨V₀, fun V hV => ?_⟩
  set P := V.1.starProjection
  set P₁ := V₁.1.starProjection
  have hP : ‖P‖ ≤ 1 := Submodule.starProjection_norm_le _
  have hP' : ‖P - 1‖ ≤ 1 := by
    rw [norm_sub_rev, ← Submodule.starProjection_orthogonal']
    exact Submodule.starProjection_norm_le _
  have hb : ‖P₁ * T * (P - 1)‖ ≤ ε / 4 := by
    have h := hV₂ V (h₂.trans hV)
    rw [← norm_star] at h
    rwa [← sub_one_mul, star_mul, star_mul, star_sub, star_one, star_star,
      (isSelfAdjoint_starProjection V.1).star_eq,
      (isSelfAdjoint_starProjection V₁.1).star_eq] at h
  have ha : ‖(T - P₁ * T) * (P - 1)‖ ≤ ε / 4 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev]
    calc ‖P₁ * T - T‖ * ‖P - 1‖ ≤ ε / 4 * 1 :=
          mul_le_mul (hV₁ V₁ le_rfl) hP' (norm_nonneg _) h4.le
      _ = ε / 4 := mul_one _
  calc ‖P * T * P - T‖
      = ‖P * ((T - P₁ * T) * (P - 1) + P₁ * T * (P - 1)) + (P * T - T)‖ := by
        congr 1; noncomm_ring
    _ ≤ ‖P‖ * (‖(T - P₁ * T) * (P - 1)‖ + ‖P₁ * T * (P - 1)‖) + ‖P * T - T‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))) le_rfl)
    _ ≤ 1 * (ε / 4 + ε / 4) + ε / 4 :=
        add_le_add (mul_le_mul hP (add_le_add ha hb) (by positivity) zero_le_one)
          (hV₁ V (h₁.trans hV))
    _ < ε := by linarith

end KTheory
