/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.SplittingFamily
import Canon.Lemmas.KTheory.FHT.Trivialisation.Intertwiners
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral

/-!
# Square integrable functions on a compact group with values in a Hilbert space

For a compact metrisable group `Q` with an invariant probability measure the continuous functions
are dense in `L²(Q, K)`, and so are the combinations of products of functions and vectors.  The
translations, and the pointwise application of strongly continuous families of unitary operators,
are isometries of `L²(Q, K)`.

## Main definitions

* `KTheory.L2Group.ofContinuous`: a continuous function in `L²`.
* `KTheory.L2Group.translate`: the translations.
* `KTheory.L2Group.pointwise`: the action of a family of unitary operators.

## Main results

* `KTheory.L2Group.span_ofContinuous_smul`: products of functions and vectors are dense.
* `KTheory.L2Group.translate_pointwise`: Fell's absorption.
* `KTheory.L2Group.continuous_pointwise`: the action is strongly continuous in parameters.
-/

open MeasureTheory Topology
open scoped ENNReal

noncomputable section

namespace KTheory.L2Group

variable {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A continuous function as an element of `L²`. -/
def ofContinuous : C(Q, K) →L[ℂ] Lp K 2 μ :=
  ContinuousMap.toLp 2 μ ℂ

omit [T2Space Q] in
/-- The inner product of continuous functions in `L²`. -/
theorem inner_ofContinuous (f f' : C(Q, K)) :
    inner ℂ (ofContinuous μ f) (ofContinuous μ f') = ∫ k, inner ℂ (f k) (f' k) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f'] with k h h'
  rw [ofContinuous, h, h']

/-- The continuous functions are dense. -/
theorem denseRange_ofContinuous [CompleteSpace K] :
    DenseRange (ofContinuous μ : C(Q, K) → Lp K 2 μ) :=
  ContinuousMap.toLp_denseRange K μ ℂ ENNReal.ofNat_ne_top

/-- The continuous functions span a dense subspace. -/
theorem span_ofContinuous [CompleteSpace K] :
    (Submodule.span ℂ (Set.range (ofContinuous μ : C(Q, K) → Lp K 2 μ))).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.1
    ((denseRange_ofContinuous μ).mono Submodule.subset_span)

/-- The product of a scalar function and a vector. -/
def smulConst (f : C(Q, ℂ)) (x : K) : C(Q, K) :=
  ⟨fun k => f k • x, f.continuous.smul continuous_const⟩

omit [CompactSpace Q] [T2Space Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q] in
/-- The value of the product of a function and a vector. -/
@[simp]
theorem smulConst_apply (f : C(Q, ℂ)) (x : K) (k : Q) : smulConst f x k = f k • x := rfl

omit [T2Space Q] in
/-- The inner product of products of functions and vectors. -/
theorem inner_ofContinuous_smulConst (f f' : C(Q, ℂ)) (x x' : K) :
    inner ℂ (ofContinuous μ (smulConst f x)) (ofContinuous μ (smulConst f' x')) =
      inner ℂ (ofContinuous μ f) (ofContinuous μ f') * inner ℂ x x' := by
  rw [inner_ofContinuous, inner_ofContinuous, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [smulConst_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

/-- **Products of functions and vectors are dense in `L²`**, for vectors that span densely. -/
theorem span_ofContinuous_smul [CompleteSpace K] {κ : Type*} {v : κ → K}
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.range fun q : C(Q, ℂ) × κ =>
      ofContinuous μ (smulConst q.1 (v q.2)))).topologicalClosure = ⊤ := by
  set S := (Submodule.span ℂ (Set.range fun q : C(Q, ℂ) × κ =>
      ofContinuous μ (smulConst q.1 (v q.2)))).topologicalClosure with hS
  have hvec : ∀ (f : C(Q, ℂ)) (x : K), ofContinuous μ (smulConst f x) ∈ S := fun f => by
    let L : K →ₗ[ℂ] C(Q, K) :=
      { toFun := smulConst f
        map_add' := fun x y => ContinuousMap.ext fun k => smul_add (f k) x y
        map_smul' := fun c x => ContinuousMap.ext fun k => smul_comm (f k) c x }
    have hc : Continuous L := ContinuousMap.continuous_of_continuous_uncurry _
      (show Continuous fun p : K × Q => f p.2 • p.1 by fun_prop)
    refine (Submodule.dense_iff_topologicalClosure_eq_top.2 hv).induction (fun x hx => ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage ((ofContinuous μ).continuous.comp hc))
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(f, i), rfl⟩)
    | zero => show ofContinuous μ (L 0) ∈ S; simp
    | add x y _ _ hx hy =>
      show ofContinuous μ (L (x + y)) ∈ S
      rw [map_add, map_add]
      exact S.add_mem hx hy
    | smul c x _ hx =>
      show ofContinuous μ (L (c • x)) ∈ S
      rw [map_smul, map_smul]
      exact S.smul_mem c hx
  have hcont : ∀ φ : C(Q, K), ofContinuous μ φ ∈ S := fun φ => by
    refine (Submodule.isClosed_topologicalClosure _).closure_subset (Metric.mem_closure_iff.2
      fun ε hε => ?_)
    obtain ⟨η, hη, hclose⟩ := Metric.continuous_iff.1 (ofContinuous μ).continuous φ ε hε
    set δ := η / 2 with hδ
    have hδ0 : 0 < δ := half_pos hη
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_range φ.continuous) hδ0
    let r : K → C(Q, ℝ) := fun c => ⟨fun k => max 0 (δ - ‖φ k - c‖), by fun_prop⟩
    have hsum : ∀ k, 0 < ∑ c ∈ ht.toFinset, r c k := fun k => by
      obtain ⟨c, hc, hkc⟩ := Set.mem_iUnion₂.1 (hcov ⟨k, rfl⟩)
      refine Finset.sum_pos' (fun c _ => le_max_left _ _) ⟨c, ht.mem_toFinset.2 hc, ?_⟩
      exact lt_max_of_lt_right (sub_pos.2 (mem_ball_iff_norm.1 hkc))
    let w : K → C(Q, ℝ) := fun c =>
      ⟨fun k => r c k / ∑ c' ∈ ht.toFinset, r c' k, (r c).continuous.div
        (continuous_finsetSum _ fun c' _ => (r c').continuous) fun k => (hsum k).ne'⟩
    refine ⟨∑ c ∈ ht.toFinset, ofContinuous μ
      (smulConst ⟨fun k => (w c k : ℂ), by fun_prop⟩ c), S.sum_mem fun c _ => hvec _ c, ?_⟩
    rw [dist_comm, ← map_sum]
    refine hclose _ ?_
    rw [dist_comm, dist_eq_norm]
    have hle : ‖φ - ∑ c ∈ ht.toFinset, smulConst ⟨fun k => (w c k : ℂ), by fun_prop⟩ c‖ ≤ δ := by
      refine (ContinuousMap.norm_le _ hδ0.le).2 fun k => ?_
      have h1 : ∑ c ∈ ht.toFinset, w c k = 1 := by
        simp only [w, ContinuousMap.coe_mk, ← Finset.sum_div, div_self (hsum k).ne']
      have he : φ k - ∑ c ∈ ht.toFinset, (w c k : ℂ) • c =
          ∑ c ∈ ht.toFinset, (w c k : ℂ) • (φ k - c) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [← Complex.ofReal_sum, h1, Complex.ofReal_one, one_smul]
      simp only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        smulConst_apply, ContinuousMap.coe_mk]
      rw [he]
      calc _ ≤ ∑ c ∈ ht.toFinset, ‖(w c k : ℂ) • (φ k - c)‖ := norm_sum_le _ _
        _ ≤ ∑ c ∈ ht.toFinset, w c k * δ := Finset.sum_le_sum fun c _ => by
            have h0 : 0 ≤ w c k := div_nonneg (le_max_left _ _) (hsum k).le
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
            rcases h0.eq_or_lt with h | h
            · simp [← h]
            · refine mul_le_mul_of_nonneg_left (le_of_not_gt fun hlt => ?_) h0
              refine h.ne' ?_
              simp [w, r, max_eq_left (sub_nonpos.2 hlt.le)]
        _ = δ := by rw [← Finset.sum_mul, h1, one_mul]
    exact hle.trans_lt (half_lt_self hη)
  rw [eq_top_iff, ← span_ofContinuous μ]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (Set.range_subset_iff.2 hcont))
    (Submodule.isClosed_topologicalClosure _)

variable [CompleteSpace K]

/-- A family of unitary operators applied to a continuous function pointwise. -/
def applyMap (U : Q → unitary (K →L[ℂ] K)) (hU : ∀ v, Continuous fun k => (U k : K →L[ℂ] K) v)
    (φ : C(Q, K)) : C(Q, K) :=
  ⟨fun k => (U k : K →L[ℂ] K) (φ k), continuous_unitary_apply hU φ.continuous⟩

/-- **A strongly continuous family of unitary operators acts on `L²`.** -/
theorem exists_pointwise (U : Q → unitary (K →L[ℂ] K))
    (hU : ∀ v, Continuous fun k => (U k : K →L[ℂ] K) v) :
    ∃ W : Lp K 2 μ ≃ₗᵢ[ℂ] Lp K 2 μ,
      ∀ φ, W (ofContinuous μ φ) = ofContinuous μ (applyMap U hU φ) := by
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_inner_eq (ofContinuous μ)
    (fun φ => ofContinuous μ (applyMap U hU φ)) (span_ofContinuous μ) fun φ φ' => by
      simp [inner_ofContinuous, applyMap, Unitary.inner_map_map]
  have hsurj : Function.Surjective J := by
    refine LinearIsometry.surjective_of_dense J _ (span_ofContinuous μ) fun φ => ?_
    have hU' : ∀ v, Continuous fun k => ((U k)⁻¹ : unitary (K →L[ℂ] K)).1 v := fun v =>
      continuous_iff_continuousAt.2 fun k => by
        simpa [ContinuousAt, ← Unitary.star_eq_inv] using
          tendsto_star_apply (u := U) (fun x => (hU x).tendsto k) v
    refine ⟨ofContinuous μ (applyMap (fun k => (U k)⁻¹) hU' φ), (hJ _).trans
      (congrArg _ (ContinuousMap.ext fun k => ?_))⟩
    exact apply_star_apply (U k) (φ k)
  exact ⟨LinearIsometryEquiv.ofSurjective J hsurj, hJ⟩

/-- The action of a strongly continuous family of unitary operators on `L²`. -/
def pointwise (U : Q → unitary (K →L[ℂ] K)) (hU : ∀ v, Continuous fun k => (U k : K →L[ℂ] K) v) :
    Lp K 2 μ ≃ₗᵢ[ℂ] Lp K 2 μ :=
  (exists_pointwise μ U hU).choose

/-- The action on a continuous function is pointwise. -/
@[simp]
theorem pointwise_ofContinuous (U : Q → unitary (K →L[ℂ] K))
    (hU : ∀ v, Continuous fun k => (U k : K →L[ℂ] K) v) (φ : C(Q, K)) :
    pointwise μ U hU (ofContinuous μ φ) = ofContinuous μ (applyMap U hU φ) :=
  (exists_pointwise μ U hU).choose_spec φ

/-- **The action depends strongly continuously on parameters.** -/
theorem continuous_pointwise {B : Type*} [TopologicalSpace B] (U : B → Q → unitary (K →L[ℂ] K))
    (hU : ∀ v, Continuous fun z : B × Q => (U z.1 z.2 : K →L[ℂ] K) v) (ξ : Lp K 2 μ) :
    Continuous fun b => pointwise μ (U b) (fun v => (hU v).comp (continuous_const.prodMk
      continuous_id)) ξ := by
  refine Metric.continuous_iff'.2 fun b ε hε => ?_
  obtain ⟨φ, hφ⟩ := (denseRange_ofContinuous μ).exists_dist_lt ξ (by linarith : 0 < ε / 3)
  have hc : Continuous fun b => applyMap (U b)
      (fun v => (hU v).comp (continuous_const.prodMk continuous_id)) φ :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_unitary_apply hU (φ.continuous.comp continuous_snd))
  filter_upwards [Metric.continuous_iff'.1 ((ofContinuous μ).continuous.comp hc) b (ε / 3)
    (by linarith)] with b' hb'
  simp only [Function.comp_apply] at hb'
  have hV : ∀ b v, Continuous fun k => (U b k : K →L[ℂ] K) v := fun b v =>
    (hU v).comp (continuous_const.prodMk continuous_id)
  refine (dist_triangle4 _ (pointwise μ (U b') (hV b') (ofContinuous μ φ))
    (pointwise μ (U b) (hV b) (ofContinuous μ φ)) _).trans_lt ?_
  rw [LinearIsometryEquiv.dist_map, LinearIsometryEquiv.dist_map, pointwise_ofContinuous,
    pointwise_ofContinuous, dist_comm (ofContinuous μ φ) ξ]
  linarith

section Translation

variable [Group Q] [IsTopologicalGroup Q] [μ.IsMulLeftInvariant]

/-- A continuous function translated on the left. -/
def translateMap (g : Q) (φ : C(Q, K)) : C(Q, K) :=
  ⟨fun k => φ (g⁻¹ * k), φ.continuous.comp (continuous_const.mul continuous_id)⟩

omit [CompactSpace Q] [T2Space Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
  [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- The value of a translate. -/
@[simp]
theorem translateMap_apply (g : Q) (φ : C(Q, K)) (k : Q) : translateMap g φ k = φ (g⁻¹ * k) := rfl

/-- **The translations act on `L²`.** -/
theorem exists_translate (g : Q) : ∃ L : Lp K 2 μ →ₗᵢ[ℂ] Lp K 2 μ,
    ∀ φ, L (ofContinuous μ φ) = ofContinuous μ (translateMap g φ) :=
  exists_linearIsometry_of_inner_eq _ _ (span_ofContinuous μ) fun φ φ' => by
    rw [inner_ofContinuous, inner_ofContinuous]
    exact (integral_mul_left_eq_self (fun k => inner ℂ (φ k) (φ' k)) g⁻¹).symm

/-- The left translation by an element of the group. -/
def translate (g : Q) : Lp K 2 μ →ₗᵢ[ℂ] Lp K 2 μ :=
  (exists_translate μ g).choose

/-- The translate of a continuous function. -/
@[simp]
theorem translate_ofContinuous (g : Q) (φ : C(Q, K)) :
    translate μ g (ofContinuous μ φ) = ofContinuous μ (translateMap g φ) :=
  (exists_translate μ g).choose_spec φ

/-- A translation moves to the inverse translation across the inner product. -/
theorem inner_translate_left (g : Q) (ξ η : Lp K 2 μ) :
    inner ℂ (translate μ g ξ) η = inner ℂ ξ (translate μ g⁻¹ η) := by
  refine (denseRange_ofContinuous μ).induction_on₂
    (isClosed_eq (Continuous.inner ((translate μ g).continuous.comp continuous_fst) continuous_snd)
      (continuous_fst.inner ((translate μ g⁻¹).continuous.comp continuous_snd)))
      (fun φ φ' => ?_) ξ η
  rw [translate_ofContinuous, translate_ofContinuous, inner_ofContinuous, inner_ofContinuous,
    ← integral_mul_left_eq_self (fun k => inner ℂ (translateMap g φ k) (φ' k)) g]
  simp

/-- **Fell's absorption**: a family that carries the cocycle `a` turns translations into the
operators of `a` composed with translations. -/
theorem translate_pointwise (g : Q) (a : unitary (K →L[ℂ] K))
    (U U' : Q → unitary (K →L[ℂ] K)) (hU : ∀ v, Continuous fun k => (U k : K →L[ℂ] K) v)
    (hU' : ∀ v, Continuous fun k => (U' k : K →L[ℂ] K) v)
    (h : ∀ k, a * U (g⁻¹ * k) = U' k) (ξ : Lp K 2 μ) :
    pointwise μ (fun _ => a) (fun _ => continuous_const) (translate μ g (pointwise μ U hU ξ)) =
      pointwise μ U' hU' (translate μ g ξ) := by
  refine (denseRange_ofContinuous μ).induction_on ξ (isClosed_eq
    ((pointwise μ _ _).continuous.comp
      ((translate μ g).continuous.comp (pointwise μ U hU).continuous))
    ((pointwise μ U' hU').continuous.comp (translate μ g).continuous)) fun φ => ?_
  simp only [pointwise_ofContinuous, translate_ofContinuous]
  refine congrArg _ (ContinuousMap.ext fun k => ?_)
  simp [applyMap, ← h]

end Translation

end KTheory.L2Group
