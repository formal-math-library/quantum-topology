/-
Sections which are smooth off a thin set, with bounded iterates of an operator of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Evaluation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic
import Canon.Lemmas.SpectralFlow.RegularScale.WeakImages

/-!
# Extension over thin sets

Let a section over a closed manifold be smooth off a thin set, and let all iterates of an operator
of Dirac type be bounded on it there.  Then the section extends smoothly over the set: its products
with functions which vanish near the set converge in the mean to a weak solution everywhere.

## Main results

* `FurtherProofs.InstantonKnot.IsThin.exists_isSmooth_of_iterate`: the extension.
-/

open Set Module MeasureTheory Manifold Filter Topology UniformSpace
open scoped Manifold ContDiff RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {S : Set M}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivatives of a smooth function along the frame are measurable. -/
private theorem measurable_frameDeriv {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (i : Fin n) :
    Measurable (frameDeriv T.frame i f) := by
  have h1 := (MetricBundle.isSmooth_trivial (T := T).2 hf).stronglyMeasurable_deriv i
  rw [funext (MetricBundle.deriv_trivial i f)] at h1
  exact h1.measurable

/-- A sequence of functions which vanish near a thin set and tend to one in the mean. -/
theorem IsThin.exists_seq (hS : IsThin T S) : ∃ η : ℕ → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) ∞ (η k)) ∧
    (∀ k x, η k x ∈ Icc 0 1) ∧ (∀ k, ∀ᶠ x in 𝓝ˢ S, η k x = 0) ∧
    Tendsto (fun k => ∫⁻ x, ‖1 - η k x‖ₑ ∂T.volume) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => ∫⁻ x, ‖frameDeriv T.frame i (η k) x‖ₑ ∂T.volume) atTop (𝓝 0) := by
  choose η h1 h2 h3 h4 h5 using fun k : ℕ =>
    hS.exists_cutoff (k : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  have h0 {f : ℕ → ℝ≥0∞} (hf : ∀ k, f k ≤ (k : ℝ≥0∞)⁻¹) : Tendsto f atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (fun _ => zero_le) hf
  exact ⟨η, h1, h2, h3, h0 h4, fun i => h0 fun k => h5 k i⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- Inner products with sections which tend to zero in the mean. -/
private theorem tendsto_inner_zero {ι : Type*} {f : Filter ι} {r v : ι → SmoothSection F}
    {a : ι → M → ℝ≥0∞} {B : ℝ≥0} (hr : ∀ i x, ‖r i x‖ₑ ≤ a i x) (hv : ∀ i x, ‖v i x‖ₑ ≤ B)
    (ha : Tendsto (fun i => ∫⁻ x, a i x ∂T.volume) f (𝓝 0)) :
    Tendsto (fun i => ⟪r i, v i⟫) f (𝓝 0) := by
  have h1 (i : ι) : ‖⟪r i, v i⟫‖ₑ ≤ (∫⁻ x, a i x ∂T.volume) * B := by
    rw [SmoothSection.inner_def, ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
    refine le_trans ?_ (mul_le_mul' (hr i x) (hv i x))
    exact (ENNReal.coe_le_coe.2 (nnnorm_inner_le_nnnorm (r i x) (v i x))).trans_eq
      (ENNReal.coe_mul _ _)
  have h2 := ENNReal.Tendsto.mul_const (b := (B : ℝ≥0∞)) ha (.inr ENNReal.coe_ne_top)
  rw [zero_mul] at h2
  exact tendsto_zero_iff_enorm_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h1)

/-- The products of a bounded section with functions which tend to one in the mean. -/
private theorem cauchySeq_smul {η : ℕ → M → ℝ} (hη : ∀ k, Continuous (η k))
    (h01 : ∀ k x, η k x ∈ Icc 0 1)
    (hηi : Tendsto (fun k => ∫⁻ x, ‖1 - η k x‖ₑ ∂T.volume) atTop (𝓝 0)) {u : M → V} {C : ℝ≥0}
    (hu : ∀ x, ‖u x‖ₑ ≤ C) {w : ℕ → SmoothSection F} (hw : ∀ k x, w k x = η k x • u x) :
    CauchySeq w := by
  have h1 (p : ℕ × ℕ) (x : M) : ‖(w p.1 - w p.2) x‖ₑ ≤ (‖1 - η p.1 x‖ₑ + ‖1 - η p.2 x‖ₑ) * C := by
    rw [SmoothSection.coe_sub, Pi.sub_apply, hw, hw, ← sub_smul, enorm_smul, add_comm]
    refine mul_le_mul' ?_ (hu x)
    rw [← sub_sub_sub_cancel_left _ _ 1]
    exact enorm_sub_le
  have h2 (p : ℕ × ℕ) (x : M) : ‖(w p.1 - w p.2) x‖ₑ ≤ C := by
    rw [SmoothSection.coe_sub, Pi.sub_apply, hw, hw, ← sub_smul, enorm_smul]
    refine (mul_le_mul' ?_ (hu x)).trans_eq (one_mul _)
    rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(h01 p.1 x).1, (h01 p.2 x).2], by linarith [(h01 p.1 x).2, (h01 p.2 x).1]⟩
  have h3 : Tendsto (fun p : ℕ × ℕ => ∫⁻ x, (‖1 - η p.1 x‖ₑ + ‖1 - η p.2 x‖ₑ) * C ∂T.volume) atTop
      (𝓝 0) := by
    have h4 := ENNReal.Tendsto.mul_const (b := (C : ℝ≥0∞))
      ((hηi.comp tendsto_fst).add (hηi.comp tendsto_snd)) (.inr ENNReal.coe_ne_top)
    rw [prod_atTop_atTop_eq, add_zero, zero_mul] at h4
    refine h4.congr fun p => ?_
    have hm : Measurable fun x => ‖1 - η p.1 x‖ₑ := (continuous_const.sub (hη p.1)).enorm.measurable
    rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top, lintegral_add_left hm]
    rfl
  have h4 := (tendsto_inner_zero h1 h2 h3).sqrt
  rw [Real.sqrt_zero] at h4
  refine cauchySeq_iff_tendsto_dist_atTop_0.2 (h4.congr fun p => ?_)
  rw [dist_eq_norm, norm_eq_sqrt_real_inner]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The values of a smooth section are bounded. -/
private theorem exists_enorm_le (v : SmoothSection F) : ∃ B : ℝ≥0, ∀ x, ‖v x‖ₑ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_range v.isSmooth.continuous_norm).bddAbove
  refine ⟨B.toNNReal, fun x => ?_⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hB ⟨x, rfl⟩)

variable {γ : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F γ)
  (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫)
  (hcl : ∀ i j p, γ i (γ j p) + γ j (γ i p) = (if i = j then (-2 : ℝ) else 0) • p)
include h hs hcl

/-- **Extension over thin sets.**  A section which is smooth off a thin set and on which all
iterates of a skew operator with the Clifford relations are bounded there extends smoothly. -/
theorem IsThin.exists_isSmooth_of_iterate (hS : IsThin T S) {u : M → V}
    (hu : ∀ x ∉ S, F.IsSmoothAt u x)
    (hb : ∀ l : ℕ, ∃ C : ℝ, ∀ x ∉ S, ‖(F.symbolOperator γ)^[l] u x‖ ≤ C) :
    ∃ v, F.IsSmooth v ∧ ∀ x ∉ S, v x = u x := by
  obtain ⟨η, hη, h01, hη0, hηi, hηd⟩ := hS.exists_seq
  obtain ⟨a, b, hD⟩ := h.exists_isDirac hs hcl (h.isSymmetric_operator hs) (Y := 0) fun u x =>
    (add_zero _).symm
  let U (l : ℕ) : M → V := Sᶜ.indicator ((F.symbolOperator γ)^[l] u)
  have hU (l : ℕ) {x : M} (hx : x ∉ S) : U l =ᶠ[𝓝 x] (F.symbolOperator γ)^[l] u := by
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hUs (l : ℕ) (x : M) (hx : x ∉ S) : F.IsSmoothAt (U l) x :=
    (h.isSmoothAt_iterate (hu x hx) l).congr_of_eventuallyEq (hU l hx)
  choose C hC using hb
  have hUb (l : ℕ) (x : M) : ‖U l x‖ₑ ≤ (C l).toNNReal := by
    by_cases hx : x ∈ S
    · simp [U, hx]
    · rw [(hU l hx).eq_of_nhds, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC l x hx)
  let w (l k : ℕ) : SmoothSection F :=
    .mk F (fun x => η k x • U l x) (MetricBundle.isSmooth_smul_of_eventually (hη k) (hη0 k) (hUs l))
  have hw (l k : ℕ) (x : M) : w l k x = η k x • U l x := rfl
  have hDw (l k : ℕ) (x : M) : (h.operator (w l k) - w (l + 1) k) x =
      ∑ i, frameDeriv T.frame i (η k) x • γ i (U l x) := by
    rw [SmoothSection.coe_sub, Pi.sub_apply, hw]
    by_cases hx : x ∈ S
    · have h1 : w l k =ᶠ[𝓝 x] (0 : SmoothSection F) := by
        filter_upwards [nhds_le_nhdsSet hx (hη0 k)] with y hy
        rw [hw, hy, zero_smul, SmoothSection.coe_zero, Pi.zero_apply]
      have h2 : h.operator (w l k) x = h.operator 0 x := by
        simp only [h.operator_apply, MetricBundle.deriv_congr_of_eventuallyEq h1]
      simp [h2, U, hx]
    · have h1 : ∑ i, γ i (F.deriv i (U l) x) = U (l + 1) x := by
        simp only [MetricBundle.deriv_congr_of_eventuallyEq (hU l hx)]
        rw [← F.symbolOperator_apply, (hU (l + 1) hx).eq_of_nhds, Function.iterate_succ_apply']
      rw [← h1, h.operator_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := MetricBundle.deriv_smul (i := i) ((hη k x).mdifferentiableAt (by simp))
        (hUs l x hx).isDiffAt
      rw [show F.deriv i (w l k) x = _ from h2, map_add, map_smul, map_smul, add_sub_cancel_right]
  have hc (l : ℕ) : CauchySeq (w l) :=
    cauchySeq_smul (fun k => (hη k).continuous) h01 hηi (hUb l) (hw l)
  choose X hX using fun l => cauchySeq_tendsto_of_complete
    ((Completion.uniformContinuous_coe (SmoothSection F)).comp_cauchySeq (hc l))
  have hi (l : ℕ) (v : SmoothSection F) : Tendsto (fun k => ⟪w l k, v⟫) atTop (𝓝 ⟪X l, v⟫) := by
    refine ((hX l).inner (𝕜 := ℝ) (tendsto_const_nhds (x := (v : Completion _)))).congr fun k => ?_
    exact Completion.inner_coe _ _
  have hXD (l : ℕ) (v : SmoothSection F) :
      ⟪X l, (h.operator v : Completion (SmoothSection F))⟫ = ⟪X (l + 1), v⟫ := by
    obtain ⟨B, hB⟩ := exists_enorm_le v
    have h1 (k : ℕ) (x : M) : ‖(h.operator (w l k) - w (l + 1) k) x‖ₑ ≤
        ∑ i, ‖frameDeriv T.frame i (η k) x‖ₑ * (‖γ i‖₊ * (C l).toNNReal : ℝ≥0) := by
      rw [hDw]
      refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [enorm_smul, ENNReal.coe_mul]
      refine mul_le_mul' le_rfl (((γ i).le_opENorm _).trans (mul_le_mul' le_rfl (hUb l x)))
    have h2 : Tendsto (fun k => ∫⁻ x, ∑ i, ‖frameDeriv T.frame i (η k) x‖ₑ *
        (‖γ i‖₊ * (C l).toNNReal : ℝ≥0) ∂T.volume) atTop (𝓝 0) := by
      have h3 := tendsto_finsetSum .univ fun i _ => ENNReal.Tendsto.mul_const
        (b := ((‖γ i‖₊ * (C l).toNNReal : ℝ≥0) : ℝ≥0∞)) (hηd i) (.inr ENNReal.coe_ne_top)
      simp only [zero_mul, Finset.sum_const_zero] at h3
      refine h3.congr fun k => ?_
      rw [lintegral_finsetSum _ fun i _ => ((measurable_frameDeriv (hη k) i).enorm.mul_const _)]
      exact Finset.sum_congr rfl fun i _ => (lintegral_mul_const' _ _ ENNReal.coe_ne_top).symm
    have h3 := (tendsto_inner_zero h1 (fun _ => hB) h2).add (hi (l + 1) v)
    rw [zero_add] at h3
    refine tendsto_nhds_unique (hi l (h.operator v)) (h3.congr fun k => ?_)
    rw [inner_sub_left, sub_add_cancel, h.isSymmetric_operator hs]
  obtain ⟨v, hv⟩ := hD.exists_embed_eq_of_mem_range 0
    (hD.solvableOperator.mem_range_inclusion_pow_of_inner hXD · 0)
  refine ⟨v, v.isSmooth, fun x hx => ?_⟩
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I hS.isClosed
    (isClosed_singleton (x := x)) (disjoint_singleton_right.2 hx)
  have hφ := φ.contMDiff
  let m (s : SmoothSection F) : SmoothSection F := .mk F (fun x => φ x • s x) (s.isSmooth.smul hφ)
  have hm (s t : SmoothSection F) : ⟪m s, t⟫ = ⟪s, m t⟫ := by
    rw [SmoothSection.inner_def, SmoothSection.inner_def]
    exact integral_congr_ae (.of_forall fun x =>
      (real_inner_smul_left _ _ _).trans (real_inner_smul_right _ _ _).symm)
  let p : SmoothSection F := .mk F (fun x => φ x • U 0 x)
    (MetricBundle.isSmooth_smul_of_eventually hφ hφ0 (hUs 0))
  have h0 : m v - p = 0 := by
    obtain ⟨A, hA⟩ := exists_enorm_le p
    obtain ⟨B, hB⟩ := exists_enorm_le (m v - p)
    have h1 (k : ℕ) (x : M) : ‖(p - m (w 0 k)) x‖ₑ ≤ ‖1 - η k x‖ₑ * A := by
      have h2 : (p - m (w 0 k)) x = (1 - η k x) • p x := by
        show φ x • U 0 x - φ x • η k x • U 0 x = (1 - η k x) • φ x • U 0 x
        module
      rw [h2, enorm_smul]
      exact mul_le_mul' le_rfl (hA x)
    have h2 := ENNReal.Tendsto.mul_const (b := (A : ℝ≥0∞)) hηi (.inr ENNReal.coe_ne_top)
    rw [zero_mul] at h2
    have h3 := (tendsto_inner_zero h1 (fun _ => hB) (h2.congr fun k =>
      (lintegral_mul_const' _ _ ENNReal.coe_ne_top).symm)).add (hi 0 (m (m v - p)))
    rw [← hv, hD.solvableOperator.embed_zero, Completion.inner_coe, ← hm, zero_add] at h3
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, sub_eq_zero]
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun k => ?_)
    rw [← hm, inner_sub_left, sub_add_cancel]
  have h1 : φ x • v x - φ x • U 0 x = 0 := congrArg (fun s : SmoothSection F => s x) h0
  rwa [hφ1.self_of_nhdsSet x rfl, one_smul, one_smul, (hU 0 hx).eq_of_nhds, sub_eq_zero] at h1

end FurtherProofs.InstantonKnot
