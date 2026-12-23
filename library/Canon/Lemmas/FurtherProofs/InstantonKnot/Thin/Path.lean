/-
Paths of sections off a thin set.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Evaluation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Orders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.BoundedPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Extension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Orders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.TimeOrder

/-!
# Paths of sections off a thin set

On a closed Riemannian manifold let a path of sections be smooth off a thin set, and let the powers
of an operator of Dirac type on its derivatives in time be bounded by a weight of the time.  Then
the path is a smooth section over the cylinder, and its covariant derivatives are bounded by the
weight.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.exists_isSmooth_cylinder_of_iterate`
-/

open Set Module MeasureTheory Manifold Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {S : Set M} {u : ℝ → M → V}

/-- The derivative along the line of a section which is smooth at a point. -/
theorem MetricBundle.IsSmoothAt.cylinder_deriv_zero {f : ℝ × M → V} {p : ℝ × M}
    (hf : F.cylinder.IsSmoothAt f p) : F.cylinder.IsSmoothAt (F.cylinder.deriv 0 f) p :=
  (isParallel_fstL.comp ((F.isParallel_cylinder_prod F.forms).comp
    F.isParallel_consForm.symm)).isSmoothAt hf.gradient

/-- The derivatives in time of a path of sections which is smooth off a closed set. -/
private theorem isSmoothAt_iteratedDeriv (hS : IsClosed S)
    (hu : ∀ t, ∀ x ∉ S, F.cylinder.IsSmoothAt (fun p => u p.1 p.2) (t, x)) (j : ℕ) (t : ℝ) {x : M}
    (hx : x ∉ S) :
    F.cylinder.IsSmoothAt (fun p => iteratedDeriv j (fun s => u s p.2) p.1) (t, x) := by
  induction j generalizing t x with
  | zero => simpa only [iteratedDeriv_zero] using hu t x hx
  | succ j ih =>
    refine (ih t hx).cylinder_deriv_zero.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hS.isOpen_compl.mem_nhds hx)] with p hp
    rw [iteratedDeriv_succ, MetricBundle.cylinder_deriv_zero (ih p.1 hp).isDiffAt]

/-- The derivatives in time, at a point. -/
private theorem hasDerivAt_iteratedDeriv (hS : IsClosed S)
    (hu : ∀ t, ∀ x ∉ S, F.cylinder.IsSmoothAt (fun p => u p.1 p.2) (t, x)) (j : ℕ) (t : ℝ) {x : M}
    (hx : x ∉ S) : HasDerivAt (iteratedDeriv j fun s => u s x)
      (iteratedDeriv (j + 1) (fun s => u s x) t) t := by
  have h1 := MetricBundle.hasDerivAt_cylinder (isSmoothAt_iteratedDeriv hS hu j t hx).isDiffAt
  rw [iteratedDeriv_succ]
  exact h1.differentiableAt.hasDerivAt

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [FiniteDimensional ℝ V] in
/-- Bounds of a smooth section off a thin set are bounds everywhere. -/
theorem IsThin.norm_le (hS : IsThin T S) {f : M → V} (hf : F.IsSmooth f) {c : ℝ}
    (h : ∀ x ∉ S, ‖f x‖ ≤ c) (x : M) : ‖f x‖ ≤ c :=
  hS.dense_compl.induction (P := fun x => ‖f x‖ ≤ c) h
    (isClosed_le hf.continuous_norm continuous_const) x

variable [T2Space M] [CompactSpace M]

/-- A path of smooth sections with derivatives off a thin set is differentiable. -/
private theorem hasDerivAt_section (hS : IsThin T S) {q : ℕ → ℝ → SmoothSection F}
    (hq : ∀ j t, ∀ x ∉ S, HasDerivAt (fun s => q j s x) (q (j + 1) t x) t)
    (hb : ∀ j K, ∃ C : ℝ, ∀ t ∈ Icc (-K) K, ∀ x ∉ S, ‖q j t x‖ ≤ C) (j : ℕ) (t : ℝ) :
    HasDerivAt (q j) (q (j + 1) t) t := by
  obtain ⟨C, hC, hCv⟩ := SmoothSection.exists_norm_le F
  obtain ⟨L, hL⟩ := hb (j + 2) (|t| + 1)
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound (C * |L|) ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)
  filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
  have hst : ∀ r ∈ uIcc t s, r ∈ Icc (-(|t| + 1)) (|t| + 1) := fun r hr => by
    have h2 : r ∈ Metric.ball t 1 := (convex_ball t 1).ordConnected.uIcc_subset
      (Metric.mem_ball_self one_pos) hs hr
    have h3 := abs_sub_abs_le_abs_sub r t
    rw [Metric.mem_ball, Real.dist_eq] at h2
    exact abs_le.1 (by linarith)
  rw [norm_pow, norm_norm, Real.norm_eq_abs, mul_assoc]
  refine hCv _ _ (by positivity) (hS.norm_le (SmoothSection.isSmooth _) fun x hx => ?_)
  have h1 : ∀ r ∈ uIcc t s, ‖q (j + 1) r x - q (j + 1) t x‖ ≤ |L| * |s - t| := fun r hr => by
    refine ((convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => q (j + 1) r x) (fun r _ => (hq (j + 1) r x hx).hasDerivWithinAt)
      (fun r hr => (hL r (hst r hr) x hx).trans (le_abs_self L)) left_mem_uIcc hr).trans ?_
    exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) (abs_nonneg L)
  have h2 := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => q j r x - r • q (j + 1) t x)
    (fun r _ => ((hq j r x hx).sub ((hasDerivAt_id r).smul_const _)).hasDerivWithinAt)
    (fun r hr => by simpa using h1 r hr) left_mem_uIcc right_mem_uIcc
  rw [mul_assoc, Real.norm_eq_abs (s - t), ← pow_two] at h2
  refine le_of_eq_of_le (congrArg norm ?_) h2
  show q j s x - q j t x - (s - t) • q (j + 1) t x = _
  rw [sub_smul]
  abel

variable {γ : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F γ)
  (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫)
  (hcl : ∀ i j p, γ i (γ j p) + γ j (γ i p) = (if i = j then (-2 : ℝ) else 0) • p)
include h hs hcl

/-- Paths of smooth sections with bounded derivatives are smooth sections over the cylinder. -/
private theorem isSmooth_path {q : ℕ → ℝ → SmoothSection F}
    (hq : ∀ j t, HasDerivAt (q j) (q (j + 1) t) t)
    (hb : ∀ m j K, ∃ C : ℝ≥0, ∀ t ∈ Icc (-K) K, ∀ x, F.orderSize m (q j t) x ≤ C) (j : ℕ) :
    F.cylinder.IsSmooth fun p => q j p.1 p.2 := by
  obtain ⟨a, b, hD⟩ := h.exists_isDirac hs hcl (h.isSymmetric_operator hs) (Y := 0)
    fun _ _ => (add_zero _).symm
  have h1 (m j : ℕ) (K : ℝ) :
      ∃ C : ℝ, ∀ t ∈ Icc (-K) K, ‖hD.solvableOperator.embed m (q j t)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb m j K
    have h2 : (C : ℝ≥0∞) • T.volume univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ := ENNReal.mul_ne_top
      ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
    obtain ⟨C', hC'⟩ := hD.exists_norm_pow_le_of_read (m := m) (p := fun t : Icc (-K) K => q j t)
      (MetricBundle.isBddSobolev_read_iff.2 ⟨_, fun t => (eLpNorm_le_of_ae_enorm_bound
        (.of_forall fun x => hC t t.2 x)).trans_eq (ENNReal.coe_toNNReal h2).symm⟩)
    exact ⟨C', fun t ht => (hD.solvableOperator.norm_embed m _).trans_le (hC' ⟨t, ht⟩)⟩
  have h2 := (MetricBundle.isSmoothFamily_iff (U := univ) (f := q j)).2 fun c =>
    hD.contDiffOn_read_of_embed (fun m =>
      (contDiff_embed_of_bound hD.solvableOperator hq h1 m j).contDiffOn) c
  exact fun k => (h2 k).mono fun _ hz => ⟨mem_univ _, hz⟩

/-- **Paths of sections off a thin set.**  If the powers of an operator of Dirac type on the
derivatives in time are bounded by a weight of the time, the path extends to a smooth section over
the cylinder whose covariant derivatives are bounded by the weight. -/
theorem IsThin.exists_isSmooth_cylinder_of_iterate (hS : IsThin T S) {w : ℝ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hwb : ∀ K, ∃ C, ∀ t ∈ Icc (-K) K, w t ≤ C) {u : ℝ → M → V}
    (hu : ∀ t, ∀ x ∉ S, F.cylinder.IsSmoothAt (fun p => u p.1 p.2) (t, x))
    (hb : ∀ j l : ℕ, ∃ C : ℝ, ∀ t, ∀ x ∉ S,
      ‖(F.symbolOperator γ)^[l] (fun y => iteratedDeriv j (fun s => u s y) t) x‖ ≤ C * w t) :
    ∃ v : ℝ × M → V, F.cylinder.IsSmooth v ∧ (∀ t, ∀ x ∉ S, v (t, x) = u t x) ∧
      ∀ m, ∃ C : ℝ≥0, ∀ p, F.cylinder.orderSize m v p ≤ C * ENNReal.ofReal (w p.1) := by
  choose C hC using hb
  have h1 (j : ℕ) (t : ℝ) : ∃ v : SmoothSection F, ∀ x ∉ S,
      v x = iteratedDeriv j (fun s => u s x) t := by
    obtain ⟨v, hv, hvu⟩ := hS.exists_isSmooth_of_iterate h hs hcl
      (u := fun x => iteratedDeriv j (fun s => u s x) t) (fun x hx =>
        ContMDiffAt.comp (f := fun y => (t, y)) x (isSmoothAt_iteratedDeriv hS.isClosed hu j t hx)
          (contMDiffAt_const.prodMk contMDiffAt_id)) fun l => ⟨C j l * w t, hC j l t⟩
    exact ⟨.mk F v hv, hvu⟩
  choose q hq using h1
  have h2 (j l : ℕ) (t : ℝ) (x : M) : ‖(F.symbolOperator γ)^[l] (q j t) x‖ ≤ |C j l| * w t := by
    refine hS.norm_le (F := F) (MetricBundle.isSmooth_iff.2 fun y =>
      h.isSmoothAt_iterate ((q j t).isSmooth.isSmoothAt y) l) (fun y hy => ?_) x
    have h3 : ⇑(q j t) =ᶠ[𝓝 y] fun y => iteratedDeriv j (fun s => u s y) t := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hy] with z hz using hq j t z hz
    rw [(MetricBundle.iterate_symbolOperator_congr h3 l).eq_of_nhds]
    exact (hC j l t y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hw t))
  have h3 (m j : ℕ) : ∃ D : ℝ≥0, ∀ t x, F.orderSize m (q j t) x ≤ D * ENNReal.ofReal (w t) := by
    obtain ⟨D, hD⟩ := exists_orderSize_le_of_iterate h hs hcl m
    set R := (∑ l ∈ Finset.range (m + n + 1), |C j l|).toNNReal with hR
    refine ⟨D * R, fun t x => ?_⟩
    refine (hD _ (q j t).isSmooth (R * (w t).toNNReal) (fun l hl x => (h2 j l t x).trans ?_)
      x).trans_eq ?_
    · rw [NNReal.coe_mul, Real.coe_toNNReal _ (hw t), hR, Real.coe_toNNReal _ (by positivity)]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l => |C j l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) (hw t)
    · rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc]
      rfl
  have h4 (m j : ℕ) (K : ℝ) : ∃ D : ℝ≥0, ∀ t ∈ Icc (-K) K, ∀ x, F.orderSize m (q j t) x ≤ D := by
    obtain ⟨D, hD⟩ := h3 m j
    obtain ⟨B, hB⟩ := hwb K
    refine ⟨D * B.toNNReal, fun t ht x => (hD t x).trans ?_⟩
    rw [ENNReal.coe_mul]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hB t ht))
  have h5 (j : ℕ) (t : ℝ) (x : M) (hx : x ∉ S) :
      HasDerivAt (fun s => q j s x) (q (j + 1) t x) t := by
    rw [hq _ t x hx]
    exact (hasDerivAt_iteratedDeriv hS.isClosed hu j t hx).congr_of_eventuallyEq
      (.of_forall fun s => hq j s x hx)
  have h6 := isSmooth_path h hs hcl (hasDerivAt_section hS h5 fun j K => by
    obtain ⟨D, hD⟩ := h4 0 j K
    exact ⟨D, fun t ht x _ => enorm_le_coe.1 (hD t ht x)⟩) h4
  have h7 (j : ℕ) : F.cylinder.deriv 0 (fun p => q j p.1 p.2) = fun p => q (j + 1) p.1 p.2 := by
    refine funext fun p => sub_eq_zero.1 (norm_le_zero_iff.1 (hS.norm_le (F := F) (f := fun x =>
      F.cylinder.deriv 0 (fun p => q j p.1 p.2) (p.1, x) - q (j + 1) p.1 x)
      (((h6 j).cylinder_deriv_zero.slice p.1).sub (q (j + 1) p.1).isSmooth) (fun x hx => ?_) p.2))
    rw [norm_le_zero_iff, sub_eq_zero]
    exact (MetricBundle.hasDerivAt_cylinder ((h6 j).isDiffAt (p.1, x))).unique (h5 j p.1 x hx)
  have h8 (j : ℕ) : (F.cylinder.deriv 0)^[j] (fun p => q 0 p.1 p.2) = fun p => q j p.1 p.2 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, h7]
  refine ⟨fun p => q 0 p.1 p.2, h6 0, fun t x hx => by simpa using hq 0 t x hx, fun m => ?_⟩
  choose D hD using h3 m
  refine ⟨2 ^ m * ∑ j ∈ Finset.range (m + 1), D j, fun p => ?_⟩
  refine (MetricBundle.orderSize_le_sum_slices m (h6 0) p).trans ?_
  simp only [h8]
  rw [ENNReal.coe_mul, mul_assoc, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  exact mul_le_mul' (by simp) (Finset.sum_le_sum fun j _ => hD j p.1 p.2)

end FurtherProofs.InstantonKnot
