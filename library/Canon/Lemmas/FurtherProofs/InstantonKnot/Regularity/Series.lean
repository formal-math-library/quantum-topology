/-
Limits and series of smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Limit

/-!
# Limits and series of smooth sections

Smooth sections of a metric bundle which are a Cauchy sequence with all derivatives, uniformly on
compact sets, have a smooth limit.  So a series of smooth sections is smooth if the derivatives of
each order have summable bounds on compact sets, and it is differentiated term by term.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_tendsto_orderSize`: completeness.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_tsum`: series.
* `FurtherProofs.InstantonKnot.MetricBundle.gradient_tsum`,
  `FurtherProofs.InstantonKnot.MetricBundle.orderSize_tsum_le`: their derivatives.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter
open FurtherProofs.MonopoleKnot (exists_limit_of_uniformCauchySeqOn foldr_frameDeriv_sub)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V}

private theorem contMDiff_read {f : M → V} (hf : F.IsSmooth f) (k : T.Index) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x : T.piece k => F.read k f x := fun x =>
  contMDiffAt_subtype_iff.2 (hf.contMDiffAt x.2)

private theorem read_sub (k : T.Index) (f g : M → V) :
    (fun x : T.piece k => F.read k (fun y => f y - g y) x) =
      (fun x : T.piece k => F.read k f x) - fun x : T.piece k => F.read k g x :=
  funext fun _ => map_sub _ _ _

/-- **Finite sums.** -/
theorem isSmooth_sum {ι : Type*} (s : Finset ι) {u : ι → M → V} (hu : ∀ i, F.IsSmooth (u i)) :
    F.IsSmooth fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isSmooth_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a).add ih

theorem gradient_sum {ι : Type*} (s : Finset ι) {u : ι → M → V} (hu : ∀ i, F.IsSmooth (u i))
    (x : M) : F.gradient (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, F.gradient (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact gradient_eq_zero_of_notMem_tsupport (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [gradient_add ((hu a).isDiffAt x) ((isSmooth_sum s hu).isDiffAt x), ih]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The sizes of the derivatives of a smooth section are continuous. -/
theorem IsSmooth.continuous_orderSize {f : M → V} (hf : F.IsSmooth f) (m : ℕ) :
    Continuous (F.orderSize m f) := by
  have h1 {W : Type _} [NormedAddCommGroup W] {g : M → W} (hg : Continuous fun x => ‖g x‖) :
      Continuous fun x => ‖g x‖ₑ := by
    simpa only [Function.comp_def, ofReal_norm] using ENNReal.continuous_ofReal.comp hg
  induction m generalizing V with
  | zero => exact h1 hf.continuous_norm
  | succ m ih => exact (h1 hf.continuous_norm).add (ih (isSmooth_gradient hf))

theorem orderSize_ne_top (F : MetricBundle T V) (f : M → V) (m : ℕ) (x : M) :
    F.orderSize m f x ≠ ⊤ := by
  induction m generalizing V with
  | zero => exact enorm_ne_top
  | succ m ih => exact ENNReal.add_ne_top.2 ⟨enorm_ne_top, ih F.forms (F.gradient f)⟩

theorem orderSize_sum_le {ι : Type*} (m : ℕ) (s : Finset ι) {u : ι → M → V}
    (hu : ∀ i, F.IsSmooth (u i)) (x : M) :
    F.orderSize m (fun y => ∑ i ∈ s, u i y) x ≤ ∑ i ∈ s, F.orderSize m (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (orderSize_eq_zero_of_notMem_tsupport m (by simp)).trans_le zero_le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (orderSize_add_le m (hu a) (isSmooth_sum s hu) x).trans (add_le_add le_rfl ih)

variable [BoundarylessManifold I M] {u : ℕ → M → V} (hu : ∀ i, F.IsSmooth (u i))
include hu

/-- **Completeness.**  Smooth sections which are a Cauchy sequence with all derivatives, uniformly
on compact sets, have a smooth limit. -/
theorem exists_tendsto_orderSize
    (h : ∀ m, ∀ K : Set M, IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ i, ∀ x ∈ K,
      F.orderSize m (fun y => u j y - u i y) x ≤ ε) :
    ∃ v, F.IsSmooth v ∧
      ∀ m x, Tendsto (fun i => F.orderSize m (fun y => v y - u i y) x) atTop (𝓝 0) := by
  have h1 (k : T.Index) : ∃ g : T.piece k → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧
      ∀ K : Set (T.piece k), IsCompact K → ∀ l : List (Fin n), TendstoUniformlyOn
        (fun i => l.foldr (frameDeriv (T.gaugeFrame k)) fun x : T.piece k => F.read k (u i) x)
        (l.foldr (frameDeriv (T.gaugeFrame k)) g) atTop K := by
    refine exists_limit_of_uniformCauchySeqOn (T.isLocalFrameOn_gaugeFrame k) (fun i =>
      contMDiff_read (hu i) k) fun K hK l => Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨C, hC⟩ := exists_enorm_foldr_read_le F hK l.length
    obtain ⟨δ, hδ, hδε⟩ :=
      ENNReal.exists_pos_mul_lt (ENNReal.coe_ne_top (r := C)) (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨N, hN⟩ := h l.length _ (hK.image continuous_subtype_val) δ hδ
    refine ⟨N, fun i hi j hj x hx => ?_⟩
    wlog hij : j ≤ i generalizing i j
    · exact dist_comm (α := V) _ _ ▸ this j hj i hi (le_of_not_ge hij)
    have h2 := hC _ ((hu i).sub (hu j)) x hx l le_rfl
    rw [read_sub, foldr_frameDeriv_sub (T.isLocalFrameOn_gaugeFrame k) (contMDiff_read (hu i) k)
      (contMDiff_read (hu j) k), Pi.sub_apply, ← edist_eq_enorm_sub] at h2
    rw [← edist_lt_ofReal]
    exact (h2.trans (mul_le_mul' le_rfl (hN j hj i hij x (mem_image_of_mem _ hx)))).trans_lt
      (mul_comm δ _ ▸ hδε)
  choose g hg hgK using h1
  have hlim (k : T.Index) (x : T.piece k) :
      Tendsto (fun i => F.read k (u i) x) atTop (𝓝 (g k x)) :=
    (hgK k {x} isCompact_singleton []).tendsto_at rfl
  set v : M → V := fun x => (F.turn (T.index x) x).symm (g (T.index x) ⟨x, T.mem_source_index x⟩)
  have hv (x : M) : Tendsto (fun i => u i x) atTop (𝓝 (v x)) :=
    (((F.turn (T.index x) x).symm.continuous.tendsto _).comp
      (hlim (T.index x) ⟨x, T.mem_source_index x⟩)).congr fun i =>
        (F.turn (T.index x) x).symm_apply_apply _
  have hvg (k : T.Index) : (fun x : T.piece k => F.read k v x) = g k := funext fun x =>
    tendsto_nhds_unique (((F.turn k x).continuous.tendsto _).comp (hv x)) (hlim k x)
  have hvs : F.IsSmooth v := isSmooth_of_forall fun x => ⟨_, T.mem_source_index x,
    (contMDiffAt_subtype_iff (U := T.piece (T.index x)) (x := ⟨x, T.mem_source_index x⟩)).1
      (hvg (T.index x) ▸ hg (T.index x) _)⟩
  refine ⟨v, hvs, fun m x => ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  set k := T.index x
  set x' : T.piece k := ⟨x, T.mem_source_index x⟩
  obtain ⟨C, hC⟩ := exists_orderSize_le_of_read F (isCompact_singleton (x := x')) m
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt (ENNReal.coe_ne_top (r := C)) hε.ne'
  have h2 : ∀ᶠ i in atTop, ∀ l ∈ {l : List (Fin n) | l.length ≤ m},
      ‖l.foldr (frameDeriv (T.gaugeFrame k))
        (fun y : T.piece k => F.read k (fun z => v z - u i z) y) x'‖ₑ ≤ δ := by
    refine (List.finite_length_le (Fin n) m).eventually_all.2 fun l _ => ?_
    filter_upwards [EMetric.tendsto_nhds.1
      ((hgK k {x'} isCompact_singleton l).tendsto_at rfl) δ hδ] with i hi
    rw [read_sub, foldr_frameDeriv_sub (T.isLocalFrameOn_gaugeFrame k) (contMDiff_read hvs k)
      (contMDiff_read (hu i) k), Pi.sub_apply, ← edist_eq_enorm_sub, hvg, edist_comm]
    exact hi.le
  filter_upwards [h2] with i hi
  exact (hC _ (hvs.sub (hu i)) x' rfl δ hi).trans (mul_comm δ _ ▸ hδε).le

variable (h : ∀ m, ∀ K : Set M, IsCompact K →
  ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧ ∀ i, ∀ x ∈ K, F.orderSize m (u i) x ≤ c i)
include h

private theorem isSmooth_tsum_and_tendsto : (F.IsSmooth fun x => ∑' i, u i x) ∧
    ∀ m x, Tendsto (fun N => F.orderSize m
      (fun y => ∑' i, u i y - ∑ i ∈ Finset.range N, u i y) x) atTop (𝓝 0) := by
  obtain ⟨v, hv, hlim⟩ := exists_tendsto_orderSize (u := fun N y => ∑ i ∈ Finset.range N, u i y)
    (fun N => isSmooth_sum _ hu) fun m K hK ε hε => by
      obtain ⟨c, hc, hle⟩ := h m K hK
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 (ENNReal.tendsto_sum_nat_add c hc) ε
        hε).exists_forall_of_atTop
      refine ⟨N, fun i hi j hj x hx => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
      simp only [Finset.sum_range_add_sub_sum_range]
      simp only [Nat.add_comm i]
      refine (orderSize_sum_le m _ (fun l => hu (l + i)) x).trans (le_trans ?_ (hN i hi))
      exact (Finset.sum_le_sum fun l _ => hle _ x hx).trans (ENNReal.sum_le_tsum _)
  have h2 : (fun x => ∑' i, u i x) = v := funext fun x => by
    obtain ⟨c, hc, hle⟩ := h 0 {x} isCompact_singleton
    have h3 : ∑' i, ‖u i x‖ₑ ≠ ⊤ :=
      ne_top_of_le_ne_top hc (ENNReal.tsum_le_tsum fun i => hle i x rfl)
    have h4 : Summable fun i => u i x := .of_norm (by simpa using ENNReal.summable_toReal h3)
    refine tendsto_nhds_unique h4.hasSum.tendsto_sum_nat (tendsto_iff_edist_tendsto_0.2 ?_)
    simpa only [edist_comm _ (v x), edist_eq_enorm_sub, orderSize_zero] using hlim 0 x
  exact ⟨h2 ▸ hv, fun m x => by simpa only [congrFun h2] using hlim m x⟩

/-- **Series of smooth sections**, whose derivatives have summable bounds on compact sets. -/
theorem isSmooth_tsum : F.IsSmooth fun x => ∑' i, u i x :=
  (isSmooth_tsum_and_tendsto hu h).1

/-- The derivatives of a series are bounded by those of its terms. -/
theorem orderSize_tsum_le (m : ℕ) (x : M) :
    F.orderSize m (fun y => ∑' i, u i y) x ≤ ∑' i, F.orderSize m (u i) x := by
  obtain ⟨h1, h2⟩ := isSmooth_tsum_and_tendsto hu h
  have h4 := (h2 m x).const_add (∑' i, F.orderSize m (u i) x)
  rw [add_zero] at h4
  refine ge_of_tendsto' h4 fun N => ?_
  have h3 := orderSize_add_le m (isSmooth_sum (Finset.range N) hu)
    (h1.sub (isSmooth_sum (Finset.range N) hu)) x
  simp only [add_sub_cancel] at h3
  exact h3.trans (add_le_add ((orderSize_sum_le m _ hu x).trans (ENNReal.sum_le_tsum _)) le_rfl)

/-- **Derivatives term by term.** -/
theorem gradient_tsum (x : M) : F.gradient (fun y => ∑' i, u i y) x = ∑' i, F.gradient (u i) x := by
  obtain ⟨h1, h2⟩ := isSmooth_tsum_and_tendsto hu h
  obtain ⟨c, hc, hle⟩ := h 1 {x} isCompact_singleton
  have hg (f : M → V) : ‖F.gradient f x‖ₑ ≤ F.orderSize 1 f x := le_add_self
  have h3 : ∑' i, ‖F.gradient (u i) x‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top hc (ENNReal.tsum_le_tsum fun i => (hg _).trans (hle i x rfl))
  have h4 : Summable fun i => F.gradient (u i) x :=
    .of_norm (by simpa using ENNReal.summable_toReal h3)
  refine tendsto_nhds_unique (tendsto_iff_edist_tendsto_0.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 1 x) (fun _ => zero_le)
      fun N => ?_)) h4.hasSum.tendsto_sum_nat
  have h5 := isSmooth_sum (Finset.range N) hu
  have h6 := gradient_add (h5.isDiffAt x) ((h1.sub h5).isDiffAt x)
  simp only [add_sub_cancel, gradient_sum _ hu] at h6
  rw [h6, edist_comm, edist_eq_enorm_sub, add_sub_cancel_left]
  exact hg _

end FurtherProofs.InstantonKnot.MetricBundle
