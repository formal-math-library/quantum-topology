/-
Series of sections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Series of sections over an orbifold

Smooth sections whose derivatives have summable bounds on compact sets can be added up term by term,
as on manifolds.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_tendsto_orderSize`: completeness.
* `FurtherProofs.Orbifold.MetricBundle.isSmooth_tsum`,
  `FurtherProofs.Orbifold.MetricBundle.orderSize_tsum_le`,
  `FurtherProofs.Orbifold.MetricBundle.gradient_tsum`: series.
-/

open scoped ENNReal NNReal Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}

/-- **Finite sums.** -/
theorem isSmooth_sum {ι : Type*} (s : Finset ι) {u : ι → X → V} (hu : ∀ i, F.IsSmooth (u i)) :
    F.IsSmooth fun x => ∑ i ∈ s, u i x :=
  InstantonKnot.MetricBundle.isSmooth_sum s hu

theorem gradient_sum {ι : Type*} (s : Finset ι) {u : ι → X → V} (hu : ∀ i, F.IsSmooth (u i))
    (x : X) : F.gradient (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, F.gradient (u i) x :=
  InstantonKnot.MetricBundle.gradient_sum s hu (lift x)

variable [FiniteDimensional ℝ V]

theorem orderSize_ne_top (F : MetricBundle T V) (f : X → V) (m : ℕ) (x : X) :
    F.orderSize m f x ≠ ⊤ := by
  induction m generalizing V with
  | zero => exact enorm_ne_top
  | succ m ih => exact ENNReal.add_ne_top.2 ⟨enorm_ne_top, ih F.forms (F.gradient f)⟩

variable [I.Boundaryless]

/-- The sizes of the derivatives of a smooth section are continuous. -/
theorem IsSmooth.continuous_orderSize {f : X → V} (hf : F.IsSmooth f) (m : ℕ) :
    Continuous (F.orderSize m f) := by
  have h : IsOpenQuotientMap (proj : Cover I X → X) :=
    ⟨fun x => ⟨lift x, proj_lift x⟩, continuous_proj, isOpenMap_proj⟩
  rw [h.isQuotientMap.continuous_iff,
    show F.orderSize m f ∘ proj = F.cover.orderSize m (f ∘ proj) from funext (hf.orderSize_proj m)]
  exact InstantonKnot.MetricBundle.IsSmooth.continuous_orderSize hf m

/-- Smooth sections have bounded derivatives on compact sets. -/
theorem IsSmooth.exists_orderSize_le_of_isCompact {f : X → V} (hf : F.IsSmooth f) {K : Set X}
    (hK : IsCompact K) (m : ℕ) : ∃ C : ℝ≥0, ∀ x ∈ K, F.orderSize m f x ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | h0
  · exact ⟨0, fun x hx => hx.elim⟩
  · obtain ⟨y, -, hy⟩ := hK.exists_isMaxOn h0 (hf.continuous_orderSize m).continuousOn
    exact ⟨(F.orderSize m f y).toNNReal, fun x hx =>
      (hy hx).trans_eq (ENNReal.coe_toNNReal (F.orderSize_ne_top f m y)).symm⟩

theorem orderSize_sum_le {ι : Type*} (m : ℕ) (s : Finset ι) {u : ι → X → V}
    (hu : ∀ i, F.IsSmooth (u i)) (x : X) :
    F.orderSize m (fun y => ∑ i ∈ s, u i y) x ≤ ∑ i ∈ s, F.orderSize m (u i) x := by
  simp only [(isSmooth_sum s hu).orderSize_eq, (hu _).orderSize_eq]
  exact InstantonKnot.MetricBundle.orderSize_sum_le m s hu _

variable {u : ℕ → X → V} (hu : ∀ i, F.IsSmooth (u i))
include hu

/-- **Completeness.**  Smooth sections which are a Cauchy sequence with all derivatives, uniformly
on compact sets, have a smooth limit. -/
theorem exists_tendsto_orderSize
    (h : ∀ m, ∀ K : Set X, IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ i, ∀ x ∈ K,
      F.orderSize m (fun y => u j y - u i y) x ≤ ε) :
    ∃ v, F.IsSmooth v ∧
      ∀ m x, Tendsto (fun i => F.orderSize m (fun y => v y - u i y) x) atTop (𝓝 0) := by
  obtain ⟨v, hv, hlim⟩ := InstantonKnot.MetricBundle.exists_tendsto_orderSize hu
    fun m K hK ε hε => by
      obtain ⟨N, hN⟩ := h m _ (hK.image continuous_proj) ε hε
      refine ⟨N, fun i hi j hj y hy => ?_⟩
      have h1 := hN i hi j hj _ (mem_image_of_mem _ hy)
      rwa [((hu j).sub (hu i)).orderSize_proj] at h1
  have h1 (y : Cover I X) : Tendsto (fun i => u i (proj y)) atTop (𝓝 (v y)) := by
    refine tendsto_iff_edist_tendsto_0.2 ((hlim 0 y).congr fun i => ?_)
    rw [edist_comm, edist_eq_enorm_sub]
    rfl
  have h2 : (v ∘ lift) ∘ proj = v := funext fun y => by
    have h := h1 (lift (proj y))
    rw [proj_lift] at h
    exact tendsto_nhds_unique h (h1 y)
  have h3 : F.IsSmooth (v ∘ lift) := by rwa [IsSmooth, h2]
  refine ⟨v ∘ lift, h3, fun m x => (hlim m (lift x)).congr fun i => ?_⟩
  rw [(h3.sub (hu i)).orderSize_eq]
  exact congrArg (F.cover.orderSize m · _) (funext fun y => congrArg (· - _) (congrFun h2 y).symm)

variable (h : ∀ m, ∀ K : Set X, IsCompact K → ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
  ∀ i, ∀ x ∈ K, F.orderSize m (u i) x ≤ c i)
include h

private theorem exists_bound_comp_proj (m : ℕ) {K : Set (Cover I X)} (hK : IsCompact K) :
    ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧ ∀ i, ∀ y ∈ K, F.cover.orderSize m (u i ∘ proj) y ≤ c i := by
  obtain ⟨c, hc, hle⟩ := h m _ (hK.image continuous_proj)
  exact ⟨c, hc, fun i y hy => (hu i).orderSize_proj m y ▸ hle i _ (mem_image_of_mem _ hy)⟩

/-- **Series of smooth sections**, whose derivatives have summable bounds on compact sets. -/
theorem isSmooth_tsum : F.IsSmooth fun x => ∑' i, u i x :=
  InstantonKnot.MetricBundle.isSmooth_tsum hu fun m _ => exists_bound_comp_proj hu h m

/-- The derivatives of a series are bounded by those of its terms. -/
theorem orderSize_tsum_le (m : ℕ) (x : X) :
    F.orderSize m (fun y => ∑' i, u i y) x ≤ ∑' i, F.orderSize m (u i) x := by
  simp only [(isSmooth_tsum hu h).orderSize_eq, (hu _).orderSize_eq]
  exact InstantonKnot.MetricBundle.orderSize_tsum_le hu
    (fun m _ => exists_bound_comp_proj hu h m) m _

/-- **Derivatives term by term.** -/
theorem gradient_tsum (x : X) : F.gradient (fun y => ∑' i, u i y) x = ∑' i, F.gradient (u i) x :=
  InstantonKnot.MetricBundle.gradient_tsum hu (fun m _ => exists_bound_comp_proj hu h m) (lift x)

end FurtherProofs.Orbifold.MetricBundle
