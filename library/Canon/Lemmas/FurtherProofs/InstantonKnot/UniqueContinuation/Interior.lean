/-
Unique continuation for equations of Dirac type between bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reading
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Global

/-!
# Unique continuation between bundles

A section which solves an equation of Dirac type on a connected open set and vanishes near one of
its points vanishes on the set.  In one gauge this is the theorem for framed manifolds.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.eqOn_zero_of_norm_sum_le`: unique continuation.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {u : M → V}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [BoundarylessManifold I M] [NeZero n]

/-- Unique continuation inside a gauge. -/
private theorem eqOn_zero_of_subset (hγ : PropertyP.IsDiracSymbol γ) {k : T.Index}
    (hk : ∀ x ∈ T.source k, ∀ j p,
      F'.turn k x (γ j p) = ∑ i, T.turn k x i j • γ i (F.turn k x p))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) (hUk : U ⊆ T.source k)
    (hu : ∀ x ∈ U, F.IsSmoothAt u x) {f : M → ℝ} (hf : ContinuousOn f U)
    (hle : ∀ x ∈ U, ‖∑ i, γ i (F.deriv i u x)‖ ≤ f x * ‖u x‖) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h0 : ∀ᶠ x in 𝓝 x₀, u x = 0) : EqOn u 0 U := by
  have hcont : Continuous (Subtype.val : T.piece k → M) := continuous_subtype_val
  have hc : IsPreconnected (Subtype.val ⁻¹' U : Set (T.piece k)) :=
    hUc.preimage_of_isOpenMap Subtype.val_injective (T.piece k).isOpen.isOpenMap_subtype_val
      (by rwa [Subtype.range_coe])
  have h := hγ.eqOn_zero_of_norm_sum_le (T.isLocalFrameOn_gaugeFrame k) (hU.preimage hcont) hc
    (u := fun y => F.read k u y) (f := fun y => f y + ‖∑ i, γ i ∘L F.gaugeForm k i y‖)
    (fun y hy => ?_) ?_ (fun y hy => ?_) (x₀ := ⟨x₀, hUk hx₀⟩) hx₀ ?_
  · intro x hx
    have h1 : F.turn k x (u x) = 0 := h (x := ⟨x, hUk hx⟩) hx
    exact (F.turn k x).map_eq_zero_iff.1 h1
  · exact ((((isSmoothAt_iff y.2).1 (hu y hy)).comp y (contMDiff_subtype_val y)).of_le
      (WithTop.coe_le_coe.2 le_top)).contMDiffWithinAt
  · have h1 : ContinuousOn (fun x => ∑ i, γ i ∘L F.gaugeForm k i x) (T.source k) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_const.clm_comp (F.continuousOn_gaugeForm k i)
    exact (hf.comp hcont.continuousOn fun y hy => hy).add
      (h1.norm.comp hcont.continuousOn fun y _ => y.2)
  · have h1 := turn_sum_deriv (hk y y.2) (hu y hy).isDiffAt
    rw [← sub_eq_iff_eq_add] at h1
    rw [← h1, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [LinearIsometryEquiv.norm_map, read, LinearIsometryEquiv.norm_map]
      exact hle y hy
    · simpa using (∑ i, γ i ∘L F.gaugeForm k i y).le_opNorm (F.read k u y)
  · have h1 : ContinuousAt (Subtype.val : T.piece k → M) ⟨x₀, hUk hx₀⟩ := hcont.continuousAt
    filter_upwards [h1.eventually h0] with y hy
    rw [read, hy, map_zero]

/-- **Unique continuation.**  On a connected open set a section `u` with
`‖∑ i, γ i (∇ i u)‖ ≤ f ‖u‖` which vanishes near one point vanishes. -/
theorem eqOn_zero_of_norm_sum_le (hγ : PropertyP.IsDiracSymbol γ)
    (hturn : ∀ k, ∀ x ∈ T.source k, ∀ j p,
      F'.turn k x (γ j p) = ∑ i, T.turn k x i j • γ i (F.turn k x p))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) (hu : ∀ x ∈ U, F.IsSmoothAt u x)
    {f : M → ℝ} (hf : ContinuousOn f U)
    (hle : ∀ x ∈ U, ‖∑ i, γ i (F.deriv i u x)‖ ≤ f x * ‖u x‖) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h0 : ∀ᶠ x in 𝓝 x₀, u x = 0) : EqOn u 0 U := by
  have h1 : U ⊆ {x | ∀ᶠ y in 𝓝 x, u y = 0} := by
    refine hUc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨x₀, hx₀, h0⟩ ?_
    rintro x ⟨hx, hxU⟩
    obtain ⟨C, hCU, hC, hxC, hCc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I)
      (inter_mem (hU.mem_nhds hxU) ((T.isOpen_source _).mem_nhds (T.mem_source_index x)))
    obtain ⟨y, hyC, hy⟩ := mem_closure_iff.1 hx C hC hxC
    have h2 := eqOn_zero_of_subset hγ (hturn (T.index x)) hC hCc (hCU.trans inter_subset_right)
      (fun z hz => hu z (hCU hz).1) (hf.mono fun z hz => (hCU hz).1)
      (fun z hz => hle z (hCU hz).1) hyC hy
    filter_upwards [hC.mem_nhds hxC] with z hz using h2 hz
  exact fun x hx => (h1 hx).self_of_nhds

end FurtherProofs.InstantonKnot.MetricBundle
