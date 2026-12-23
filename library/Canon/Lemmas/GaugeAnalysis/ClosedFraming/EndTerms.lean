/-
The terms of order zero along a trajectory tend to those of its ends.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms

/-!
# The ends of the terms along a trajectory

Along a path of connections that approaches `c` exponentially the Hessians, less that of a base
connection, tend in the operator norm of the completion to the Hessian at `c` less the same.  At
an end that a shift sees the Hessians less the shift, or less a smaller number, are injective.

## Main results

* `FarTopology.InstantonClosed.exists_norm_terms_sub_le`: the exponential bound.
* `FarTopology.InstantonClosed.tendsto_terms_of_isExpSmall`: the limit.
* `FarTopology.InstantonClosed.injective_hessianEnd_sub`: the injectivity.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- A shift keeps the Hessians at the ends injective, less anything up to the shift. -/
theorem injective_hessianEnd_sub {A : Form M} (hA : IsConnection A) {δ : ℝ} (hδ : IsShift P π δ)
    (hend : A ∈ criticalSet P π ∧ IsIrreducible e A) {c : ℝ} (hc : c ∈ Icc 0 δ) :
    Function.Injective (hessianEnd P π hA - c • LinearMap.id : End ℝ (PairFields e)) :=
  (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra hne
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv
    have h := hδ.2 A c (.inr hend) ⟨toPair v, isSmoothPair_toPair v,
      fun h0 => hne (toPair_injective (h0.trans (map_zero _).symm)),
      by rw [← toPair_hessianEnd P π hA v, hv, map_smul]⟩
    rw [abs_of_nonneg hc.1] at h
    linarith [hc.2]

variable [T2Space M] {A₀ c : Form M} (hA₀ : IsConnection A₀) (hc : IsConnection c)
  {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))

include hA

/-- **The terms approach that of the end exponentially.** -/
theorem exists_norm_terms_sub_le {S : Set ℝ} (h : IsExpSmall e S fun t => (0, A t - c))
    {B : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (u : PairFields e), B t (u : Completion (PairFields e)) =
      ((extendedHessianEnd hA₀ u - hessianEnd P π (hA t) u : PairFields e) :
        Completion (PairFields e)))
    {L : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hL : ∀ u : PairFields e, L (u : Completion (PairFields e)) =
      ((extendedHessianEnd hA₀ u - hessianEnd P π hc u : PairFields e) :
        Completion (PairFields e))) :
    ∃ C κ : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ t ∈ S, ‖B t - L‖ ≤ C * Real.exp (-κ * |t|) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π
  obtain ⟨κ, hκ, hbound⟩ := h
  obtain ⟨R, hR⟩ := hbound 0 []
  refine ⟨C * (|R| + 1), κ, hκ, by positivity, fun t ht => ?_⟩
  rw [mul_assoc]
  refine Cylinder.norm_le_of_forall_coe (by positivity) fun u => ?_
  rw [sub_apply, hB, hL, ← Completion.coe_sub, Completion.norm_coe, sub_sub_sub_cancel_left,
    norm_sub_rev]
  exact hC hc (hA t) _ (by positivity) (fun a x => ((hR t ht x).2 a).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
      (Real.exp_pos _).le)) u

/-- **The terms tend to that of the end.** -/
theorem tendsto_terms_of_isExpSmall {S : Set ℝ} {l : Filter ℝ} (hS : S ∈ l)
    (hl : Tendsto (fun t => |t|) l atTop) (h : IsExpSmall e S fun t => (0, A t - c))
    {B : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (u : PairFields e), B t (u : Completion (PairFields e)) =
      ((extendedHessianEnd hA₀ u - hessianEnd P π (hA t) u : PairFields e) :
        Completion (PairFields e)))
    {L : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hL : ∀ u : PairFields e, L (u : Completion (PairFields e)) =
      ((extendedHessianEnd hA₀ u - hessianEnd P π hc u : PairFields e) :
        Completion (PairFields e))) :
    Tendsto B l (𝓝 L) := by
  obtain ⟨C, κ, hκ, -, hle⟩ := exists_norm_terms_sub_le P π hA₀ hc hA h hB hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (Filter.mem_of_superset hS hle) ?_
  simpa using (Real.tendsto_exp_atBot.comp
    (hl.const_mul_atTop_of_neg (neg_neg_of_pos hκ))).const_mul C

end FarTopology.InstantonClosed
