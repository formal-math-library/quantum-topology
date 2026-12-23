/-
Points of an orbifold about which the parallel frames of a bundle turn.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint

/-!
# Parallel frames near singular points

Near a point of an orbifold a bundle has parallel frames off a thin set.  If a symmetry of the
manifold over the orbifold changes them by a constant, then the isotropy acts on the fibre.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isTwistedAt_of_isParallelAt`: twisted fibres.
-/

open scoped Topology
open Filter
open FurtherProofs.InstantonKnot (IsThin)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
  {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {x : X} {S : Set (Cover I X)}

/-- Near the point `x` smooth sections are nearly constant in a parallel frame. -/
private theorem exists_norm_sub_lt {F : MetricBundle T V} (hS : IsThin T.cover S)
    {P : Cover I X → V ≃ₗᵢ[ℝ] V} (hP : ∀ᶠ z in 𝓝 (lift x), z ∉ S →
      ∀ q, F.cover.IsParallelAt (fun z => P z q) z) : ∃ R : V ≃ₗᵢ[ℝ] V, ∀ f, F.IsSmoothAt f x →
        ∀ ε > 0, ∀ᶠ z in 𝓝 (lift x), z ∉ S → ‖f (proj z) - P z (R (f x))‖ < ε := by
  obtain ⟨Q, hQ⟩ := hS.exists_parallelFrame hP
  refine ⟨(Q (lift x)).symm, fun f hf ε hε => ?_⟩
  set c := (Q (lift x)).symm (f x)
  have h1 : F.cover.IsSmoothAt (fun z => f (proj z) + Q z (-c)) (lift x) :=
    ((MetricBundle.isSmoothAt_proj (y := lift x)).1 (by rwa [proj_lift])).add
      (hQ.self_of_nhds.1 (-c)).1
  have h2 : ‖f (proj (lift x : Cover I X)) + Q (lift x) (-c)‖ < ε := by
    rwa [proj_lift, map_neg, LinearIsometryEquiv.apply_symm_apply, add_neg_cancel, norm_zero]
  filter_upwards [hQ, h1.continuousAt_norm.eventually (gt_mem_nhds h2)] with z h3 h4 hz
  rwa [h3.2 hz, sub_eq_add_neg, ← map_neg]

/-- **Twisted fibres.**  The map `σ` of the manifold over the orbifold keeps the point over `x`, and
it changes a parallel frame by the constant `C`. -/
theorem MetricBundle.isTwistedAt_of_isParallelAt {F : MetricBundle T V} (hS : IsThin T.cover S)
    {P : Cover I X → V ≃ₗᵢ[ℝ] V} (hP : ∀ᶠ z in 𝓝 (lift x), z ∉ S →
      ∀ q, F.cover.IsParallelAt (fun z => P z q) z) {σ : Cover I X → Cover I X}
    (hσ : Tendsto σ (𝓝 (lift x)) (𝓝 (lift x))) {C : V ≃ₗᵢ[ℝ] V} (hC : C ≠ 1)
    (h : ∀ᶠ z in 𝓝 (lift x), z ∉ S → σ z ∉ S ∧ proj (σ z) = proj z ∧ P (σ z) = P z * C) :
    F.IsTwistedAt x := by
  obtain ⟨R, hR⟩ := exists_norm_sub_lt hS hP
  obtain ⟨q, hq⟩ : ∃ q, C q ≠ q := by
    by_contra! h1
    exact hC (LinearIsometryEquiv.ext h1)
  refine ⟨R.symm q, fun f hf hfq => hq ?_⟩
  by_contra hne
  have h1 := hR f hf (‖C q - q‖ / 2) (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
  rw [hfq, R.apply_symm_apply] at h1
  obtain ⟨z, hz, h2, h3, h4⟩ := hS.dense_compl.inter_nhds_nonempty
    (h1.and ((hσ.eventually h1).and h))
  obtain ⟨h5, h6, h7⟩ := h4 hz
  have h8 := h3 h5
  rw [h6, h7] at h8
  change ‖f (proj z) - P z (C q)‖ < _ at h8
  have h9 := norm_sub_le (f (proj z) - P z q) (f (proj z) - P z (C q))
  rw [sub_sub_sub_cancel_left, ← map_sub, LinearIsometryEquiv.norm_map] at h9
  linarith [h2 hz]

end FurtherProofs.Orbifold
