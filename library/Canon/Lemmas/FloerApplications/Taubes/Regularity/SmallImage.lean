/-
Sets of parameters whose closure has no interior points, because they have few coordinates.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Images of small dimension have no interior

Let `N` be a set of solutions with coordinates in `ℝ^d`, and let `f` assign to a solution its
parameter. Suppose that the parameters can be changed in `m > d` directions, and that the change is
bounded by that of the coordinates, up to a linear map. Then the closure of the set of parameters of
the solutions in `N` has no interior there.

## Main results

* `FarFloer.Taubes.disjoint_interior_closure_image`
-/

open Bornology Filter Metric Set
open scoped Topology

namespace FarFloer.Taubes

variable {S P : Type*} [TopologicalSpace P] {f : S → P} {N : Set S}

/-- A point in the closure of an image is the limit along an ultrafilter on the source. -/
theorem exists_ultrafilter_of_mem_closure_image {p : P} (hp : p ∈ closure (f '' N)) :
    ∃ F : Ultrafilter S, N ∈ F ∧ Tendsto f F (𝓝 p) := by
  obtain ⟨G, hG, hp⟩ := mem_closure_iff_ultrafilter.1 hp
  refine ⟨Ultrafilter.ofComapInfPrincipal hG, Ultrafilter.ofComapInfPrincipal_mem hG, ?_⟩
  rw [Tendsto, ← Ultrafilter.coe_map, Ultrafilter.ofComapInfPrincipal_eq_of_map hG]
  exact hp

/-- A bounded function has limits along ultrafilters. -/
theorem exists_tendsto_of_isBounded {E : Type*} [PseudoMetricSpace E] [ProperSpace E] {κ : S → E}
    (hκ : IsBounded (κ '' N)) {F : Ultrafilter S} (hF : N ∈ F) : ∃ k, Tendsto κ F (𝓝 k) := by
  obtain ⟨k, -, hk⟩ := hκ.isCompact_closure.ultrafilter_le_nhds (F.map κ) (le_principal_iff.2
    (Filter.mem_of_superset (Filter.image_mem_map hF) subset_closure))
  exact ⟨k, hk⟩

/-- Near a point in the interior of the closure of an image there are limits of points of the image
along ultrafilters on the source. -/
theorem exists_ultrafilters {E : Type*} [NormedAddCommGroup E] {γ : E → P} {δ : ℝ} (hδ : 0 < δ)
    (hγ : ContinuousOn γ (ball 0 δ)) (h : γ 0 ∈ interior (closure (f '' N))) :
    ∃ r > 0, ball (0 : E) r ⊆ ball 0 δ ∧
      ∃ F : E → Ultrafilter S, ∀ x ∈ ball 0 r, N ∈ F x ∧ Tendsto f (F x) (𝓝 (γ x)) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds 0 hδ)
    ((hγ.continuousAt (ball_mem_nhds 0 hδ)).preimage_mem_nhds (isOpen_interior.mem_nhds h)))
  obtain ⟨F, hF⟩ := exists_ultrafilter_of_mem_closure_image
    (interior_subset (h (mem_ball_self hr)).2)
  have : Nonempty (Ultrafilter S) := ⟨F⟩
  choose! F hF using fun x (hx : x ∈ ball (0 : E) r) =>
    exists_ultrafilter_of_mem_closure_image (interior_subset (h hx).2)
  exact ⟨r, hr, fun x hx => (h hx).1, F, hF⟩

/-- An estimate that holds along two filters, up to a small part, gives one for the limits. -/
theorem norm_sub_le_of_tendsto {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F G : Filter S} [F.NeBot] [G.NeBot] {κ κ' : S → E'}
    {k k' : E'} (hκ : Tendsto κ F (𝓝 k)) (hκ' : Tendsto κ' G (𝓝 k')) {A : E →L[ℝ] E'} {x y : E}
    {C D ε : ℝ} (hC : C * ε < 1) (h : ∀ η > 0, ∀ᶠ s in F, ∀ᶠ s' in G,
      ‖y - x‖ ≤ C * (ε * ‖y - x‖ + η + D + ‖κ' s' - κ s + A (y - x)‖)) :
    ‖y - x‖ ≤ C / (1 - C * ε) * (D + ‖(k' + A y) - (k + A x)‖) := by
  have h (η : ℝ) (hη : 0 < η) :
      ‖y - x‖ ≤ C * (ε * ‖y - x‖ + η + D + ‖k' - k + A (y - x)‖) := by
    refine ge_of_tendsto ((((hκ.const_sub _).add_const _).norm.const_add _).const_mul C) ?_
    filter_upwards [h η hη] with s h
    exact ge_of_tendsto ((((hκ'.sub_const _).add_const _).norm.const_add _).const_mul C) h
  have h0 : ‖y - x‖ ≤ C * (ε * ‖y - x‖ + 0 + D + ‖k' - k + A (y - x)‖) :=
    ge_of_tendsto (((((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_add
      _).add_const _).add_const _).const_mul C) (eventually_mem_nhdsWithin.mono h)
  rw [map_sub, add_zero, sub_add_sub_comm] at h0
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hC)]
  linarith

/-- Over a set of parameters with `m` directions, a set of solutions with fewer than `m` coordinates
lies over parameters whose closure has no interior. The relation `R p q x a` says that `q` is `p`
changed by `x`, up to an error `a`; the map `A` is the change of the coordinates. -/
theorem disjoint_interior_closure_image {m d : ℕ} (hd : d < m) {κ : S → EuclideanSpace ℝ (Fin d)}
    (hκ : IsBounded (κ '' N)) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {R : P → P → EuclideanSpace ℝ (Fin m) → ℝ → Prop} {C ε : ℝ} (hC : C * ε < 1)
    (h1 : ∀ s ∈ N, ∀ s' ∈ N, ∀ x a, R (f s) (f s') x a → ‖x‖ ≤ C * (a + ‖κ s' - κ s + A x‖))
    {U : Set P} (h2 : ∀ p ∈ U, ∃ (δ : ℝ) (γ : EuclideanSpace ℝ (Fin m) → P), 0 < δ ∧ γ 0 = p ∧
      ContinuousOn γ (ball 0 δ) ∧ ∀ x ∈ ball 0 δ, ∀ y ∈ ball 0 δ, ∀ η > 0,
        ∀ᶠ q in 𝓝 (γ x), ∀ᶠ q' in 𝓝 (γ y), R q q' (y - x) (ε * ‖y - x‖ + η)) :
    Disjoint U (interior (closure (f '' N))) := by
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨δ, γ, hδ, rfl, hγ, h2⟩ := h2 p hp
  obtain ⟨r, hr, hrδ, F, hF⟩ := exists_ultrafilters hδ hγ hp'
  choose! k hk using fun x (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r) =>
    exists_tendsto_of_isBounded hκ (hF x hx).1
  let g (x : ball (0 : EuclideanSpace ℝ (Fin m)) r) := k x + A x
  have hg : AntilipschitzWith (C / (1 - C * ε)).toNNReal g :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      rw [dist_comm, Subtype.dist_eq, dist_comm (g x), dist_eq_norm, dist_eq_norm]
      refine (norm_sub_le_of_tendsto (A := A) (D := 0) (hk x x.2) (hk y y.2) hC
        fun η hη => ?_).trans ((congrArg _ (zero_add _)).trans_le
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)))
      filter_upwards [(hF x x.2).1,
        (hF x x.2).2.eventually (h2 x (hrδ x.2) y (hrδ y.2) η hη)] with s hs h
      filter_upwards [(hF y y.2).1, (hF y y.2).2.eventually h] with s' hs' h
      simpa using h1 s hs s' hs' _ _ h
  have h := (hg.le_dimH_image univ).trans (dimH_mono (subset_univ _))
  rw [← isometry_subtype_coe.dimH_image, image_univ, Subtype.range_coe, Real.dimH_univ_eq_finrank,
    Real.dimH_of_nonempty_interior (by rw [isOpen_ball.interior_eq]; exact nonempty_ball.2 hr),
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Nat.cast_le] at h
  exact hd.not_ge h

end FarFloer.Taubes
