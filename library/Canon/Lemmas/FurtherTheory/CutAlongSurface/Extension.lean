/-
Maps over a space extend across a thin set of boundary points.
-/
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation.Regular

/-!
# Extending a map over `M` across boundary points

Let `X` and `Y` be spaces over `M`, with `Y` compact Hausdorff and finite over `M`.  A continuous
map over `M` from a dense part `O` of `X` to `Y` extends to all of `X` when `O` is connected near
every point of `X`: the finitely many candidates for the limit at a point are separated by disjoint
open sets.  In a manifold with boundary this holds for every `O` that contains the interior.

## Main results

* `FurtherTheory.exists_mem_nhds_isPreconnected_inter`: a manifold stays connected near a point
  when boundary points are removed.
* `FurtherTheory.exists_continuous_extension`: the extension.
-/

open Set Filter Topology TopManifold

namespace FurtherTheory

/-- Every neighbourhood of a point of a manifold with boundary contains one which stays connected
when boundary points are removed. -/
theorem exists_mem_nhds_isPreconnected_inter {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {x : X} (hx : x ∈ Φ.source) {O : Set X}
    (hO : (boundary n X)ᶜ ⊆ O) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ W ∧ IsPreconnected (U ∩ O) := by
  obtain ⟨G, hG, hGW⟩ : ∃ G : Set (EuclideanSpace ℝ (Fin n)), IsOpen G ∧
      Subtype.val ⁻¹' G = Φ.target ∩ Φ.symm ⁻¹' interior W :=
    isOpen_induced_iff.1 (Φ.isOpen_inter_preimage_symm isOpen_interior)
  have hxG : (Φ x).1 ∈ G := by
    have : Φ x ∈ Φ.target ∩ Φ.symm ⁻¹' interior W :=
      ⟨Φ.map_source hx, by rw [mem_preimage, Φ.left_inv hx]; exact mem_interior_iff_mem_nhds.2 hW⟩
    rwa [← hGW] at this
  obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.1 hG _ hxG
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (Φ x).1 r
  let N : Set (EuclideanHalfSpace n) := Subtype.val ⁻¹' B
  let P : Set (EuclideanHalfSpace n) := {q | q ∈ N ∧ 0 < q.1 0}
  have hNW : N ⊆ Φ.target ∩ Φ.symm ⁻¹' interior W := hGW ▸ preimage_mono hrG
  have hconv : Convex ℝ (B ∩ {y | 0 < y 0}) := (convex_ball _ _).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).isLinear 0)
  have hval : IsInducing (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) :=
    IsInducing.subtypeVal
  have e : Subtype.val '' P = B ∩ {y | 0 < y 0} := by
    ext y
    exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hy => ⟨⟨y, le_of_lt hy.2⟩, hy, rfl⟩⟩
  have hPc : IsPreconnected P := hval.isPreconnected_image.1 (e ▸ hconv.isPreconnected)
  -- the points of `N` are limits of points of `P`
  obtain ⟨q₀, hq₀B, hq₀⟩ : ∃ q₀ ∈ B, 0 < q₀ 0 := by
    refine ⟨(Φ x).1 + EuclideanSpace.single 0 (r / 2), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · have := (Φ x).2
      simp
      linarith
  have hNP : N ⊆ closure P := by
    intro q hq
    rw [hval.closure_eq_preimage_closure_image, e]
    refine closure_mono (s := openSegment ℝ q.1 q₀) ?_ ?_
    · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨convex_ball _ _ hq hq₀B ha.le hb.le hab, ?_⟩
      have := mul_nonneg ha.le q.2
      have := mul_pos hb hq₀
      simp
      linarith
    · rw [closure_openSegment]
      exact left_mem_segment ℝ _ _
  refine ⟨Φ.source ∩ Φ ⁻¹' N, Φ.isOpen_inter_preimage (Metric.isOpen_ball.preimage
    continuous_subtype_val) |>.mem_nhds ⟨hx, Metric.mem_ball_self hr⟩, fun z hz => ?_, ?_⟩
  · have := (hNW hz.2).2
    rw [mem_preimage, Φ.left_inv hz.1] at this
    exact interior_subset this
  · refine (hPc.image Φ.symm (Φ.continuousOn_symm.mono fun q hq => (hNW hq.1).1)).subset_closure
      ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      have hqt := (hNW hq.1).1
      refine ⟨⟨Φ.map_target hqt, ?_⟩, hO fun hb => ?_⟩
      · rw [mem_preimage, Φ.right_inv hqt]
        exact hq.1
      · have := (mem_boundary_iff_of_mem_source Φ (Φ.map_target hqt)).1 hb
        rw [Φ.right_inv hqt] at this
        exact hq.2.ne' this
    · rintro z ⟨⟨hz, hzN⟩, -⟩
      have hzt := Φ.map_source hz
      have := ((Φ.continuousAt_symm hzt).continuousWithinAt (s := P)).mem_closure_image (hNP hzN)
      rwa [Φ.left_inv hz] at this

/-- **Extension of a map over `M`.**  Let `Y` be a compact Hausdorff space with finite fibres over
the Hausdorff space `M`, and let `O` be a dense subset of a space `X` over `M` which is connected
near every point of `X`.  A continuous map over `M` from `O` to `Y` extends to `X`. -/
theorem exists_continuous_extension {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TopologicalSpace M] [T2Space M] {π : X → M} {ρ : Y → M}
    (hπ : Continuous π) (hρ : Continuous ρ) (hfin : ∀ m, (ρ ⁻¹' {m}).Finite) {O : Set X}
    (hO : Dense O) (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ W ∧ IsPreconnected (U ∩ O))
    {g : O → Y} (hg : Continuous g) (h : ∀ x, ρ (g x) = π x) :
    ∃ f : X → Y, Continuous f ∧ (∀ x : O, f x = g x) ∧ ∀ x, ρ (f x) = π x := by
  have key : ∀ x, ∃ y, Tendsto g (comap ((↑) : O → X) (𝓝 x)) (𝓝 y) := by
    intro x
    have : NeBot (comap ((↑) : O → X) (𝓝 x)) := hO.isDenseInducing_val.comap_nhds_neBot x
    obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map g (comap ((↑) : O → X) (𝓝 x)))
    refine ⟨a, tendsto_nhds_of_unique_mapClusterPt fun b hb => ?_⟩
    -- the possible limits lie over `π x`
    have hlim : Tendsto (ρ ∘ g) (comap ((↑) : O → X) (𝓝 x)) (𝓝 (π x)) := by
      have : ρ ∘ g = π ∘ ((↑) : O → X) := funext h
      rw [this]
      exact (hπ.tendsto x).comp tendsto_comap
    have hfib : ∀ c, MapClusterPt c (comap ((↑) : O → X) (𝓝 x)) g → ρ c = π x := fun c hc =>
      eq_of_nhds_neBot (NeBot.mono (hc.continuousAt_comp hρ.continuousAt)
        (inf_le_inf_left _ hlim))
    by_contra hab
    -- separate `b` from the other points over `π x`
    obtain ⟨A, B, hA, hB, hbA, haB, hAB⟩ : SeparatedNhds {b} (ρ ⁻¹' {π x} \ {b}) :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton
        ((hfin (π x)).subset sdiff_subset).isCompact disjoint_sdiff_right
    have hcl : IsClosed (ρ '' (A ∪ B)ᶜ) :=
      (hρ.isClosedMap _ (hA.union hB).isClosed_compl)
    have hV : π ⁻¹' (ρ '' (A ∪ B)ᶜ)ᶜ ∈ 𝓝 x := by
      refine (hcl.isOpen_compl.preimage hπ).mem_nhds ?_
      rintro ⟨c, hc, hcx⟩
      by_cases hcb : c = b
      · exact hc (Or.inl (hbA hcb))
      · exact hc (Or.inr (haB ⟨hcx, hcb⟩))
    obtain ⟨U, hU, hUV, hUc⟩ := hloc x _ hV
    -- the image of the connected part lies in the two disjoint open sets and meets both
    have hpre : IsPreconnected (g '' ((↑) ⁻¹' U)) := by
      refine IsPreconnected.image ?_ g hg.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_comm]
      exact hUc
    have hsub : g '' ((↑) ⁻¹' U) ⊆ A ∪ B := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hc
      exact hUV hz ⟨g z, hc, h z⟩
    have hmeet : ∀ c C, MapClusterPt c (comap ((↑) : O → X) (𝓝 x)) g → IsOpen C → c ∈ C →
        (g '' ((↑) ⁻¹' U) ∩ C).Nonempty := fun c C hc hC hcC => by
      obtain ⟨z, hz, hzU⟩ := ((mapClusterPt_iff_frequently.1 hc C (hC.mem_nhds hcC)).and_eventually
        (preimage_mem_comap hU)).exists
      exact ⟨_, ⟨z, hzU, rfl⟩, hz⟩
    obtain ⟨z, -, hzA, hzB⟩ := hpre A B hA hB hsub (hmeet b A hb hA (hbA rfl))
      (hmeet a B ha hB (haB ⟨hfib a ha, fun e => hab (mem_singleton_iff.1 e).symm⟩))
    exact disjoint_left.1 hAB hzA hzB
  have hc := hO.continuous_extend key
  refine ⟨hO.extend g, hc, hO.extend_eq hg, fun x => ?_⟩
  refine congrFun (Continuous.ext_on hO (hρ.comp hc) hπ fun z hz => ?_) x
  exact (congrArg ρ (hO.extend_eq hg ⟨z, hz⟩)).trans (h ⟨z, hz⟩)

end FurtherTheory
