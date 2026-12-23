/-
Atlases in which each change of coordinates is one element of the group.
-/
import Canon.Geometry.GX.Structure
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Changes of coordinates by one element of the group

The changes of coordinates of a `(G, X)`-atlas agree near each point with an element of `G`, which
may vary from point to point when the overlap of the two charts is not connected. When `G` acts by
isometries, each of them determined by its values near a point, the charts can be restricted to
smaller domains such that any two of them differ, on their whole overlap, by one element of `G`.

* `GX.IsAtlas.exists_restr_forall_smul`: the restriction.
-/

open Set Filter Topology Metric

namespace GX

variable {G X M : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  [TopologicalSpace M]

/-- A change of coordinates extends, as one element of `G`, from a point to the whole domain of a
small chart. -/
theorem IsAtlas.exists_forall_eq_smul [T2Space M]
    (hG : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = x) → g = 1)
    {A : Set (OpenPartialHomeomorph M X)} (hA : IsAtlas G A) {φ ψ : OpenPartialHomeomorph M X}
    (hφ : φ ∈ A) (hψ : ψ ∈ A) {a b : X} {r s : ℝ} (hsr : s ≤ r) (ha : ball a (3 * r) ⊆ φ.target)
    (hb : ball b s ⊆ ψ.target) (hbs : IsPreconnected (ball b s)) {p : M} (hp : p ∈ φ.source)
    (hpa : φ p ∈ ball a r) (hp' : p ∈ ψ.source) (hpb : ψ p ∈ ball b s) :
    ∃ g : G, ∀ q ∈ ψ.source, ψ q ∈ ball b s → ψ q = g • φ q := by
  obtain ⟨g, hg⟩ := hA.2 φ hφ ψ hψ p ⟨hp, hp'⟩
  let W : Set M := φ.source ∩ interior {y | ψ y = g • φ y}
  have hW : IsOpen W := φ.open_source.inter isOpen_interior
  have hWe : ∀ w ∈ W, ψ w = g • φ w := fun w hw =>
    interior_subset (s := {y | ψ y = g • φ y}) hw.2
  have hsub : ψ.symm '' ball b s ⊆ W := by
    refine (hbs.image _ (ψ.continuousOn_symm.mono hb)).subset_of_closure_inter_subset hW
      ⟨p, ⟨ψ p, hpb, ψ.left_inv hp'⟩, hp, mem_interior_iff_mem_nhds.2 hg⟩ ?_
    rintro q ⟨hq, y, hy, rfl⟩
    have hqs := ψ.map_target (hb hy)
    have hqy := ψ.right_inv (hb hy)
    generalize ψ.symm y = q at hq hqs hqy
    have hz : g⁻¹ • ψ q ∈ φ.target := ha <| mem_ball.2 <| by
      have h1 : dist (g⁻¹ • ψ q) (φ p) = dist y (ψ p) := by
        rw [← dist_smul g, smul_inv_smul, hqy, hg.self_of_nhds]
      linarith [dist_triangle (g⁻¹ • ψ q) (φ p) a, dist_triangle_right y (ψ p) b,
        mem_ball.1 hpa, mem_ball.1 hpb, mem_ball.1 hy]
    have hne : (𝓝[W] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
    have hlim : ContinuousAt (fun w => φ.symm (g⁻¹ • ψ w)) q :=
      ContinuousAt.comp' (φ.symm.continuousAt hz) ((ψ.continuousAt hqs).const_smul g⁻¹)
    have hqφ : q = φ.symm (g⁻¹ • ψ q) := tendsto_nhds_unique
      (tendsto_id.mono_left nhdsWithin_le_nhds) ((hlim.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun w hw => by
          rw [hWe w hw, inv_smul_smul, φ.left_inv hw.1, id]))
    have hqφs : q ∈ φ.source := hqφ ▸ φ.map_target hz
    obtain ⟨g', hg'⟩ := hA.2 φ hφ ψ hψ q ⟨hqφs, hqs⟩
    obtain ⟨w, hw', hw⟩ := mem_closure_iff.1 hq _ isOpen_interior (mem_interior_iff_mem_nhds.2 hg')
    have := hG (g⁻¹ * g') (φ '' (W ∩ interior {y | ψ y = g' • φ y}))
      (φ.isOpen_image_of_subset_source (hW.inter isOpen_interior)
        (inter_subset_left.trans inter_subset_left)) ⟨_, w, ⟨hw, hw'⟩, rfl⟩ <| by
      rintro _ ⟨v, hv, rfl⟩
      have h : ψ v = g' • φ v := interior_subset (s := {y | ψ y = g' • φ y}) hv.2
      rw [mul_smul, ← h, hWe v hv.1, inv_smul_smul]
    exact ⟨hqφs, mem_interior_iff_mem_nhds.2 (inv_mul_eq_one.1 this ▸ hg')⟩
  exact ⟨g, fun q hq hqb => hWe q (hsub ⟨ψ q, hqb, ψ.left_inv hq⟩)⟩

/-- **Changes of coordinates by one element of the group.** Let `G` act by isometries, each of them
determined by its values on a nonempty open set, on a metric space whose balls are connected. Then
the charts of a `(G, X)`-atlas of a Hausdorff space can be restricted to smaller domains, which
still cover the space, such that any two of them differ by one element of `G` on their whole
overlap. -/
theorem IsAtlas.exists_restr_forall_smul [T2Space M]
    (hX : ∀ (x : X) (r : ℝ), IsPreconnected (ball x r))
    (hG : ∀ (g : G) (U : Set X), IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = x) → g = 1)
    {A : Set (OpenPartialHomeomorph M X)} (hA : IsAtlas G A) :
    ∃ B : Set (OpenPartialHomeomorph M X), (∀ x, ∃ φ ∈ B, x ∈ φ.source) ∧
      (∀ φ ∈ B, ∃ ψ ∈ A, ∃ U, IsOpen U ∧ φ = ψ.restr U) ∧
      ∀ φ ∈ B, ∀ ψ ∈ B, ∃ g : G, ∀ y ∈ φ.source ∩ ψ.source, ψ y = g • φ y := by
  have hU (φ : OpenPartialHomeomorph M X) (a : X) (r : ℝ) : IsOpen (φ.source ∩ φ ⁻¹' ball a r) :=
    φ.isOpen_inter_preimage isOpen_ball
  refine ⟨{χ | ∃ φ ∈ A, ∃ a r, ball a (3 * r) ⊆ φ.target ∧ 0 < r ∧
    χ = φ.restr (φ.source ∩ φ ⁻¹' ball a r)}, fun x => ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ, hx⟩ := hA.1 x
    obtain ⟨r, hr, h⟩ := isOpen_iff.1 φ.open_target (φ x) (φ.map_source hx)
    refine ⟨_, ⟨φ, hφ, φ x, r / 3, by rwa [mul_div_cancel₀ r three_ne_zero], by positivity, rfl⟩,
      ?_⟩
    rw [φ.restr_source' _ (hU φ _ _)]
    exact ⟨hx, hx, mem_ball_self (by positivity)⟩
  · rintro _ ⟨φ, hφ, a, r, -, -, rfl⟩
    exact ⟨φ, hφ, _, hU φ a r, rfl⟩
  · have key : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ a b : X, ∀ r s : ℝ, s ≤ r → 0 < s → ball a (3 * r) ⊆ φ.target →
        ball b (3 * s) ⊆ ψ.target → ∃ g : G, ∀ y ∈ φ.source ∩ φ ⁻¹' ball a r,
          y ∈ ψ.source ∩ ψ ⁻¹' ball b s → ψ y = g • φ y := by
      intro φ hφ ψ hψ a b r s hsr hs ha hb
      by_cases h : ∃ p ∈ φ.source ∩ φ ⁻¹' ball a r, p ∈ ψ.source ∩ ψ ⁻¹' ball b s
      · obtain ⟨p, hp, hp'⟩ := h
        obtain ⟨g, hg⟩ := hA.exists_forall_eq_smul hG hφ hψ hsr ha
          ((ball_subset_ball (by linarith)).trans hb) (hX b s) hp.1 hp.2 hp'.1 hp'.2
        exact ⟨g, fun y _ hy => hg y hy.1 hy.2⟩
      · exact ⟨1, fun y hy hy' => (h ⟨y, hy, hy'⟩).elim⟩
    rintro _ ⟨φ, hφ, a, r, ha, hr, rfl⟩ _ ⟨ψ, hψ, b, s, hb, hs, rfl⟩
    rw [φ.restr_source' _ (hU φ _ _), ψ.restr_source' _ (hU ψ _ _)]
    rcases le_total s r with h | h
    · obtain ⟨g, hg⟩ := key φ hφ ψ hψ a b r s h hs ha hb
      exact ⟨g, fun y hy => hg y hy.1.2 hy.2.2⟩
    · obtain ⟨g, hg⟩ := key ψ hψ φ hφ b a s r h hr hb ha
      exact ⟨g⁻¹, fun y hy => eq_inv_smul_iff.2 (hg y hy.2.2 hy.1.2).symm⟩

end GX
