/-
Moving a point inside an open connected set by an isotopy of a manifold.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Homogeneity of connected open sets of a manifold

Two points of a connected open set of interior points are exchanged by an isotopy which fixes all
other points: nearby points by a translation in a chart, the others by a chain of such.

## Main results

* `Lasagna.exists_isFixingIsotopy_apply_eq`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- An isotopy fixing all points off an open set of interior points carries one given point of it
to another, if the set is preconnected. -/
theorem exists_isFixingIsotopy_apply_eq {V : Set M} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hVi : ∀ x ∈ V, I.IsInteriorPoint x) {x y : M} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsFixingIsotopy ψ ∧ (∀ t, ∀ z ∉ V, ψ t z = z) ∧ ψ 1 x = y := by
  refine hVc.induction₂' (fun a b => ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsFixingIsotopy ψ ∧
    (∀ t, ∀ z ∉ V, ψ t z = z) ∧ ψ 1 a = b) (fun a ha => ?_) (fun a b c _ _ _ h h' => ?_) hx hy
  · -- a small ball of a chart at the point
    set e := extChartAt I a with he
    have h1 : e.target ∈ 𝓝 (e a) := by
      have h := extChartAt_target_mem_nhdsWithin (I := I) a
      rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint (hVi a ha))] at h
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (inter_mem h1 (extChartAt_preimage_mem_nhds (I := I) (hV.mem_nhds ha)))
    set B := Metric.ball (e a) r
    have hinj : InjOn e.symm B := e.symm.injOn.mono fun z hz => (hball hz).1
    have hq : ∀ z ∈ B, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ e.symm z := by
      intro z hz
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_ ?_
      · filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact ((contMDiffOn_extChartAt_symm a).mono fun v hv => (hball hv).1).contMDiffAt
          (Metric.isOpen_ball.mem_nhds hw)
      · have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := I) (hball hz).1
        have hn : range I ∈ 𝓝 z := mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
          fun v hv => extChartAt_target_subset_range a (hball hv).1
        rw [mfderivWithin_of_mem_nhds hn] at hinv
        exact hinv.bijective
    have hint : ∀ z ∈ B, I.IsInteriorPoint (e.symm z) := fun z hz => hVi _ (hball hz).2
    have hmove : ∀ z ∈ B, ∀ w ∈ B, ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsFixingIsotopy ψ ∧
        (∀ t, ∀ p ∉ V, ψ t p = p) ∧ ψ 1 (e.symm z) = e.symm w := by
      intro z hz w hw
      obtain ⟨Θ, hΘ, hΘ1⟩ := Manifold.exists_isSupportedFamily_apply_eq Metric.isOpen_ball
        (convex_ball (e a) r).isPreconnected hz hw
      obtain ⟨ψ, hψ, hoff, hon⟩ := hΘ.exists_isFixingIsotopy Metric.isOpen_ball hq hinj hint
      exact ⟨ψ, hψ, fun t p hp => hoff t p fun ⟨v, hv, hvp⟩ => hp (hvp ▸ (hball hv).2),
        by rw [hon 1 z hz, hΘ1]⟩
    have hea : e.symm (e a) = a := extChartAt_to_inv a
    have hW : e.symm '' B ∈ 𝓝 a := by
      rw [e.symm_image_eq_source_inter_preimage fun v hv => (hball hv).1]
      exact inter_mem (extChartAt_source_mem_nhds a)
        ((continuousAt_extChartAt a).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hW] with b hb
    obtain ⟨w, hw, rfl⟩ := hb
    exact ⟨hea ▸ hmove _ (Metric.mem_ball_self hr) w hw,
      hea ▸ hmove w hw _ (Metric.mem_ball_self hr)⟩
  · obtain ⟨ψ, h1, h2, h3⟩ := h
    obtain ⟨θ, g1, g2, g3⟩ := h'
    exact ⟨fun t => (ψ t).trans (θ t), h1.trans g1, fun t z hz => by simp [h2 t z hz, g2 t z hz],
      by simp [h3, g3]⟩

end Lasagna

end
