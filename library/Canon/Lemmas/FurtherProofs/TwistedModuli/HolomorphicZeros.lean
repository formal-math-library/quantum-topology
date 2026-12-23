/-
The complement of the zeros of a holomorphic function is connected.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complement of the zeros of a holomorphic function

A set that is dense in a connected set, and connected near each of its points, is connected. So the
complement of the zeros of a holomorphic function on a convex open set is connected: this is seen on
complex lines, where the zeros are isolated.

## Main results

* `TwistedModuli.isPreconnected_of_locally`: connectedness of a dense set.
* `TwistedModuli.isPreconnected_ne_zero`: the complement of the zeros.
-/

open Set Filter Metric
open scoped Topology

namespace TwistedModuli

/-- A dense part of a connected set is connected if it is connected near every point. -/
theorem isPreconnected_of_locally {α : Type*} [TopologicalSpace α] {O D : Set α}
    (hO : IsPreconnected O) (hD : D ⊆ O) (hcl : O ⊆ closure D)
    (h : ∀ x ∈ O, ∃ V ∈ 𝓝 x, IsPreconnected (V ∩ D)) : IsPreconnected D := by
  intro u v hu hv huv hDu hDv
  have h1 : O ⊆ closure (D ∩ u) ∪ closure (D ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 huv]
    exact hcl
  obtain ⟨x, hx, hxu, hxv⟩ := isPreconnected_closed_iff.1 hO _ _ isClosed_closure isClosed_closure
    h1 (hDu.mono fun y hy => ⟨hD hy.1, subset_closure hy⟩)
    (hDv.mono fun y hy => ⟨hD hy.1, subset_closure hy⟩)
  obtain ⟨V, hV, hVD⟩ := h x hx
  obtain ⟨y, hy, hyu⟩ := mem_closure_iff_nhds.1 hxu V hV
  obtain ⟨z, hz, hzv⟩ := mem_closure_iff_nhds.1 hxv V hV
  obtain ⟨w, hw, hw'⟩ := hVD u v hu hv (inter_subset_right.trans huv) ⟨y, ⟨hy, hyu.1⟩, hyu.2⟩
    ⟨z, ⟨hz, hzv.1⟩, hzv.2⟩
  exact ⟨w, hw.2, hw'⟩

/-- A punctured disc is connected. -/
theorem isPreconnected_ball_sdiff (c : ℂ) (R : ℝ) : IsPreconnected (ball c R \ {c}) := by
  have e : ball c R \ {c} =
      (fun p : ℝ × ℝ => c + (p.1 : ℂ) * Circle.exp p.2) '' (Ioo 0 R ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hzc : z ≠ c⟩
      rw [mem_ball, dist_eq_norm] at hz
      exact ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hzc), hz⟩, trivial⟩,
        by simp [Circle.coe_exp]⟩
    · rintro ⟨⟨r, φ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      refine ⟨by simp [abs_of_pos h1, h2], fun h => ?_⟩
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 h1.ne') (Circle.coe_ne_zero _)
        (left_eq_add.1 (mem_singleton_iff.1 h).symm)
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- In one variable the complement of the zeros of a holomorphic function is connected. -/
theorem isPreconnected_ne_zero_one {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f O) : IsPreconnected {z ∈ O | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f O := hf.analyticOnNhd hO
  by_cases h0 : ∃ z ∈ O, f =ᶠ[𝓝 z] 0
  · obtain ⟨z, hz, hz0⟩ := h0
    have h1 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz hz0
    convert isPreconnected_empty (α := ℂ)
    exact eq_empty_of_forall_notMem fun w hw => hw.2 (h1 hw.1)
  push Not at h0
  have h1 (z : ℂ) (hz : z ∈ O) : ∀ᶠ w in 𝓝[≠] z, w ∈ O ∧ f w ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds (hO.eventually_mem hz)).and
      ((ha z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left (h0 z hz))
  refine isPreconnected_of_locally hc (fun z hz => hz.1) (fun z hz => ?_) fun z hz => ?_
  · exact mem_closure_of_frequently_of_tendsto (h1 z hz).frequently
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  · obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 (h1 z hz)
    refine ⟨ball z r, ball_mem_nhds z hr, ?_⟩
    by_cases hz0 : f z = 0
    · convert isPreconnected_ball_sdiff z r using 1
      ext w
      exact ⟨fun hw => ⟨hw.1, fun h => hw.2.2 (h ▸ hz0)⟩, fun hw => ⟨hw.1, h2 hw⟩⟩
    · convert isPreconnected_ball (x := z) (r := r) using 1
      refine inter_eq_left.2 fun w hw => ?_
      by_cases hwz : w = z
      · exact hwz ▸ ⟨hz, hz0⟩
      · exact h2 ⟨hw, hwz⟩

/-- A complex line meets a convex set in a convex set. -/
theorem convex_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Set V}
    (hc : Convex ℝ B) (z e : V) : Convex ℝ {t : ℂ | z + t • e ∈ B} :=
  (hc.translate_preimage_right z).linear_preimage
    ((LinearMap.toSpanSingleton ℂ V e).restrictScalars ℝ)

/-- **The complement of the zeros of a holomorphic function is connected.** -/
theorem isPreconnected_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Set V}
    (hB : IsOpen B) (hc : Convex ℝ B) {f : V → ℂ} (hf : DifferentiableOn ℂ f B) :
    IsPreconnected {z ∈ B | f z ≠ 0} := by
  refine isPreconnected_of_forall_pair fun z hz w hw => ?_
  let l (t : ℂ) : V := z + t • (w - z)
  have hl : Differentiable ℂ l := by fun_prop
  have h1 := isPreconnected_ne_zero_one (hB.preimage hl.continuous)
    (convex_line hc z (w - z)).isPreconnected (f := fun t => f (l t))
    (hf.comp hl.differentiableOn fun _ ht => ht)
  have h0 : l 0 = z := by simp [l]
  have h0' : l 1 = w := by simp [l]
  refine ⟨l '' {t ∈ l ⁻¹' B | f (l t) ≠ 0}, ?_, ⟨0, ?_, h0⟩, ⟨1, ?_, h0'⟩,
    h1.image _ hl.continuous.continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht
  · simpa [h0] using hz
  · simpa [h0'] using hw

end TwistedModuli
