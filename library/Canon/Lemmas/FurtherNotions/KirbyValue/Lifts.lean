/-
Curves in the front boundary of a relative handlebody and their pictures in space.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Drawn

/-!
# Lifts to space

A band in the front boundary is drawn near each of its points by a smooth map to space.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.exists_lift`: such a map exists.
* `FurtherNotions.RelativeHandlebody.Region.eventuallyEq_of_lift`: it is unique, given its value at the
  point.
* `FurtherNotions.RelativeHandlebody.Region.injective_fderiv_of_lift`: its differential is injective
  where that of the band is.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R : Region}

/-- Near a point of space different points are not identified. -/
theorem exists_nhds_eq_of_rel (R : Region) (p : Space) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, R.Rel x y → x = y := by
  obtain ⟨U, hU, h⟩ := R.exists_nhds_subsingleton p
  refine ⟨U, hU, fun x hx y hy hxy => ?_⟩
  obtain e | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := hxy
  · exact e
  · have h' := (h φ hφ φ hφ b (!b) ⟨_, hx, v, mem_closedBall_of_mem_shell hv, rfl⟩
      ⟨_, hy, _, mem_closedBall_of_mem_shell (invert_mem_shell hv), rfl⟩).2
    cases b <;> simp at h'

/-- Points of space which draw the same point of the front boundary are identified. -/
theorem rel_of_mem_trace {x : R.Front} {p q : Space} (hp : p ∈ R.trace {x}) (hq : q ∈ R.trace {x}) :
    R.Rel p q :=
  toFront_eq_toFront_iff.1 (hp.2.trans hq.2.symm)

/-- A map to the front boundary is drawn in one way only, given the limit. -/
theorem eventuallyEq_of_lift {α : Type*} {l : Filter α} {f : α → R.Front} {k k' : α → Space}
    {p : Space} (hk : Tendsto k l (𝓝 p)) (hk' : Tendsto k' l (𝓝 p))
    (h : ∀ᶠ a in l, k a ∈ R.trace {f a}) (h' : ∀ᶠ a in l, k' a ∈ R.trace {f a}) : k =ᶠ[l] k' := by
  obtain ⟨U, hU, hR⟩ := R.exists_nhds_eq_of_rel p
  filter_upwards [hk hU, hk' hU, h, h'] with a h1 h2 h3 h4
  exact hR _ h1 _ h2 (rel_of_mem_trace h3 h4)

/-- Near a parameter a band is drawn by a smooth map to space. -/
theorem exists_lift {f : ℝ × ℝ → R.Front} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f) {q : ℝ × ℝ}
    {p : Space} (hp : p ∈ R.trace {f q}) :
    ∃ k : ℝ × ℝ → Space, k q = p ∧ ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ k z ∧ k z ∈ R.trace {f z} := by
  obtain ⟨hp, hpq⟩ := hp
  obtain ⟨x₀⟩ : Nonempty R.Front := ⟨f q⟩
  have h := isLocalDiffeomorphAt_point (x₀ := x₀) hp
  have hpq : R.point x₀ p = f q := (point_of_mem hp).trans hpq
  refine ⟨h.localInverse ∘ f, ?_, ?_⟩
  · rw [comp_apply, ← hpq]
    exact h.localInverse_left_inv h.localInverse_mem_target
  · have h1 : ∀ᶠ z in 𝓝 q, f z ∈ h.localInverse.source :=
      hf.continuous.continuousAt.eventually_mem (h.localInverse_open_source.mem_nhds
        (by rw [← hpq]; exact h.localInverse_mem_source))
    have h2 : ContinuousAt (h.localInverse ∘ f) q := by
      refine ContinuousAt.comp ?_ hf.continuous.continuousAt
      rw [← hpq]
      exact h.localInverse_contMDiffAt.continuousAt
    have h3 : (h.localInverse ∘ f) q = p := by
      rw [comp_apply, ← hpq]
      exact h.localInverse_left_inv h.localInverse_mem_target
    filter_upwards [h1, h2.eventually_mem (by rw [h3]; exact R.outside.isOpen.mem_nhds hp)]
      with z hz hz'
    refine ⟨?_, (mem_trace_iff_point (x₀ := x₀) hz').2 (h.localInverse_right_inv hz)⟩
    exact contMDiffAt_iff_contDiffAt.1 ((h.contmdiffOn_localInverse.contMDiffAt
      (h.localInverse_open_source.mem_nhds hz)).comp z hf.contMDiffAt)

/-- Where the differential of a band is injective, that of its drawing is. -/
theorem injective_fderiv_of_lift {f : ℝ × ℝ → R.Front} {q : ℝ × ℝ}
    (hf : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f q)) {k : ℝ × ℝ → Space}
    (hk : DifferentiableAt ℝ k q) (h : ∀ᶠ z in 𝓝 q, k z ∈ R.trace {f z}) :
    Injective (fderiv ℝ k q) := by
  have h0 : k q ∈ R.outside := h.self_of_nhds.1
  have e : R.point (f q) ∘ k =ᶠ[𝓝 q] f := h.mono fun z hz =>
    (point_of_mem hz.1).trans hz.2
  rw [← e.mfderiv_eq, mfderiv_comp q ((contMDiffAt_point h0).mdifferentiableAt (by simp))
    hk.mdifferentiableAt, mfderiv_eq_fderiv] at hf
  exact Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) (R.point (f q)) (k q)) hf

end FurtherNotions.RelativeHandlebody.Region

end
