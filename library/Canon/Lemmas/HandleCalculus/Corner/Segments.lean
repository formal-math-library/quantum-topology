/-
A curve with a corner is not differentiable.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Curves with a corner

A curve which leaves a point along two straight segments of a chart that are not opposite has no
velocity at the point.

## Main results

* `HandleCalculus.not_mdifferentiableAt_of_eq_segments`: the curve is not differentiable there.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A curve which is the segment in the direction `v` of a chart forwards and the segment in the
direction `w` backwards is differentiable only if `v + w = 0`. -/
theorem not_mdifferentiableAt_of_eq_segments {φ : E → M} {γ : ℝ → M} {v w : E}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ φ 0) (hvw : v + w ≠ 0)
    (hv : ∀ t, 0 ≤ t → γ t = φ (t • v)) (hw : ∀ t, t ≤ 0 → γ t = φ ((-t) • w)) :
    ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := by
  intro hγ
  obtain ⟨Φ, h0, he⟩ := hφ
  have h00 : γ 0 = Φ 0 := by rw [hv 0 le_rfl, zero_smul, he h0]
  have hinv : MDifferentiableAt I 𝓘(ℝ, E) Φ.symm (γ 0) := h00 ▸
    ((Φ.symm.contMDiffOn _ (Φ.map_source h0)).contMDiffAt
      (Φ.open_target.mem_nhds (Φ.map_source h0))).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (Φ.symm ∘ γ) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 (hinv.comp 0 hγ)
  have key : ∀ {s : Set ℝ} {u : E} (c : ℝ), UniqueDiffWithinAt ℝ s 0 → (0 : ℝ) ∈ s →
      (∀ t ∈ s, γ t = φ ((c * t) • u)) → deriv (Φ.symm ∘ γ) 0 = c • u := fun {s u} c hs hs0 h => by
    have hev : ∀ᶠ t in 𝓝[s] (0 : ℝ), (c * t) • u ∈ Φ.source :=
      ((show Continuous fun t : ℝ => (c * t) • u by fun_prop).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds (Φ.open_source.mem_nhds h0)
    have heq : (Φ.symm ∘ γ) =ᶠ[𝓝[s] 0] fun t => (c * t) • u := by
      filter_upwards [hev, self_mem_nhdsWithin] with t ht hts
      rw [Function.comp_apply, h t hts, he ht]
      exact Φ.left_inv ht
    have hlin : HasDerivWithinAt (fun t : ℝ => (c * t) • u) (c • u) s 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const u).hasDerivWithinAt
    exact hs.eq_deriv s hd.hasDerivAt.hasDerivWithinAt
      (hlin.congr_of_eventuallyEq_of_mem heq hs0)
  have h1 : deriv (Φ.symm ∘ γ) 0 = v := by
    simpa using key 1 (uniqueDiffWithinAt_Ici 0) self_mem_Ici fun t ht => by simpa using hv t ht
  have h2 : deriv (Φ.symm ∘ γ) 0 = -w := by
    simpa using key (-1) (uniqueDiffWithinAt_Iic 0) self_mem_Iic fun t ht => by simpa using hw t ht
  exact hvw (by rw [← h1, h2, neg_add_cancel])

end HandleCalculus

end
