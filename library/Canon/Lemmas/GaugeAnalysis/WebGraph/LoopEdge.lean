/-
The edges of a web that run along a round circle of the web are no embedded bridges.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Web
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SphereSimpleZero

/-!
# Loops are no bridges

A sphere that crosses a round circle crosses it at least twice.  So an edge that runs along a
circle contained in the web, as a loop at a vertex does, is no embedded bridge, although a small
sphere about the vertex meets that edge alone in one point or two.

## Main results

* `GaugeAnalysis.WebGraph.not_isEmbeddedBridge_of_circle_subset`: edges along such a circle.
-/

noncomputable section

namespace GaugeAnalysis

namespace WebGraph

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

/-- An edge which runs along a round unit circle contained in the web, and near whose points the
web is that circle, is no embedded bridge. -/
theorem not_isEmbeddedBridge_of_circle_subset {K : Web} {e : K.Edge} (a : ℝ)
    (hsub : {x : Space | x 2 = 0 ∧ (x 0 - a) ^ 2 + x 1 ^ 2 = 1} ⊆ K.carrier)
    (hnear : ∀ p ∈ e.points, ∀ᶠ y in 𝓝 p,
      y ∈ K.carrier → y 2 = 0 ∧ (y 0 - a) ^ 2 + y 1 ^ 2 = 1) :
    ¬ K.IsEmbeddedBridge e := by
  rintro ⟨f, x, hf, hfK, hxe, v, hv, hnot⟩
  let C : Set Space := {y | y 2 = 0 ∧ (y 0 - a) ^ 2 + y 1 ^ 2 = 1}
  let F : Space → EuclideanSpace ℝ (Fin 2) := fun y =>
    WithLp.toLp 2 ![(y 0 - a) ^ 2 + y 1 ^ 2 - 1, y 2]
  have hc : ∀ k, ContDiff ℝ ∞ fun y : Space => y k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  have hF : ContDiff ℝ ∞ F := contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact ((((hc 0).sub contDiff_const).pow 2).add ((hc 1).pow 2)).sub contDiff_const
    · exact hc 2
  have hzero : ∀ y, F y = 0 ↔ y ∈ C := by
    intro y
    constructor
    · intro h
      exact ⟨by simpa [F] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h,
        by simpa [F, sub_eq_zero] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h⟩
    · rintro ⟨h2, h⟩
      ext i
      fin_cases i <;> simp [F, h, h2]
  have hxK : f x ∈ K.carrier := (hfK.ge rfl).2
  have hxC : f x ∈ C := (hnear _ hxe).self_of_nhds hxK
  obtain ⟨h2, h01⟩ := id hxC
  have hsurj : Function.Surjective (fderiv ℝ F (f x)) := by
    let G : EuclideanSpace ℝ (Fin 2) → Space := fun z => WithLp.toLp 2
      ![a + Real.sqrt (1 + z 0) * (f x 0 - a), Real.sqrt (1 + z 0) * f x 1, z 1]
    have hG0 : G 0 = f x := PiLp.ext fun k => by fin_cases k <;> simp [G, h2]
    have hs : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) => Real.sqrt (1 + z 0)) 0 :=
      (((contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (E := fun _ : Fin 2 => ℝ)
        (i := 0)).differentiable (by simp)).differentiableAt.const_add 1).sqrt (by simp)
    have hGd : DifferentiableAt ℝ G 0 := by
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i
      · exact (hs.mul_const _).const_add _
      · exact hs.mul_const _
      · exact ((contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (E := fun _ : Fin 2 => ℝ)
          (i := 1)).differentiable (by simp)).differentiableAt
    have hinv : F ∘ G =ᶠ[𝓝 0] id := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_const.add (PiLp.continuous_apply 2 _ 0))).mem_nhds
          (show (0 : ℝ) < 1 + (0 : EuclideanSpace ℝ (Fin 2)) 0 by simp)] with z hz
      ext i
      fin_cases i
      · change (a + Real.sqrt (1 + z 0) * (f x 0 - a) - a) ^ 2
          + (Real.sqrt (1 + z 0) * f x 1) ^ 2 - 1 = z 0
        rw [add_sub_cancel_left, mul_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + z 0 from le_of_lt hz)]
        linear_combination (1 + z 0) * h01
      · rfl
    have hcomp : (fderiv ℝ F (f x)).comp (fderiv ℝ G 0) = ContinuousLinearMap.id ℝ _ := by
      rw [← hG0, ← fderiv_comp 0 ((hF.differentiable (by simp)).differentiableAt) hGd,
        hinv.fderiv_eq, fderiv_id]
    exact fun z => ⟨fderiv ℝ G 0 z, DFunLike.congr_fun hcomp z⟩
  have hvC : v ∈ tangentConeAt ℝ C (f x) := by
    refine tangentConeAt_mono_nhds (le_inf nhdsWithin_le_nhds ?_) hv
    refine le_principal_iff.2 (mem_nhdsWithin_iff_eventually.2 ?_)
    filter_upwards [hnear _ hxe] with y hy hyK using hy hyK
  obtain ⟨w, hw⟩ := SphereZero.tangentConeAt_subset_range_mfderiv (x₀ := x) hf.contMDiff hF
    (Manifold.IsImmersion.injective_mfderiv (by decide) hf.isImmersion x) hsurj
    ((hzero _).2 hxC)
    (fun y hy => hf.isEmbedding.injective (hfK.le ⟨mem_range_self y, hsub ((hzero _).1 hy)⟩))
    (fun y hy => (hzero y).2 hy) hvC
  exact hnot ⟨w, hw⟩

end WebGraph

end GaugeAnalysis

end
