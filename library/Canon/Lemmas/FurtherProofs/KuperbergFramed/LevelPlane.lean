/-
Plane pieces of a level surface, and the caps of a handlebody which is cut along a disc.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Plane pieces of a level surface

A handlebody on the side `0 ≤ k` of a surface is cut along a disc. The new surface has two caps
next to the disc, and it is described by plane pieces.

## Main definitions

* `IsLevelPlane k U c`: the map `c` embeds the open set `U` of the plane into the surface `k = 0`.
* `capHeight ε s`: the squared radius of the two caps at the height `s` over the disc.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The map `c` embeds the open set `U` of the plane into the surface `k = 0`. -/
structure IsLevelPlane {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (k : M → ℝ) (U : Set ℂ) (c : ℂ → M) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ c U
  injOn : InjOn c U
  injective_mfderiv : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) c z)
  apply_eq_zero : ∀ z ∈ U, k (c z) = 0

/-- The squared radius of the two caps at the height `s` over the disc along which a handlebody is
cut: it is `-1` next to the disc, and `1` from the height `ε` on. -/
def capHeight (ε s : ℝ) : ℝ := 2 * Real.smoothTransition (2 * |s| / ε - 1) - 1

variable {ε s : ℝ}

theorem capHeight_neg (ε s : ℝ) : capHeight ε (-s) = capHeight ε s := by
  rw [capHeight, capHeight, abs_neg]

theorem capHeight_of_le (hε : 0 < ε) (hs : |s| ≤ ε / 2) : capHeight ε s = -1 := by
  rw [capHeight, Real.smoothTransition.zero_of_nonpos]
  · norm_num
  · rw [sub_nonpos, div_le_one hε]
    linarith

theorem capHeight_of_ge (hε : 0 < ε) (hs : ε ≤ |s|) : capHeight ε s = 1 := by
  rw [capHeight, Real.smoothTransition.one_of_one_le]
  · norm_num
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith

theorem capHeight_le_one (ε s : ℝ) : capHeight ε s ≤ 1 := by
  have := Real.smoothTransition.le_one (2 * |s| / ε - 1)
  rw [capHeight]
  linarith

/-- The radius of the caps is smooth. -/
theorem contDiff_capHeight (hε : 0 < ε) : ContDiff ℝ ∞ (capHeight ε) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, |s| < ε / 2 :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hε)
    exact h1.mono fun s hs => capHeight_of_le hε hs.le
  · exact (contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp s
      (((contDiffAt_const.mul (contDiffAt_abs hs)).div_const ε).sub contDiffAt_const))).sub
        contDiffAt_const

/-- The caps get wider with the height. -/
theorem deriv_capHeight_pos (h1 : ε / 2 < s) (h2 : s < ε) : 0 < deriv (capHeight ε) s := by
  have hε : 0 < ε := by linarith
  have hs : 0 < s := by linarith
  have h3 : HasDerivAt (fun s : ℝ => 2 * s / ε - 1) (2 / ε) s := by
    simpa using (((hasDerivAt_id s).const_mul 2).div_const ε).sub_const 1
  have h4 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 * s / ε - 1)).hasDerivAt.comp s h3
  have h5 : HasDerivAt (capHeight ε)
      (2 * (deriv Real.smoothTransition (2 * s / ε - 1) * (2 / ε))) s := by
    refine ((h4.const_mul 2).sub_const 1).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [capHeight, abs_of_pos ht]
    rfl
  rw [h5.deriv]
  refine mul_pos two_pos (mul_pos (Real.deriv_smoothTransition_pos ?_ ?_) (div_pos two_pos hε))
  · rw [sub_pos, one_lt_div hε]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hε]
    linarith

end FurtherProofs.KuperbergFramed
