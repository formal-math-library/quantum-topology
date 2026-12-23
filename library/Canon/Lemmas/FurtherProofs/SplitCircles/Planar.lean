/-
The connection on the plane in which the first angle is half a turn.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The connection on the plane

A connection for the split circles gives one on the plane in which the first angle is `π`.  It is
smooth, has imaginary values, and repeats up to `j` after a turn of the second angle.

## Main results

* `FurtherProofs.SplitCircles.IsConnection.contDiff_planar`: the connection on the plane is
  smooth.
* `FurtherProofs.SplitCircles.IsConnection.curvature_planar`: its curvature.
-/

open scoped ContDiff Quaternion
open Set

namespace FurtherProofs.SplitCircles

variable {D : Set (ℝ × ℝ)} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}

/-- The slab is open. -/
theorem isOpen_slab : IsOpen slab := isOpen_Ioo.prod isOpen_univ

/-- The slab is convex. -/
theorem convex_slab : Convex ℝ slab := (convex_Ioo _ _).prod convex_univ

/-- The closed slab. -/
theorem closure_slab : closure slab = Icc 0 (2 * Real.pi) ×ˢ univ := by
  rw [slab, closure_prod_eq, closure_Ioo Real.two_pi_pos.ne, closure_univ]

/-- The middle of the slab. -/
theorem mem_slab (x : ℝ × ℝ) : (Real.pi, x) ∈ slab :=
  ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, mem_univ x⟩

/-- A connection is smooth on the slab. -/
theorem IsConnection.contDiffOn (hA : IsConnection D A) : ContDiffOn ℝ ∞ A slab :=
  contDiffOn_clm_apply.2 fun v => (hA.isTwisted v).contDiffOn.mono subset_union_left

/-- The connection on the plane is smooth. -/
theorem IsConnection.contDiff_planar (hA : IsConnection D A) : ContDiff ℝ ∞ (planar A) :=
  (hA.contDiffOn.comp_contDiff (by fun_prop) mem_slab).clm_comp contDiff_const

/-- The connection on the plane has imaginary values. -/
theorem IsConnection.re_planar (hA : IsConnection D A) (x v : ℝ × ℝ) : (planar A x v).re = 0 :=
  hA.re (.inl (mem_slab x)) _

/-- The connection on the plane after a turn. -/
theorem IsConnection.planar_add (hA : IsConnection D A) (y z : ℝ) (v : ℝ × ℝ) :
    planar A (y + 2 * Real.pi, z) v = star ⟨0, 0, 1, 0⟩ * planar A (y, z) v * ⟨0, 0, 1, 0⟩ :=
  (hA.isTwisted (0, v)).turn (.inl (mem_slab (y, z)))

/-- The curvature of the connection on the plane. -/
theorem IsConnection.curvature_planar (hA : IsConnection D A) (x v w : ℝ × ℝ) :
    curvature (planar A) x v w = curvature A (Real.pi, x) (0, v) (0, w) := by
  have h : DifferentiableAt ℝ A (Real.pi, x) :=
    (hA.contDiffOn.contDiffAt (isOpen_slab.mem_nhds (mem_slab x))).differentiableAt (by simp)
  have h2 (v w : ℝ × ℝ) : fderiv ℝ (planar A) x v w = fderiv ℝ A (Real.pi, x) (0, v) (0, w) := by
    have h := HasFDerivAt.comp (g := A) x h.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) Real.pi x)
    have h : HasFDerivAt (planar A) _ x :=
      h.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) x)
    simp [h.fderiv]
  rw [curvature, curvature, h2, h2]
  rfl

end FurtherProofs.SplitCircles
