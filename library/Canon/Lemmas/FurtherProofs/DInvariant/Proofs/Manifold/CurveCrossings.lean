import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Double points of immersed curves

A family of closed curves in a manifold is generic when every curve is immersed and two branches
through a common point are transversal.  This file proves the local facts behind the finiteness
of the crossings of such a family, in any manifold (boundary and corners allowed, any dimension):

A point of the `i`-th circle is a parameter `s` modulo the period `T`; two parameter points
`(i, s)`, `(j, t)` are the same point of the circles when `i = j` and `s - t` is an integer
multiple of `T`.
-/

open Set Filter Function

open scoped Topology NNReal Manifold ContDiff

namespace FurtherProofs.DInvariant.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A non-zero continuous linear map from the real line is injective. -/
theorem clm_real_injective_of_ne_zero {f : ℝ →L[ℝ] E} (h : f ≠ 0) : Injective f := by
  have h1 : f 1 ≠ 0 := by
    intro h0
    apply h
    ext
    simpa using h0
  intro x y hxy
  have h2 : (x - y) • f 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, map_sub, hxy, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 h1

end FurtherProofs.DInvariant.Manifold
