/-
Integral curves of vector fields on Euclidean space, in coordinates.
-/
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Integral curves in Euclidean space

A curve in Euclidean space is an integral curve of a vector field exactly if its coordinates solve
the differential equations given by the components of the field. For linear equations `x' = a x` on
a half line the solutions are `exp (a t) x(0)`.
-/

open Filter Set
open scoped Manifold Topology

namespace Published2.Morse

/-- A curve in Euclidean space is an integral curve of the field `X` on `s` exactly if its
coordinates solve the differential equations with the components of `X`. -/
theorem isMIntegralCurveOn_euclidean_iff {n : ℕ}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} : IsMIntegralCurveOn (I := 𝓡 n) γ X s ↔
      ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun t => γ t i) (X (γ t) i) s t := by
  refine forall₂_congr fun t _ => (hasMFDerivWithinAt_iff_hasFDerivWithinAt
    (f' := (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))).trans ((hasFDerivWithinAt_piLp 2).trans
      (forall_congr' fun i => ?_))
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine iff_of_eq (congrArg (HasFDerivWithinAt _ · s t) ?_)
  ext
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) (one_smul ℝ (X (γ t)))).trans
    (one_smul ℝ _).symm

/-- The solutions of `x' = a x` on the half line of the positive numbers are the multiples of the
exponential function. -/
theorem eq_exp_mul_of_hasDerivWithinAt {a : ℝ} {x : ℝ → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (a * x t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (a * t) * x 0 := by
  have hc : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun t => Real.exp (-a * t) * x t) 0 (Ici 0) t := by
    intro t ht
    have h₁ := ((hasDerivAt_id t).const_mul (-a)).exp.hasDerivWithinAt (s := Ici 0)
    refine (h₁.mul (hx t ht)).congr_deriv ?_
    simp only [id, mul_one]
    ring
  have h := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun s hs => (hc s hs).differentiableWithinAt) (fun s hs => by
      have := (hc s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)
      simpa using this) (mem_Ici.2 ht) self_mem_Ici
  have h' : Real.exp (-a * t) * x t = x 0 := by simpa using h
  rw [← h', ← mul_assoc, ← Real.exp_add]
  simp

end Published2.Morse
