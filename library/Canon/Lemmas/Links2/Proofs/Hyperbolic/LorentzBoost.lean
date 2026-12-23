import Canon.Lemmas.Manifold.SphereBoost
import Canon.Published2.Hyperbolic.LorentzBoost
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Lorentz boosts of the sphere

The boost `Manifold.boostVec v a b` along a unit vector `v` has two numbers `a`, `b` with
`b ^ 2 - a ^ 2 = 1` and `0 < b` as parameters.  These are the hyperbolic sine and cosine of exactly
one rapidity, and the boost is the projective transformation given by the Lorentz boost of this
rapidity in the direction of `v`.  So the boosts of the unit sphere are its Möbius transformations
given by the Lorentz boosts, and the pull towards `v` is the one-parameter group of these.
-/

noncomputable section

open Metric Real
open scoped RealInnerProductSpace

namespace Published2.Links.LorentzBoost

open Published2.LorentzBoost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For every unit vector `v` and every rapidity `t` the boost `Manifold.boostVec` with the
parameters `sinh t` and `cosh t` is the projective transformation given by the Lorentz boost, at
all points of the space. -/
theorem boostVec_sinh_cosh (v : sphere (0 : E) 1) (t : ℝ) :
    Manifold.boostVec (v : E) (sinh t) (cosh t) = projectiveMap (boost v t) := by
  funext x
  change _ = (sinh t * ⟪(v : E), x⟫ + cosh t * 1)⁻¹ •
    (x + ((cosh t - 1) * ⟪(v : E), x⟫ + sinh t * 1) • (v : E))
  rw [Manifold.boostVec, mul_one, mul_one, add_comm (cosh t),
    add_comm (sinh t) ((cosh t - 1) * _)]

/-- The boost `Manifold.boostVec` along a unit vector `v` with the parameters `a`, `b`, where
`b ^ 2 - a ^ 2 = 1` and `0 < b`, is the projective transformation given by the Lorentz boost in the
direction of `v` whose rapidity has the hyperbolic sine `a`. -/
theorem boostVec_eq (v : sphere (0 : E) 1) {a b : ℝ} (hab : b ^ 2 - a ^ 2 = 1) (hb : 0 < b) :
    Manifold.boostVec (v : E) a b = projectiveMap (boost v (arsinh a)) := by
  have h : √(1 + a ^ 2) = b := by rw [← hab, sub_add_cancel, sqrt_sq hb.le]
  rw [← boostVec_sinh_cosh, sinh_arsinh, cosh_arsinh, h]

/-- In dimension at least two there are no other cases: if some nonzero vector is orthogonal to the
unit vector `v`, then `Manifold.boostVec` along `v` with the parameters `a`, `b` is the projective
transformation given by the Lorentz boost of rapidity `t` exactly for `a = sinh t`, `b = cosh t`. -/
theorem boostVec_eq_iff (v : sphere (0 : E) 1) {y : E} (hy : y ≠ 0) (hv : ⟪(v : E), y⟫ = 0)
    {a b t : ℝ} :
    Manifold.boostVec (v : E) a b = projectiveMap (boost v t) ↔ a = sinh t ∧ b = cosh t := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, boostVec_sinh_cosh]⟩
  have h1 := congrFun h y
  rw [← boostVec_sinh_cosh, Manifold.boostVec, Manifold.boostVec, hv] at h1
  have h2 := congrArg (fun x => ⟪y, x⟫) h1
  have h3 := congrArg (fun x => ⟪(v : E), x⟫) h1
  have h4 : ⟪y, (v : E)⟫ = 0 := by rw [real_inner_comm]; exact hv
  have h5 : ⟪(v : E), v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v.2, one_pow]
  simp only [inner_smul_right, inner_add_right, h4, hv, h5, mul_zero, add_zero, zero_add,
    mul_one] at h2 h3
  have h6 := inv_inj.1 (mul_right_cancel₀ (inner_self_ne_zero.2 hy) h2)
  rw [h6] at h3
  exact ⟨mul_left_cancel₀ (inv_ne_zero (cosh_pos t).ne') h3, h6⟩

/-- The boost `Manifold.sphereBoost` of the unit sphere along `v` is the Möbius transformation given
by the Lorentz boost in the direction of `v`, for all parameters `a`, `b` of a boost: the rapidity
is the number with the hyperbolic sine `a`. -/
theorem sphereBoost_eq {v : E} (hv : ‖v‖ = 1) {a b : ℝ} (hab : b ^ 2 - a ^ 2 = 1) (hb : 0 < b) :
    Manifold.sphereBoost hv hab hb =
      sphereMap ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ (arsinh a) :=
  funext fun x => Subtype.ext (congrFun (boostVec_eq ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ hab hb) x)

/-- The flow `Manifold.spherePull` that pulls the unit sphere towards `v` is the one-parameter group
of the hyperbolic Möbius transformations with the fixed points `v` and `-v`, at all times. -/
theorem spherePull_eq {v : E} (hv : ‖v‖ = 1) :
    Manifold.spherePull hv = sphereFlow ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ :=
  funext fun t => funext fun x =>
    Subtype.ext (congrFun (boostVec_sinh_cosh ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ t) x)

end Published2.Links.LorentzBoost
