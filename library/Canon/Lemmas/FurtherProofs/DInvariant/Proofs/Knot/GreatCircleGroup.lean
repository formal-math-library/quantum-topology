import Canon.Knot.Complement
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FundamentalGroup.GreatCircleLoops

/-!
# The group of the great circle

The great circle `Knot.SphereTube.greatCircle` of the 3-sphere is the unknot.  Its complement is
the complement of the set `Sphere3.greatCircle`, so its group is infinite cyclic.  This file
identifies the group with the integers and evaluates loops of the complement that are given by
their values, in particular the loops on the boundary tori of the twisted tubes
`Knot.SphereTube.tube k`.
-/

open scoped Manifold

open unitInterval Metric

namespace FurtherProofs.DInvariant.Knot.SphereTube

open _root_.Knot _root_.Knot.SphereTube

/-- The image of the great circle is the set of points of the 3-sphere whose last two
coordinates vanish. -/
theorem carrier_greatCircle : greatCircle.carrier = Sphere3.greatCircle := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    have h := coe_greatCircle i t
    exact ⟨by rw [h]; simp, by rw [h]; simp⟩
  · rintro ⟨h2, h3⟩
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
      have h1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [Sphere3.norm_sq_eq, h2, h3] at h1
      linarith
    set z : ℂ := ⟨x.1 0, x.1 1⟩ with hz
    have hn : ‖z‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_mk]
      nlinarith
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      exact zero_ne_one hn
    refine ⟨0, z.arg, Subtype.ext ?_⟩
    rw [coe_greatCircle]
    have hc : Real.cos z.arg = x.1 0 := by
      rw [Complex.cos_arg hz0, hn, div_one]
    have hs : Real.sin z.arg = x.1 1 := by
      rw [Complex.sin_arg, hn, div_one]
    ext i
    fin_cases i
    · simpa using hc
    · simpa using hs
    · simpa using h2.symm
    · simpa using h3.symm

/-- The complement of the great circle is path connected. -/
instance : PathConnectedSpace greatCircle.complement :=
  Sphere3.pathConnectedSpace_compl carrier_greatCircle

/-- The disc coordinate of the twisted tube at a point of the unit circle. -/
theorem twist_exp (k : ℤ) (t θ : ℝ) :
    twist k (t, Complex.exp (θ * Complex.I)) =
      Complex.exp (((k * t + θ : ℝ) : ℂ) * Complex.I) := by
  unfold twist
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The normalising factor of the tube at a point of the unit circle. -/
theorem rho_exp (t θ : ℝ) : rho (t, Complex.exp (θ * Complex.I)) = Real.sqrt 2 := by
  unfold rho
  rw [Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The third coordinate of a point of the boundary torus of the twisted tube. -/
theorem tubeFun_exp_apply_two (k : ℤ) (t θ : ℝ) :
    tubeFun k (t, Complex.exp (θ * Complex.I)) 2 = (Real.sqrt 2)⁻¹ * Real.cos (k * t + θ) := by
  rw [tubeFun_apply_two, rho_exp, twist_exp, Complex.exp_ofReal_mul_I_re]

/-- The fourth coordinate of a point of the boundary torus of the twisted tube. -/
theorem tubeFun_exp_apply_three (k : ℤ) (t θ : ℝ) :
    tubeFun k (t, Complex.exp (θ * Complex.I)) 3 = (Real.sqrt 2)⁻¹ * Real.sin (k * t + θ) := by
  rw [tubeFun_apply_three, rho_exp, twist_exp, Complex.exp_ofReal_mul_I_im]

end FurtherProofs.DInvariant.Knot.SphereTube
