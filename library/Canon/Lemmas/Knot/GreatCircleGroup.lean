/-
The group of the great circle of the 3-sphere, as a knot: values of loops near the standard tubes.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops

/-!
# The group of the great circle

The great circle `Knot.SphereTube.greatCircle` of the 3-sphere is the unknot.  Its complement is
the complement of the set `Sphere3.greatCircle`, so its group is infinite cyclic.  This file
identifies the group with the integers and evaluates loops of the complement that are given by
their values, in particular the loops on the boundary tori of the twisted tubes
`Knot.SphereTube.tube k`.

* `Knot.SphereTube.groupEquiv`: the group of the great circle is infinite cyclic.
* `Knot.SphereTube.groupEquiv_eq_iff`: the integer of a loop from a polar form of its last two
  coordinates.
* `Knot.SphereTube.groupEquiv_tubeLoop`: the loop `s ↦ tube k (2π q s, e^{2π i p s})` has
  integer `p + k q`.
* `Knot.SphereTube.groupEquiv_transport`: independence of the base point.
-/

open scoped Manifold
open unitInterval Metric

namespace Knot.SphereTube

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

/-- The complement of the great circle, as a set. -/
theorem coe_complement_greatCircle :
    (greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      greatCircle.carrierᶜ := rfl

/-- The group of the great circle of the 3-sphere is infinite cyclic: the fundamental group of
its complement, at any base point, is identified with the integers.  The integer of a loop is
the number of times its last two coordinates wind counterclockwise around the origin. -/
noncomputable def groupEquiv (x : greatCircle.complement) :
    FundamentalGroup greatCircle.complement x ≃* Multiplicative ℤ :=
  Sphere3.groupEquivOfEq carrier_greatCircle x

/-- The complement of the great circle is path connected. -/
instance : PathConnectedSpace greatCircle.complement :=
  Sphere3.pathConnectedSpace_compl carrier_greatCircle

/-- The integer of a loop in the complement of the great circle, from a polar form of its last
two coordinates: if they are `ρ cos Θ` and `ρ sin Θ` along the loop, with `ρ > 0` and `Θ`
continuous, the integer is `k` exactly when `Θ 1 = Θ 0 + k * 2π`. -/
theorem groupEquiv_eq_iff {x : greatCircle.complement} (γ : Path x x) (Θ : C(I, ℝ))
    (ρ : I → ℝ) (hρ : ∀ s, 0 < ρ s) (h2 : ∀ s, (γ s).1.1 2 = ρ s * Real.cos (Θ s))
    (h3 : ∀ s, (γ s).1.1 3 = ρ s * Real.sin (Θ s)) (k : ℤ) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ Θ 1 = Θ 0 + k * (2 * Real.pi) :=
  Sphere3.groupEquivOfEq_eq_iff carrier_greatCircle γ Θ ρ hρ h2 h3 k

/-- The identification of the group of the great circle with the integers does not depend on
the base point. -/
theorem groupEquiv_transport {x y : greatCircle.complement} (δ : Path x y)
    (g : FundamentalGroup greatCircle.complement x) :
    groupEquiv y (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) = groupEquiv x g :=
  Sphere3.groupEquivOfEq_transport carrier_greatCircle δ g

/-- The group of the great circle is abelian: its commutator subgroup is trivial. -/
theorem commutator_group_eq_bot (x : greatCircle.complement) :
    commutator (FundamentalGroup greatCircle.complement x) = ⊥ :=
  Sphere3.commutator_eq_bot carrier_greatCircle x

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

/-- A loop in the complement of the great circle that runs along the curve
`s ↦ tube k (2π q s, e^{2π i p s})` on the boundary torus of the `k` times twisted tube has
integer `p + k q`. -/
theorem groupEquiv_tubeLoop (k p q : ℤ) {x : greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s : I, ((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      tubeMap k (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I))) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (p + k * q) := by
  refine (groupEquiv_eq_iff γ ⟨fun s => (p + k * q) * (2 * Real.pi * s), by fun_prop⟩
    (fun _ => (Real.sqrt 2)⁻¹) (fun _ => by positivity) (fun s => ?_) (fun s => ?_)
    (p + k * q)).2 ?_
  · have h := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => y.1 2) (hγ s)
    simp only [coe_tubeMap] at h
    rw [h, show ((p : ℂ) * (2 * Real.pi * s) * Complex.I) =
      ((p * (2 * Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, tubeFun_exp_apply_two]
    show _ = (Real.sqrt 2)⁻¹ * Real.cos ((p + k * q) * (2 * Real.pi * s))
    congr 2
    ring
  · have h := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => y.1 3) (hγ s)
    simp only [coe_tubeMap] at h
    rw [h, show ((p : ℂ) * (2 * Real.pi * s) * Complex.I) =
      ((p * (2 * Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, tubeFun_exp_apply_three]
    show _ = (Real.sqrt 2)⁻¹ * Real.sin ((p + k * q) * (2 * Real.pi * s))
    congr 2
    ring
  · show ((p : ℝ) + k * q) * (2 * Real.pi * ((1 : I) : ℝ)) =
      ((p : ℝ) + k * q) * (2 * Real.pi * ((0 : I) : ℝ)) + ((p + k * q : ℤ) : ℝ) * (2 * Real.pi)
    push_cast
    simp

end Knot.SphereTube
