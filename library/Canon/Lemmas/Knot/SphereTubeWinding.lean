/-
Winding numbers of the loops on the boundary tori of the twisted tubes of the great circle of the
3-sphere.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Loops around the great circle of the 3-sphere

The complement of the great circle `x 2 = x 3 = 0` of the 3-sphere has infinite cyclic
fundamental group; the isomorphism `Sphere3.groupEquivOfEq` sends a loop to the number of times
its last two coordinates wind around the origin.  This file evaluates it on the loops that run on
the `k` times twisted tube `Knot.SphereTube.tubeMap k` of the great circle: the parallel winds
`k` times and the meridian once.  The loops are taken in the complement of any set that is equal
to the great circle, and are given by their points only.

## Main results

* `Knot.SphereTube.range_greatCircle`: the image of the knot `Knot.SphereTube.greatCircle` is the
  great circle.
* `Knot.SphereTube.abelianization_of_eq_iff`: classes in the abelianised group agree exactly
  when their winding numbers agree.
* `Knot.SphereTube.groupEquivOfEq_tubeMap`: the winding number of a loop on the twisted tube,
  from its circle coordinate and the polar form of its disc coordinate.
* `Knot.SphereTube.groupEquivOfEq_parallel`, `Knot.SphereTube.groupEquivOfEq_meridian`: the
  winding numbers of the parallel and of the meridian of the twisted tubes.
-/

open Metric unitInterval

namespace Knot.SphereTube

/-- Two elements of a group have the same class in the abelianisation exactly when an injective
homomorphism to a commutative group takes the same value on them. -/
theorem abelianization_of_eq_iff_of_injective {G A : Type*} [Group G] [CommGroup A] (φ : G →* A)
    (hφ : Function.Injective φ) (g h : G) :
    Abelianization.of g = Abelianization.of h ↔ φ g = φ h := by
  constructor
  · intro hgh
    simpa using congrArg (Abelianization.lift φ) hgh
  · intro hgh
    rw [hφ hgh]

/-- In the first homology of the complement of the great circle, the abelianised fundamental
group, two classes agree exactly when their winding numbers agree. -/
theorem abelianization_of_eq_iff {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : K = Sphere3.greatCircle) {x : ↥Kᶜ} (g h : FundamentalGroup ↥Kᶜ x) :
    Abelianization.of g = Abelianization.of h ↔
      Sphere3.groupEquivOfEq hK x g = Sphere3.groupEquivOfEq hK x h :=
  abelianization_of_eq_iff_of_injective (Sphere3.groupEquivOfEq hK x).toMonoidHom
    (Sphere3.groupEquivOfEq hK x).injective g h

/-- The image of the knot `Knot.SphereTube.greatCircle` is the great circle `x 2 = x 3 = 0`. -/
theorem range_greatCircle (i : Fin 1) :
    Set.range (greatCircle i) = Sphere3.greatCircle := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have h := coe_greatCircle i t
    constructor
    · show (greatCircle i t).1 2 = 0
      rw [h]
      simp
    · show (greatCircle i t).1 3 = 0
      rw [h]
      simp
  · intro hx
    have h2 : x.1 2 = 0 := hx.1
    have h3 : x.1 3 = 0 := hx.2
    have hn : ‖(x.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [Sphere3.norm_sq_eq, h2, h3] at hn
    have hn' : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by linarith
    obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, Real.cos t = x.1 0 ∧ Real.sin t = x.1 1 := by
      have hz : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
          Complex.normSq_mk]
        linarith
      refine ⟨Complex.arg ⟨x.1 0, x.1 1⟩, ?_, ?_⟩
      · have := Complex.cos_arg (x := ⟨x.1 0, x.1 1⟩) (by
          intro h0
          rw [h0, norm_zero] at hz
          exact zero_ne_one hz)
        rw [this, hz, div_one]
      · have := Complex.sin_arg (⟨x.1 0, x.1 1⟩ : ℂ)
        rw [this, hz, div_one]
    refine ⟨t, ?_⟩
    apply Subtype.ext
    rw [coe_greatCircle]
    ext j
    fin_cases j
    · simpa using ht0
    · simpa using ht1
    · simpa using h2.symm
    · simpa using h3.symm

/-- A loop in the complement of the great circle that runs through the points
`(e^{iΦ}, e^{ikΦ} R e^{iΨ}) / √(1 + R²)` of the `k` times twisted tube, for continuous functions
`Φ` and `Ψ` of the time and a positive function `R`, has winding number `m` as soon as `k Φ + Ψ`
increases by `2πm` along the loop. -/
theorem groupEquivOfEq_tubeMap (k : ℤ) {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : K = Sphere3.greatCircle) {x : ↥Kᶜ} (γ : Path x x) (Φ Ψ : C(I, ℝ)) (R : I → ℝ)
    (hR : ∀ s, 0 < R s)
    (hγ : ∀ s : I, (γ s).1 = tubeMap k (Φ s, (R s : ℂ) * Complex.exp (Ψ s * Complex.I))) (m : ℤ)
    (hm : k * Φ 1 + Ψ 1 = k * Φ 0 + Ψ 0 + m * (2 * Real.pi)) :
    Sphere3.groupEquivOfEq hK x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd m := by
  have htw : ∀ s : I, twist k (Φ s, (R s : ℂ) * Complex.exp (Ψ s * Complex.I)) =
      (R s : ℂ) * Complex.exp (((k * Φ s + Ψ s : ℝ) : ℂ) * Complex.I) := by
    intro s
    unfold twist
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  refine (Sphere3.groupEquivOfEq_eq_iff hK γ ⟨fun s => k * Φ s + Ψ s, by fun_prop⟩
    (fun s => (rho (Φ s, (R s : ℂ) * Complex.exp (Ψ s * Complex.I)))⁻¹ * R s)
    (fun s => mul_pos (inv_pos.2 (rho_pos _)) (hR s)) (fun s => ?_) (fun s => ?_) m).2 hm
  · rw [hγ s, coe_tubeMap, tubeFun_apply_two, htw, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, mul_assoc]
    rfl
  · rw [hγ s, coe_tubeMap, tubeFun_apply_three, htw, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, mul_assoc]
    rfl

/-- The parallel of the `k` times twisted tube of the great circle winds `k` times around the
great circle: a loop in the complement that runs through the points of the tube with disc
coordinate `1` has winding number `k`. -/
theorem groupEquivOfEq_parallel (k : ℤ) {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : K = Sphere3.greatCircle) {x : ↥Kᶜ} (γ : Path x x)
    (hγ : ∀ s : I, (γ s).1 = tubeMap k (2 * Real.pi * s, 1)) :
    Sphere3.groupEquivOfEq hK x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k := by
  refine groupEquivOfEq_tubeMap k hK γ ⟨fun s => 2 * Real.pi * s, by fun_prop⟩
    ⟨fun _ => 0, by fun_prop⟩ (fun _ => 1) (fun _ => one_pos) (fun s => ?_) k (by simp)
  rw [hγ s]
  simp

/-- The meridian of a twisted tube of the great circle winds once around the great circle: a
loop in the complement that runs through the points `(0, e^{2πis})` of the tube has winding
number `1`. -/
theorem groupEquivOfEq_meridian (k : ℤ) {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : K = Sphere3.greatCircle) {x : ↥Kᶜ} (γ : Path x x)
    (hγ : ∀ s : I, (γ s).1 = tubeMap k (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    Sphere3.groupEquivOfEq hK x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  refine groupEquivOfEq_tubeMap k hK γ ⟨fun _ => 0, by fun_prop⟩
    ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (fun _ => 1) (fun _ => one_pos) (fun s => ?_) 1
    (by simp)
  rw [hγ s]
  simp

end Knot.SphereTube
