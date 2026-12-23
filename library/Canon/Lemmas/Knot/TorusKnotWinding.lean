/-
The winding homomorphism of the complement of a torus knot in the 3-sphere.
-/
import Canon.Lemmas.Knot.TorusKnotTube
import Canon.Lemmas.FundamentalGroup.CircleIndex

/-!
# Winding numbers around a torus knot

The torus knot `T(p, q)` in the unit sphere of `ℝ⁴ = ℂ²` is the zero set on the sphere of the
function `(z₁, z₂) ↦ (√2 z₁)^p - (√2 z₂)^q`.  The direction of this function is a map of the knot
complement to the circle, and it induces a homomorphism of the fundamental group of the
complement to the integers: the number of times the value of the function winds around the
origin along a loop.

This file defines the function and the homomorphism, and evaluates the homomorphism on the
meridian and on the parallel of the tubes `Knot.TorusKnotTube.tube p q h k`: the meridian winds
once and the parallel `p q + k` times.

## Main results

* `Knot.TorusKnotTube.milnorFun`: the function, and
  `Knot.TorusKnotTube.exists_eq_torusPoint_of_milnorFun_eq_zero`: its zero set on the sphere.
* `Knot.TorusKnotTube.milnorFun_tubeFun`: the function on the tube.
* `Knot.TorusKnotTube.windingHom`: the winding homomorphism.
* `Knot.TorusKnotTube.windingHom_meridian`, `Knot.TorusKnotTube.windingHom_parallel`: its values
  on the meridian and on the parallel of the tubes.
-/

open scoped Manifold ContDiff
open Metric Real unitInterval

noncomputable section

namespace Knot.TorusKnotTube

/-- The signed power of a complex number: `z ^ m` for `m ≥ 0` and the `-m`-th power of the
conjugate of `z` for `m < 0`.  It is continuous on the whole plane, and on the unit circle it is
the `m`-th power. -/
def signedPow (m : ℤ) (z : ℂ) : ℂ :=
  if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs

/-- The signed power is continuous. -/
theorem continuous_signedPow (m : ℤ) : Continuous (signedPow m) := by
  unfold signedPow
  split_ifs
  · exact continuous_pow _
  · exact Complex.continuous_conj.pow _

/-- The modulus of the signed power. -/
theorem norm_signedPow (m : ℤ) (z : ℂ) : ‖signedPow m z‖ = ‖z‖ ^ m.natAbs := by
  unfold signedPow
  split_ifs
  · rw [norm_pow]
  · rw [norm_pow, RCLike.norm_conj]

/-- The signed power in polar form: `r e^{iθ}` goes to `r ^ |m| e^{imθ}`. -/
theorem signedPow_polar (m : ℤ) (r θ : ℝ) :
    signedPow m ((r : ℂ) * Complex.exp (θ * Complex.I)) =
      ((r ^ m.natAbs : ℝ) : ℂ) * Complex.exp (m * θ * Complex.I) := by
  unfold signedPow
  split_ifs with hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Int.natAbs_natCast, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.1 hm))
    rw [Int.natAbs_neg, Int.natAbs_natCast, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring

/-- The function `(z₁, z₂) ↦ (√2 z₁)^p - (√2 z₂)^q` on `ℝ⁴ = ℂ²`, with signed powers.  On the unit
sphere it vanishes exactly on the torus knot `T(p, q)`, and its argument is the projection of the
Milnor fibration of the knot complement over the circle. -/
def milnorFun (p q : ℤ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  signedPow p (((√2 : ℝ) : ℂ) * ⟨x 0, x 1⟩) - signedPow q (((√2 : ℝ) : ℂ) * ⟨x 2, x 3⟩)

/-- The function `milnorFun` is continuous. -/
theorem continuous_milnorFun (p q : ℤ) : Continuous (milnorFun p q) := by
  have h : ∀ i j : Fin 4, Continuous fun x : EuclideanSpace ℝ (Fin 4) => (⟨x i, x j⟩ : ℂ) := by
    intro i j
    have hi : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hj : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have : (fun x : EuclideanSpace ℝ (Fin 4) => (⟨x i, x j⟩ : ℂ)) =
        fun x => ((x i : ℝ) : ℂ) + ((x j : ℝ) : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp
    rw [this]
    exact (Complex.continuous_ofReal.comp hi).add
      ((Complex.continuous_ofReal.comp hj).mul continuous_const)
  unfold milnorFun
  exact ((continuous_signedPow p).comp (continuous_const.mul (h 0 1))).sub
    ((continuous_signedPow q).comp (continuous_const.mul (h 2 3)))

/-- The function `milnorFun` at a point in polar coordinates. -/
theorem milnorFun_torusPoint (p q : ℤ) (r₁ r₂ θ ψ : ℝ) :
    milnorFun p q (torusPoint r₁ r₂ θ ψ) =
      (((√2 * r₁) ^ p.natAbs : ℝ) : ℂ) * Complex.exp (p * θ * Complex.I) -
        (((√2 * r₂) ^ q.natAbs : ℝ) : ℂ) * Complex.exp (q * ψ * Complex.I) := by
  have h : ∀ r α : ℝ, ((√2 : ℝ) : ℂ) * (⟨r * cos α, r * sin α⟩ : ℂ) =
      ((√2 * r : ℝ) : ℂ) * Complex.exp (α * Complex.I) := by
    intro r α
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re, mul_assoc]
    · simp [Complex.exp_ofReal_mul_I_im, mul_assoc]
  unfold milnorFun
  rw [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two, torusPoint.apply_three,
    h, h, signedPow_polar, signedPow_polar]

/-- On the unit sphere the function `milnorFun` vanishes only on the curve
`t ↦ (e^{iqt}, e^{ipt}) / √2`, if `p` and `q` are coprime. -/
theorem exists_eq_torusPoint_of_milnorFun_eq_zero {p q : ℤ} (hpq : IsCoprime p q)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (h0 : milnorFun p q x = 0) :
    ∃ t : ℝ, x = torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set z₁ : ℂ := ⟨x 0, x 1⟩ with hz₁
  set z₂ : ℂ := ⟨x 2, x 3⟩ with hz₂
  -- the two moduli
  have hn : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h1
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
    linarith
  have hmod : (√2 * ‖z₁‖) ^ p.natAbs = (√2 * ‖z₂‖) ^ q.natAbs := by
    have h1 : signedPow p (((√2 : ℝ) : ℂ) * z₁) = signedPow q (((√2 : ℝ) : ℂ) * z₂) :=
      sub_eq_zero.1 h0
    have h3 := congrArg norm h1
    rwa [norm_signedPow, norm_signedPow, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h2.le] at h3
  set a := √2 * ‖z₁‖ with ha
  set b := √2 * ‖z₂‖ with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : a ^ 2 + b ^ 2 = 2 := by
    rw [ha, hb, mul_pow, mul_pow, hsq]
    linarith
  have hp0 : p.natAbs = 0 → q.natAbs = 1 := by
    intro hp
    have hp' : p = 0 := Int.natAbs_eq_zero.1 hp
    rw [hp', isCoprime_zero_left] at hpq
    exact Int.isUnit_iff_natAbs_eq.1 hpq
  have hq0 : q.natAbs = 0 → p.natAbs = 1 := by
    intro hq
    have hq' : q = 0 := Int.natAbs_eq_zero.1 hq
    rw [hq', isCoprime_zero_right] at hpq
    exact Int.isUnit_iff_natAbs_eq.1 hpq
  have ha1 : a = 1 := by
    rcases lt_trichotomy a 1 with hlt | heq | hgt
    · exfalso
      have hb1 : 1 < b := by nlinarith
      by_cases hq : q.natAbs = 0
      · have hp := hq0 hq
        rw [hp, hq, pow_one, pow_zero] at hmod
        linarith
      · have h3 : 1 < b ^ q.natAbs := one_lt_pow₀ hb1 hq
        have h4 : a ^ p.natAbs ≤ 1 := pow_le_one₀ ha0 hlt.le
        linarith
    · exact heq
    · exfalso
      have hb1 : b < 1 := by nlinarith
      by_cases hp : p.natAbs = 0
      · have hq := hp0 hp
        rw [hp, hq, pow_one, pow_zero] at hmod
        linarith
      · have h3 : 1 < a ^ p.natAbs := one_lt_pow₀ hgt hp
        have h4 : b ^ q.natAbs ≤ 1 := pow_le_one₀ hb0 hb1.le
        linarith
  have hb1 : b = 1 := by nlinarith
  have hz₁n : ‖z₁‖ = 1 / √2 := by
    rw [eq_div_iff h2.ne', mul_comm]; exact ha1
  have hz₂n : ‖z₂‖ = 1 / √2 := by
    rw [eq_div_iff h2.ne', mul_comm]; exact hb1
  -- the two arguments
  set α := Complex.arg z₁ with hα
  set β := Complex.arg z₂ with hβ
  have e₁ : z₁ = ((1 / √2 : ℝ) : ℂ) * Complex.exp (α * Complex.I) := by
    rw [← hz₁n]; exact (Complex.norm_mul_exp_arg_mul_I z₁).symm
  have e₂ : z₂ = ((1 / √2 : ℝ) : ℂ) * Complex.exp (β * Complex.I) := by
    rw [← hz₂n]; exact (Complex.norm_mul_exp_arg_mul_I z₂).symm
  have hxp : x = torusPoint (1 / √2) (1 / √2) α β := by
    rw [euclidean_four_ext_iff]
    have r₁ := congrArg Complex.re e₁
    have i₁ := congrArg Complex.im e₁
    have r₂ := congrArg Complex.re e₂
    have i₂ := congrArg Complex.im e₂
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at r₁ i₁ r₂ i₂
    exact ⟨r₁, i₁, r₂, i₂⟩
  -- the relation between the arguments
  have hrel : ∃ m : ℤ, (p : ℝ) * α - q * β = m * (2 * π) := by
    have h1 := h0
    rw [hxp, milnorFun_torusPoint] at h1
    have h3 : (√2 : ℝ) * (1 / √2) = 1 := by field_simp
    rw [h3, one_pow, one_pow, Complex.ofReal_one, one_mul, one_mul, sub_eq_zero] at h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨m, ?_⟩
    have h4 : (((p : ℝ) * α - q * β : ℝ) : ℂ) * Complex.I =
        ((m * (2 * π) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hm
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h4
  obtain ⟨m, hm⟩ := hrel
  obtain ⟨u, v, huv⟩ := hpq
  have huv' : (u : ℝ) * p + v * q = 1 := by exact_mod_cast huv
  refine ⟨v * α + u * β, ?_⟩
  rw [hxp]
  refine torusPoint.eq_iff.2 ⟨Or.inr ⟨u * m, ?_⟩, Or.inr ⟨-(v * m), ?_⟩⟩
  · push_cast
    linear_combination (-α) * huv' + (u : ℝ) * hm
  · push_cast
    linear_combination (-β) * huv' - (v : ℝ) * hm

/-- The function `milnorFun` does not vanish on the complement of the torus knot in the
3-sphere. -/
theorem milnorFun_ne_zero {p q : ℤ} (h : Int.gcd p q = 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ Set.range (torusKnot p q h 0)) :
    milnorFun p q (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := exists_eq_torusPoint_of_milnorFun_eq_zero (Int.isCoprime_iff_gcd_eq_one.2 h)
    (mem_sphere_zero_iff_norm.1 x.2) h0
  exact hx ⟨t, Subtype.ext (by rw [coe_torusKnot, ht])⟩

/-- The function `milnorFun` in the coordinates `c + i s` of the sphere near the Clifford torus,
up to the factor `e^{ipqt}`: the difference
`(√2 cos (π/4 - s))^|p| e^{-ip²c} - (√2 sin (π/4 - s))^|q| e^{iq²c}`. -/
def coreFun (p q : ℤ) (ζ : ℂ) : ℂ :=
  (((√2 * cos (π / 4 - ζ.im)) ^ p.natAbs : ℝ) : ℂ) *
      Complex.exp (-((p : ℂ) ^ 2 * ζ.re * Complex.I)) -
    (((√2 * sin (π / 4 - ζ.im)) ^ q.natAbs : ℝ) : ℂ) *
      Complex.exp ((q : ℂ) ^ 2 * ζ.re * Complex.I)

/-- The function `milnorFun` on the tube: `e^{ipqt}` times a function of the disc coordinate. -/
theorem milnorFun_tubeFun (p q k : ℤ) (x : ℝ × ℂ) :
    milnorFun p q (tubeFun p q k x) =
      Complex.exp (p * q * x.1 * Complex.I) * coreFun p q (bend p q k x) := by
  unfold tubeFun coreFun
  rw [milnorFun_torusPoint, mul_sub]
  congr 1
  · rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring


/-- The direction of the function `milnorFun` on the complement of the torus knot, as a map to
the circle. -/
def windingMap (p q : ℤ) (h : Int.gcd p q = 1) :
    C(↥(Set.range (torusKnot p q h 0))ᶜ, Circle) :=
  Circle.unitVectorMap
    (fun x => milnorFun p q
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    ((continuous_milnorFun p q).comp (continuous_subtype_val.comp continuous_subtype_val))
    (fun x => milnorFun_ne_zero h x.2)

/-- The winding homomorphism of the complement of the torus knot: the class of a loop goes to the
number of times the value of `milnorFun` winds around the origin along the loop. -/
def windingHom (p q : ℤ) (h : Int.gcd p q = 1) (x : ↥(Set.range (torusKnot p q h 0))ᶜ) :
    FundamentalGroup ↥(Set.range (torusKnot p q h 0))ᶜ x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (windingMap p q h x)).toMonoidHom.comp
    (FundamentalGroup.map (windingMap p q h) x)

/-- The winding homomorphism on the class of a loop. -/
theorem windingHom_fromPath (p q : ℤ) (h : Int.gcd p q = 1)
    {x : ↥(Set.range (torusKnot p q h 0))ᶜ} (γ : Path x x) :
    windingHom p q h x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Circle.fundamentalGroupEquiv (windingMap p q h x) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.map (windingMap p q h).continuous))) :=
  rfl

/-- The winding number of a loop read off from a polar form of the values of `milnorFun`: if the
values are `c e^{iΓ}` with `c > 0` and a continuous angle `Γ` that increases by `k` full turns,
then the class of the loop goes to `k`. -/
theorem windingHom_eq_of_polar (p q : ℤ) (h : Int.gcd p q = 1)
    {x : ↥(Set.range (torusKnot p q h 0))ᶜ} (γ : Path x x) (Γ : C(I, ℝ)) (c : I → ℝ)
    (hc : ∀ s, 0 < c s)
    (hΓ : ∀ s, milnorFun p q (((γ s : ↥(Set.range (torusKnot p q h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      (c s : ℂ) * Complex.exp (Γ s * Complex.I))
    (k : ℤ) (hk : Γ 1 = Γ 0 + k * (2 * π)) :
    windingHom p q h x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k := by
  rw [windingHom_fromPath]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff _ Γ (fun s => ?_) k).2 hk
  obtain ⟨_, h'⟩ := Circle.eq_unitVector (u := Circle.exp (Γ s)) (hc s)
    ((hΓ s).trans (by rw [Circle.coe_exp]))
  exact h'


/-- The function `coreFun` is smooth. -/
theorem contDiff_coreFun (p q : ℤ) : ContDiff ℝ ∞ (coreFun p q) := by
  have hre : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun ζ : ℂ => ζ.im := Complex.imCLM.contDiff
  have hof : ContDiff ℝ ∞ fun r : ℝ => (r : ℂ) := Complex.ofRealCLM.contDiff
  unfold coreFun
  refine ContDiff.sub (ContDiff.mul ?_ ?_) (ContDiff.mul ?_ ?_)
  · exact hof.comp ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.sub him))).pow _)
  · exact Complex.contDiff_exp.comp
      ((contDiff_const.mul (hof.comp hre)).mul contDiff_const).neg
  · exact hof.comp ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.sub him))).pow _)
  · exact Complex.contDiff_exp.comp ((contDiff_const.mul (hof.comp hre)).mul contDiff_const)

/-- The function `coreFun` on the real axis, the Clifford torus. -/
theorem coreFun_ofReal (p q : ℤ) (c : ℝ) :
    coreFun p q (c : ℂ) =
      Complex.exp (-((p : ℂ) ^ 2 * c * Complex.I)) - Complex.exp ((q : ℂ) ^ 2 * c * Complex.I) := by
  have h2 : (√2 : ℝ) * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold coreFun
  rw [Complex.ofReal_im, Complex.ofReal_re, sub_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
    h2, one_pow, one_pow, Complex.ofReal_one, one_mul, one_mul]

/-- The function `coreFun` on the imaginary axis, across the Clifford torus. -/
theorem coreFun_ofReal_mul_I (p q : ℤ) (s : ℝ) :
    coreFun p q ((s : ℂ) * Complex.I) =
      (((√2 * cos (π / 4 - s)) ^ p.natAbs - (√2 * sin (π / 4 - s)) ^ q.natAbs : ℝ) : ℂ) := by
  unfold coreFun
  simp

/-- The function `coreFun` does not vanish at the points of the Clifford torus close to the
knot, other than those of the knot. -/
theorem coreFun_ofReal_ne_zero {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) {c : ℝ} (hc : 0 < c)
    (hc' : c * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) < 2 * π) : coreFun p q (c : ℂ) ≠ 0 := by
  rw [coreFun_ofReal]
  intro h0
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (sub_eq_zero.1 h0)
  have hN : 0 < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    rcases hpq with h0 | h0
    · have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      positivity
    · have : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      positivity
  have h1 : ((-(c * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) : ℝ) : ℂ) * Complex.I =
      ((m * (2 * π) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hm
  have h2 : -(c * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) = m * (2 * π) := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1
  have h3 : (m : ℝ) < 0 := by
    by_contra hcon
    have : 0 ≤ (m : ℝ) * (2 * π) := mul_nonneg (not_lt.1 hcon) (by positivity)
    nlinarith [mul_pos hc hN]
  have h4 : (-1 : ℝ) < m := by
    by_contra hcon
    have : (m : ℝ) * (2 * π) ≤ -1 * (2 * π) :=
      mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity)
    linarith
  have h5 : m < 0 := by exact_mod_cast h3
  have h6 : -1 < m := by exact_mod_cast h4
  omega

/-- The disc coordinate on the parallel of the untwisted tube: the constant `ε / √2`. -/
theorem bend_zero_one (p q : ℤ) (t : ℝ) : bend p q 0 (t, 1) = ((eps p q / √2 : ℝ) : ℂ) := by
  unfold bend SphereTube.twist SphereTube.rho
  norm_num

/-- The parallel of the untwisted tube winds `p q` times: along it the function `milnorFun` is a
constant times `e^{ipqt}`. -/
theorem windingHom_parallel_zero (p q : ℤ) (h : Int.gcd p q = 1)
    {x : ↥(Set.range (torusKnot p q h 0))ᶜ} (γ : Path x x)
    (hγ : ∀ s : I, (((γ s : ↥(Set.range (torusKnot p q h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun p q 0 (2 * π * s, 1)) :
    windingHom p q h x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (p * q) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hδ : 0 < eps p q / √2 := div_pos (eps_pos p q) h2
  have hδ' : eps p q / √2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) < 2 * π := by
    have h1 := eps_mul_lt_half p q
    have h3 : eps p q / √2 ≤ eps p q := by
      rw [div_le_iff₀ h2]
      have h4 : (1 : ℝ) ≤ √2 := by
        rw [show (1 : ℝ) = √1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [eps_pos p q]
    have h5 : eps p q / √2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤
        eps p q * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith [Real.two_le_pi]
  have hG := coreFun_ofReal_ne_zero (ne_zero_or_ne_zero_of_gcd_eq_one h) hδ hδ'
  set G := coreFun p q ((eps p q / √2 : ℝ) : ℂ) with hGdef
  refine windingHom_eq_of_polar p q h γ
    ⟨fun s => Complex.arg G + ((p * q : ℤ) : ℝ) * (2 * π * s), by fun_prop⟩ (fun _ => ‖G‖)
    (fun _ => norm_pos_iff.2 hG) (fun s => ?_) (p * q) (by simp)
  rw [hγ s, milnorFun_tubeFun, bend_zero_one]
  show _ * G = _
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I G]
  simp only [ContinuousMap.coe_mk]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The derivative of `coreFun` at the origin in the direction of the Clifford torus. -/
theorem fderiv_coreFun_zero_one (p q : ℤ) :
    fderiv ℝ (coreFun p q) 0 1 = -(((p : ℂ) ^ 2 + (q : ℂ) ^ 2) * Complex.I) := by
  have h1 := hasDerivAt_comp_line (((contDiff_coreFun p q).differentiable (by simp)) 0) (1 : ℂ)
  have hfun : (fun s : ℝ => coreFun p q (0 + s • (1 : ℂ))) = fun s : ℝ =>
      Complex.exp (-((p : ℂ) ^ 2 * s * Complex.I)) -
        Complex.exp ((q : ℂ) ^ 2 * s * Complex.I) := by
    funext s
    rw [zero_add, Complex.real_smul, mul_one, coreFun_ofReal]
  rw [hfun] at h1
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have e1 : HasDerivAt (fun s : ℝ => Complex.exp (-((p : ℂ) ^ 2 * s * Complex.I)))
      (-((p : ℂ) ^ 2 * Complex.I)) 0 := by
    have h3 := (((hs.const_mul ((p : ℂ) ^ 2)).mul_const Complex.I).neg).cexp
    simpa using h3
  have e2 : HasDerivAt (fun s : ℝ => Complex.exp ((q : ℂ) ^ 2 * s * Complex.I))
      ((q : ℂ) ^ 2 * Complex.I) 0 := by
    have h3 := ((hs.const_mul ((q : ℂ) ^ 2)).mul_const Complex.I).cexp
    simpa using h3
  rw [h1.unique (e1.sub e2)]
  ring

/-- The derivative of `coreFun` at the origin in the direction across the Clifford torus. -/
theorem fderiv_coreFun_zero_I (p q : ℤ) :
    fderiv ℝ (coreFun p q) 0 Complex.I = (((p.natAbs : ℝ) + (q.natAbs : ℝ) : ℝ) : ℂ) := by
  have h1 := hasDerivAt_comp_line (((contDiff_coreFun p q).differentiable (by simp)) 0) Complex.I
  have hfun : (fun s : ℝ => coreFun p q (0 + s • Complex.I)) = fun s : ℝ =>
      (((√2 * cos (π / 4 - s)) ^ p.natAbs - (√2 * sin (π / 4 - s)) ^ q.natAbs : ℝ) : ℂ) := by
    funext s
    rw [zero_add, Complex.real_smul, coreFun_ofReal_mul_I]
  rw [hfun] at h1
  have h2 : (√2 : ℝ) * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hA : HasDerivAt (fun s : ℝ => π / 4 - s) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (π / 4)
  have hc : HasDerivAt (fun s : ℝ => √2 * cos (π / 4 - s)) 1 0 := by
    refine ((hA.cos).const_mul √2).congr_deriv ?_
    rw [sub_zero, Real.sin_pi_div_four, mul_neg_one, neg_neg, h2]
  have hs : HasDerivAt (fun s : ℝ => √2 * sin (π / 4 - s)) (-1) 0 := by
    refine ((hA.sin).const_mul √2).congr_deriv ?_
    rw [sub_zero, Real.cos_pi_div_four, mul_neg_one, mul_neg, h2]
  have e := ((hc.pow p.natAbs).sub (hs.pow q.natAbs)).ofReal_comp
  rw [h1.unique e]
  simp only [sub_zero, Real.cos_pi_div_four, Real.sin_pi_div_four, h2, one_pow, mul_one]
  push_cast
  ring

/-- A point of the tube off the core does not lie on the knot. -/
theorem tube_notMem_range (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    tube p q h k 0 (t, w) ∉ Set.range (torusKnot p q h 0) := by
  rintro ⟨s, hs⟩
  rw [← (tube p q h k).core 0 s] at hs
  exact hw ((tube p q h k).injective hs).2.1.symm

/-- The function `milnorFun` on the meridian disc of the tube over the parameter `0`. -/
theorem milnorFun_tubeFun_zero (p q k : ℤ) (w : ℂ) :
    milnorFun p q (tubeFun p q k (0, w)) = coreFun p q (bend p q k (0, w)) := by
  rw [milnorFun_tubeFun]
  simp

/-- The meridian of each tube winds once: the function `milnorFun` has a zero of index one at the
centre of a meridian disc. -/
theorem windingHom_meridian (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ)
    {x : ↥(Set.range (torusKnot p q h 0))ᶜ} (γ : Path x x)
    (hγ : ∀ s : I, (((γ s : ↥(Set.range (torusKnot p q h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun p q k (0, Complex.exp (2 * π * s * Complex.I))) :
    windingHom p q h x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  have hpq := ne_zero_or_ne_zero_of_gcd_eq_one h
  -- the function on the meridian disc
  set f : ℂ → ℂ := fun w => milnorFun p q (tubeFun p q k (0, w)) with hf
  have hf' : f = fun w => coreFun p q (bend p q k (0, w)) := by
    funext w
    exact milnorFun_tubeFun_zero p q k w
  have hcont : Continuous f :=
    (continuous_milnorFun p q).comp
      ((contDiff_tubeFun p q k).continuous.comp (Continuous.prodMk_right (0 : ℝ)))
  have h0 : f 0 = 0 := by
    rw [hf']
    show coreFun p q (bend p q k (0, 0)) = 0
    rw [bend_zero, ← Complex.ofReal_zero, coreFun_ofReal]
    simp
  have hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → f w ≠ 0 := by
    intro w hw _
    exact milnorFun_ne_zero h (tube_notMem_range p q h k 0 hw)
  -- differentiability and the derivative
  have hcore : DifferentiableAt ℝ (coreFun p q) 0 :=
    ((contDiff_coreFun p q).differentiable (by simp)) 0
  have hbend : DifferentiableAt ℝ (fun w : ℂ => bend p q k (0, w)) 0 := by
    have h1 : DifferentiableAt ℝ (bend p q k) ((0 : ℝ), (0 : ℂ)) :=
      ((contDiff_bend p q k).differentiable (by simp)) _
    have h2 : DifferentiableAt ℝ (fun w : ℂ => ((0 : ℝ), w)) 0 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact DifferentiableAt.comp (g := bend p q k) (f := fun w : ℂ => ((0 : ℝ), w)) (0 : ℂ) h1 h2
  have hdiff : DifferentiableAt ℝ f 0 := by
    rw [hf']
    have h1 : DifferentiableAt ℝ (coreFun p q) (bend p q k (0, (0 : ℂ))) := by
      rw [bend_zero]; exact hcore
    exact DifferentiableAt.comp (g := coreFun p q) (f := fun w : ℂ => bend p q k (0, w))
      (0 : ℂ) h1 hbend
  have hA : ∀ b : ℂ, fderiv ℝ f 0 b = eps p q • fderiv ℝ (coreFun p q) 0 b := by
    intro b
    have h1 := hasDerivAt_comp_line hdiff b
    have h2 : HasFDerivAt (coreFun p q) (fderiv ℝ (coreFun p q) 0)
        (bend p q k (0, (0 : ℝ) • b)) := by
      rw [zero_smul, bend_zero]; exact hcore.hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => coreFun p q (bend p q k (0, s • b)))
        (fderiv ℝ (coreFun p q) 0 (eps p q • b)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := coreFun p q)
        (f := fun s : ℝ => bend p q k (0, s • b)) (0 : ℝ) h2 (hasDerivAt_bend_line p q k b)
    have hfun : (fun s : ℝ => f (0 + s • b)) =
        fun s : ℝ => coreFun p q (bend p q k (0, s • b)) := by
      funext s
      rw [hf', zero_add]
    rw [hfun] at h1
    rw [h1.unique h3, map_smul]
  have hN : 0 < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    rcases hpq with h0 | h0
    · have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      positivity
    · have : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      positivity
  have hM : 0 < (p.natAbs : ℝ) + (q.natAbs : ℝ) := by
    rcases hpq with h0 | h0
    · have : 0 < (p.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 h0
      positivity
    · have : 0 < (q.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 h0
      positivity
  have hε := eps_pos p q
  have hdet : 0 < (fderiv ℝ f 0 1).re * (fderiv ℝ f 0 Complex.I).im -
      (fderiv ℝ f 0 1).im * (fderiv ℝ f 0 Complex.I).re := by
    rw [hA, hA, fderiv_coreFun_zero_one, fderiv_coreFun_zero_I]
    have e1 : (eps p q • -(((p : ℂ) ^ 2 + (q : ℂ) ^ 2) * Complex.I)).re = 0 := by
      rw [Complex.real_smul]
      have : -(((p : ℂ) ^ 2 + (q : ℂ) ^ 2) * Complex.I) =
          ((-((p : ℝ) ^ 2 + (q : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    have e2 : (eps p q • -(((p : ℂ) ^ 2 + (q : ℂ) ^ 2) * Complex.I)).im =
        -(eps p q * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) := by
      rw [Complex.real_smul]
      have : -(((p : ℂ) ^ 2 + (q : ℂ) ^ 2) * Complex.I) =
          ((-((p : ℝ) ^ 2 + (q : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      ring
    have e3 : (eps p q • (((p.natAbs : ℝ) + (q.natAbs : ℝ) : ℝ) : ℂ)).re =
        eps p q * ((p.natAbs : ℝ) + (q.natAbs : ℝ)) := by
      rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e4 : (eps p q • (((p.natAbs : ℝ) + (q.natAbs : ℝ) : ℝ) : ℂ)).im = 0 := by
      rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [e1, e2, e3, e4]
    have := mul_pos (mul_pos hε hN) (mul_pos hε hM)
    linarith
  rw [windingHom_fromPath]
  refine Circle.winding_of_hasFDerivAt_pos hcont h0 hne hdiff.hasFDerivAt hdet _ fun s => ?_
  have hz : f (Complex.exp (2 * π * s * Complex.I)) ≠ 0 := by
    refine hne _ (Complex.exp_ne_zero _) (le_of_eq ?_)
    rw [show (2 * π * s * Complex.I : ℂ) = ((2 * π * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  refine ⟨‖f (Complex.exp (2 * π * s * Complex.I))‖, norm_pos_iff.2 hz, ?_⟩
  have h2 : Circle.unitVector (f (Complex.exp (2 * π * s * Complex.I))) hz =
      (γ.map (windingMap p q h).continuous) s :=
    Circle.unitVector_congr (congrArg (milnorFun p q) (hγ s)).symm hz
      (milnorFun_ne_zero h (γ s).2)
  rw [← h2]
  exact Circle.norm_mul_unitVector _ hz

/-- The `k` times twisted tube is the untwisted tube with its disc coordinate turned by
`e^{ikt}`. -/
theorem tubeFun_eq_tubeFun_zero (p q k : ℤ) (t : ℝ) (w : ℂ) :
    tubeFun p q k (t, w) = tubeFun p q 0 (t, Complex.exp (k * t * Complex.I) * w) := by
  have hb : bend p q k (t, w) = bend p q 0 (t, Complex.exp (k * t * Complex.I) * w) := by
    have hρ : SphereTube.rho (t, Complex.exp (k * t * Complex.I) * w) = SphereTube.rho (t, w) := by
      unfold SphereTube.rho
      have := SphereTube.norm_twist k (t, w)
      unfold SphereTube.twist at this
      simp only at this ⊢
      rw [this]
    unfold bend
    rw [hρ]
    unfold SphereTube.twist
    simp
  unfold tubeFun
  rw [hb]

/-- The boundary torus of the untwisted tube, as a map of the plane into the complement of the
knot: `(u, v) ↦ T (2πu, e^{2πiv})`. -/
def torusPlane (p q : ℤ) (h : Int.gcd p q = 1) (x : ℝ × ℝ) :
    ↥(Set.range (torusKnot p q h 0))ᶜ :=
  ⟨tube p q h 0 0 (2 * π * x.1, Complex.exp (2 * π * x.2 * Complex.I)),
    tube_notMem_range p q h 0 _ (Complex.exp_ne_zero _)⟩

/-- The point of `ℝ⁴` underlying a point of the boundary torus. -/
theorem coe_torusPlane (p q : ℤ) (h : Int.gcd p q = 1) (x : ℝ × ℝ) :
    (((torusPlane p q h x : ↥(Set.range (torusKnot p q h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun p q 0 (2 * π * x.1, Complex.exp (2 * π * x.2 * Complex.I)) := rfl

/-- The map of the plane onto the boundary torus is continuous. -/
theorem continuous_torusPlane (p q : ℤ) (h : Int.gcd p q = 1) :
    Continuous (torusPlane p q h) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact (contDiff_tubeFun p q 0).continuous.comp (by fun_prop)

/-- The map of the plane onto the boundary torus has period one in the first variable. -/
theorem torusPlane_add_one_left (p q : ℤ) (h : Int.gcd p q = 1) (u v : ℝ) :
    torusPlane p q h (u + 1, v) = torusPlane p q h (u, v) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_torusPlane, coe_torusPlane]
  show tubeFun p q 0 (2 * π * (u + 1), _) = tubeFun p q 0 (2 * π * u, _)
  rw [mul_add, mul_one, tubeFun_add_two_pi]

/-- The map of the plane onto the boundary torus has period one in the second variable. -/
theorem torusPlane_add_one_right (p q : ℤ) (h : Int.gcd p q = 1) (u v : ℝ) :
    torusPlane p q h (u, v + 1) = torusPlane p q h (u, v) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_torusPlane, coe_torusPlane]
  have : Complex.exp (2 * π * ((v + 1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * π * (v : ℂ) * Complex.I) := by
    push_cast
    rw [mul_add, add_mul, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]
  show tubeFun p q 0 (2 * π * u, Complex.exp (2 * π * ((v + 1 : ℝ) : ℂ) * Complex.I)) = _
  rw [this]

/-- The parallel of the `k` times twisted tube winds `p q + k` times: it is the parallel of the
untwisted tube, which winds `p q` times, followed `k` times by the meridian. -/
theorem windingHom_parallel (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ)
    {x : ↥(Set.range (torusKnot p q h 0))ᶜ} (γ : Path x x)
    (hγ : ∀ s : I, (((γ s : ↥(Set.range (torusKnot p q h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun p q k (2 * π * s, 1)) :
    windingHom p q h x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (p * q + k) := by
  have hx : torusPlane p q h (0, 0) = x := by
    apply Subtype.ext
    apply Subtype.ext
    have h1 := hγ 0
    rw [γ.source] at h1
    rw [h1, coe_torusPlane, tubeFun_eq_tubeFun_zero p q k]
    simp
  have hγ' : γ = FundamentalGroup.gridLoop (continuous_torusPlane p q h)
      (torusPlane_add_one_left p q h) (torusPlane_add_one_right p q h) hx 1 k := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [hγ s, coe_torusPlane, tubeFun_eq_tubeFun_zero p q k]
    congr 2
    · simp
    · simp only [zero_add, mul_one]
      congr 1
      push_cast
      ring
  rw [hγ', FundamentalGroup.gridLoop_eq_zpow_mul_zpow, map_mul, map_zpow, map_zpow,
    windingHom_parallel_zero p q h _ (fun s => by
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp),
    windingHom_meridian p q h 0 _ (fun s => by
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)]
  rw [zpow_one, ← ofAdd_zsmul, ← ofAdd_add]
  simp

end Knot.TorusKnotTube
