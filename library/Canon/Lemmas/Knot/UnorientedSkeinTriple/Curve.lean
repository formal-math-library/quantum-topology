/-
The closed curves of the model unoriented skein triple of Euclidean 3-space.
-/
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Legs
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Tetrahedron
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The closed curves of the model unoriented skein triple

For a frame `w` of four unit vectors of `ℝ³` whose cyclically consecutive members have inner
product `-1/3`, the closed curve `Knot.tetraCurve w s = Knot.tetraPoint w (cos s) (sin s)` is
smooth, has period `2π` and nowhere vanishing velocity.  For a frame of the four different
vertices of the tetrahedron it is injective modulo the period, and for a frame `(a, b, a, b)` it
runs twice through a simple closed curve.

## Main definitions and results

* `Knot.tetraCurve`: the closed curve.
* `Knot.contDiff_tetraCurve`, `Knot.deriv_tetraCurve_ne_zero`: smoothness and velocity.
* `Knot.cos_sin_eq_of_tetraCurve_eq`, `Knot.cos_sin_eq_or_of_tetraCurve_pair_eq`,
  `Knot.tetraCurve_pair_ne`: injectivity.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

/-- The function `expNegInvGlue` has the derivative `x⁻¹ ^ 2 * expNegInvGlue x` at every real `x`.
-/
theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- A curve that near `s` is `c t • (expNegInvGlue (p t) • a + expNegInvGlue (q t) • b)`, for unit
vectors `a`, `b` with inner product `-1/3`, functions `p`, `q` positive at `s` with the derivatives
`-q s`, `p s` there and `c s ≠ 0`, does not have the derivative `0` at `s`. -/
theorem false_of_hasDerivAt_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = -(1 / 3 : ℝ)) {p q c : ℝ → ℝ} {s : ℝ}
    (hγ : γ =ᶠ[𝓝 s] fun t => c t • (expNegInvGlue (p t) • a + expNegInvGlue (q t) • b))
    (hp : HasDerivAt p (-q s) s) (hq : HasDerivAt q (p s) s) (hps : 0 < p s) (hqs : 0 < q s)
    (hc : c s ≠ 0) (hd : HasDerivAt γ 0 s) : False := by
  have hba : inner ℝ b a = -(1 / 3 : ℝ) := by rw [real_inner_comm, hab]
  have haa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hf₁ : HasDerivAt (fun t => inner ℝ (γ t) (a + (1 / 3 : ℝ) • b)) 0 s := by
    have := hd.inner ℝ (hasDerivAt_const s (a + (1 / 3 : ℝ) • b))
    simpa using this
  have hf₂ : HasDerivAt (fun t => inner ℝ (γ t) (b + (1 / 3 : ℝ) • a)) 0 s := by
    have := hd.inner ℝ (hasDerivAt_const s (b + (1 / 3 : ℝ) • a))
    simpa using this
  have v₁ : ∀ t,
      inner ℝ (c t • (expNegInvGlue (p t) • a + expNegInvGlue (q t) • b)) (a + (1 / 3 : ℝ) • b) =
      c t * (8 / 9) * expNegInvGlue (p t) := fun t => by
    simp only [real_inner_smul_left, inner_add_left, inner_add_right, real_inner_smul_right, haa,
      hbb,
      hab, hba]
    ring
  have v₂ : ∀ t,
      inner ℝ (c t • (expNegInvGlue (p t) • a + expNegInvGlue (q t) • b)) (b + (1 / 3 : ℝ) • a) =
      c t * (8 / 9) * expNegInvGlue (q t) := fun t => by
    simp only [real_inner_smul_left, inner_add_left, inner_add_right, real_inner_smul_right, haa,
      hbb,
      hab, hba]
    ring
  have hF : (fun t => inner ℝ (γ t) (b + (1 / 3 : ℝ) • a) * expNegInvGlue (p t) -
      inner ℝ (γ t) (a + (1 / 3 : ℝ) • b) * expNegInvGlue (q t)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hγ] with t ht
    rw [ht, v₁, v₂]
    ring
  have hgp : HasDerivAt (fun t => expNegInvGlue (p t)) ((p s)⁻¹ ^ 2 * expNegInvGlue (p s) * (-q s))
      s :=
    (hasDerivAt_expNegInvGlue (p s)).comp s hp
  have hgq : HasDerivAt (fun t => expNegInvGlue (q t)) ((q s)⁻¹ ^ 2 * expNegInvGlue (q s) * p s)
      s :=
    (hasDerivAt_expNegInvGlue (q s)).comp s hq
  have h1 := (hf₂.mul hgp).sub (hf₁.mul hgq)
  have h2 : HasDerivAt (fun t => inner ℝ (γ t) (b + (1 / 3 : ℝ) • a) * expNegInvGlue (p t) -
      inner ℝ (γ t) (a + (1 / 3 : ℝ) • b) * expNegInvGlue (q t)) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hF
  have h3 := h1.unique h2
  have hs := hγ.self_of_nhds
  simp only at hs
  rw [hs, v₁, v₂] at h3
  have hgps := expNegInvGlue.pos_of_pos hps
  have hgqs := expNegInvGlue.pos_of_pos hqs
  have key : c s * (8 / 9) * expNegInvGlue (p s) * expNegInvGlue (q s) *
      (q s / p s ^ 2 + p s / q s ^ 2) = 0 := by
    have : c s * (8 / 9) * expNegInvGlue (p s) * expNegInvGlue (q s) *
        (q s / p s ^ 2 + p s / q s ^ 2) =
        -(0 * expNegInvGlue (p s) + c s * (8 / 9) * expNegInvGlue (q s) *
          ((p s)⁻¹ ^ 2 * expNegInvGlue (p s) * (-q s)) -
          (0 * expNegInvGlue (q s) + c s * (8 / 9) * expNegInvGlue (p s) *
            ((q s)⁻¹ ^ 2 * expNegInvGlue (q s) * p s))) := by
      field_simp
      ring
    rw [this, h3, neg_zero]
  have hpos : 0 < q s / p s ^ 2 + p s / q s ^ 2 := by positivity
  have : c s * (8 / 9) * expNegInvGlue (p s) * expNegInvGlue (q s) ≠ 0 := by positivity
  exact (mul_ne_zero this hpos.ne') key

/-! ### The closed curves -/

/-- The closed curve `s ↦ Knot.tetraPoint w (cos s) (sin s)`. -/
def tetraCurve (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  tetraPoint w (Real.cos s) (Real.sin s)

/-- For a frame `w` of unit vectors whose consecutive members have inner product `-1/3` and `(x, y)`
on the unit circle, the vector `Knot.tetraVector w x y` is not zero. -/
theorem tetraVector_ne_zero {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hn : ∀ j, ‖w j‖ = 1)
    (hi : ∀ j, inner ℝ (w j) (w (j + 1)) = -(1 / 3 : ℝ)) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    tetraVector w x y ≠ 0 := by
  have hW := tetraWeight_pos h
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [tetraVector_of_nonneg_of_nonneg w hx hy]
    refine combo_ne_zero (hn 0) (hn 1) (hi 0) ?_
    rwa [tetraWeight_of_nonneg hx hy] at hW
  · rw [tetraVector_of_nonneg_of_nonpos w hx hy]
    refine combo_ne_zero (hn 3) (hn 0) (hi 3) ?_
    rw [tetraWeight, expNegInvGlue.zero_of_nonpos hy,
      expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx)] at hW
    linarith
  · rw [tetraVector_of_nonpos_of_nonneg w hx hy]
    refine combo_ne_zero (hn 1) (hn 2) (hi 1) ?_
    rw [tetraWeight, expNegInvGlue.zero_of_nonpos hx,
      expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hy)] at hW
    linarith
  · rw [tetraVector_of_nonpos_of_nonpos w hx hy]
    refine combo_ne_zero (hn 2) (hn 3) (hi 2) ?_
    rw [tetraWeight, expNegInvGlue.zero_of_nonpos hx, expNegInvGlue.zero_of_nonpos hy] at hW
    linarith

/-- The distance `Knot.tetraRadius` is positive on the unit circle. -/
theorem tetraRadius_pos {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : 0 < tetraRadius x y := by
  rcases le_or_gt (x * y) 0 with hxy | hxy
  · have := div_nonpos_of_nonpos_of_nonneg hxy (tetraDenom_pos h).le
    unfold tetraRadius
    linarith
  · have key : ∀ {u v : ℝ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = 1 → 0 < tetraRadius u v := by
      intro u v hu hv huv
      have h01 : inner ℝ (tetraVertex 0) (tetraVertex 1) = -(1 / 3 : ℝ) :=
        inner_tetraVertex_of_ne (by decide)
      rw [tetraRadius_eq_ballProfile (norm_tetraVertex 0) (norm_tetraVertex 1) h01 hu.le hv.le huv]
      have hG : 0 < expNegInvGlue u + expNegInvGlue v := by
        have := expNegInvGlue.pos_of_pos hu
        have := expNegInvGlue.nonneg v
        linarith
      refine ballProfile_pos (norm_pos_iff.2 (combo_ne_zero (norm_tetraVertex 0)
        (norm_tetraVertex 1) h01 ?_))
      have : expNegInvGlue u / (expNegInvGlue u + expNegInvGlue v) + expNegInvGlue v /
          (expNegInvGlue u + expNegInvGlue v) = 1 := by
        field_simp
      rw [this]
      exact one_pos
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hy : y < 0 := by
        by_contra hy
        have := mul_nonpos_of_nonpos_of_nonneg hx.le (not_lt.1 hy)
        linarith
      rw [← tetraRadius_neg_neg]
      exact key (neg_pos.2 hx) (neg_pos.2 hy) (by simpa using h)
    · rw [hx, zero_mul] at hxy
      exact absurd hxy (lt_irrefl 0)
    · exact key hx (pos_of_mul_pos_right hxy hx.le) h

/-- For a frame `w` of unit vectors whose consecutive members have inner product `-1/3` and `(x, y)`
on the unit circle, the point `Knot.tetraPoint w x y` has norm `Knot.tetraRadius x y`. -/
theorem norm_tetraPoint {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hn : ∀ j, ‖w j‖ = 1)
    (hi : ∀ j, inner ℝ (w j) (w (j + 1)) = -(1 / 3 : ℝ)) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖tetraPoint w x y‖ = tetraRadius x y := by
  rw [tetraPoint, norm_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (tetraVector_ne_zero hn hi h)), mul_one,
    Real.norm_of_nonneg (tetraRadius_pos h).le]

/-- The curve `Knot.tetraCurve w` has period `2π`. -/
theorem tetraCurve_add_two_pi (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    tetraCurve w (s + 2 * Real.pi) = tetraCurve w s := by
  rw [tetraCurve, tetraCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Moving the parameter of the curve `Knot.tetraCurve w` by `π` is the same as moving the index of
the frame `w` by `2`. -/
theorem tetraCurve_add_pi (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    tetraCurve w (s + Real.pi) = tetraCurve (fun j => w (j + 2)) s := by
  rw [tetraCurve, tetraCurve, Real.cos_add_pi, Real.sin_add_pi, tetraPoint, tetraPoint,
    tetraRadius_neg_neg]
  have hV : tetraVector w (-Real.cos s) (-Real.sin s) =
      tetraVector (fun j => w (j + 2)) (Real.cos s) (Real.sin s) := by
    simp only [tetraVector, neg_neg]
    have e0 : (0 : Fin 4) + 2 = 2 := rfl
    have e1 : (1 : Fin 4) + 2 = 3 := rfl
    have e2 : (2 : Fin 4) + 2 = 0 := rfl
    have e3 : (3 : Fin 4) + 2 = 1 := rfl
    rw [e0, e1, e2, e3]
    abel
  rw [hV]

/-- The weight `Knot.tetraWeight (cos s) (sin s)` is a smooth function of `s`. -/
theorem contDiff_tetraWeight :
    ContDiff ℝ ∞ fun s : ℝ => tetraWeight (Real.cos s) (Real.sin s) := by
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  exact (((hg.comp Real.contDiff_cos).add (hg.comp Real.contDiff_sin)).add
    (hg.comp Real.contDiff_cos.neg)).add (hg.comp Real.contDiff_sin.neg)

/-- The denominator `Knot.tetraDenom (cos s) (sin s)` is a smooth function of `s`. -/
theorem contDiff_tetraDenom :
    ContDiff ℝ ∞ fun s : ℝ => tetraDenom (Real.cos s) (Real.sin s) := by
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hW := contDiff_tetraWeight
  have hWne : ∀ s : ℝ, tetraWeight (Real.cos s) (Real.sin s) ≠ 0 := fun s =>
    (tetraWeight_pos (Real.cos_sq_add_sin_sq s)).ne'
  exact ((((((hg.comp Real.contDiff_cos).add (hg.comp Real.contDiff_sin)).sub
    (hg.comp Real.contDiff_cos.neg)).sub (hg.comp Real.contDiff_sin.neg)).div hW hWne).mul
    (Real.contDiff_cos.add Real.contDiff_sin)).add
    ((Real.contDiff_cos.mul Real.contDiff_sin).mul
      (contDiff_const.add (contDiff_const.mul (hW.log hWne))))

/-- The distance `Knot.tetraRadius (cos s) (sin s)` is a smooth function of `s`. -/
theorem contDiff_tetraRadius :
    ContDiff ℝ ∞ fun s : ℝ => tetraRadius (Real.cos s) (Real.sin s) :=
  contDiff_const.sub ((Real.contDiff_cos.mul Real.contDiff_sin).div contDiff_tetraDenom
    fun s => (tetraDenom_pos (Real.cos_sq_add_sin_sq s)).ne')

/-- The vector `Knot.tetraVector w (cos s) (sin s)` is a smooth function of `s`. -/
theorem contDiff_tetraVector (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ fun s : ℝ => tetraVector w (Real.cos s) (Real.sin s) := by
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  exact ((((hg.comp Real.contDiff_cos).smul contDiff_const).add
    ((hg.comp Real.contDiff_sin).smul contDiff_const)).add
    ((hg.comp Real.contDiff_cos.neg).smul contDiff_const)).add
    ((hg.comp Real.contDiff_sin.neg).smul contDiff_const)

/-- The closed curves are smooth. -/
theorem contDiff_tetraCurve {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hn : ∀ j, ‖w j‖ = 1)
    (hi : ∀ j, inner ℝ (w j) (w (j + 1)) = -(1 / 3 : ℝ)) : ContDiff ℝ ∞ (tetraCurve w) := by
  have hV := contDiff_tetraVector w
  have hne : ∀ s : ℝ, tetraVector w (Real.cos s) (Real.sin s) ≠ 0 := fun s =>
    tetraVector_ne_zero hn hi (Real.cos_sq_add_sin_sq s)
  exact contDiff_tetraRadius.smul
    (((hV.norm ℝ hne).inv fun s => norm_ne_zero_iff.2 (hne s)).smul hV)

/-! ### The velocity -/

/-- At a parameter `s` with `cos s * sin s = 0` the function `t ↦ Knot.tetraRadius (cos t) (sin t)`
has the derivative `-((cos s ^ 2 - sin s ^ 2) / Knot.tetraDenom (cos s) (sin s))`. -/
theorem hasDerivAt_tetraRadius_of_mul_eq_zero {s : ℝ} (h : Real.cos s * Real.sin s = 0) :
    HasDerivAt (fun t : ℝ => tetraRadius (Real.cos t) (Real.sin t))
      (-((Real.cos s * Real.cos s - Real.sin s * Real.sin s) /
        tetraDenom (Real.cos s) (Real.sin s))) s := by
  have hD : HasDerivAt (fun t : ℝ => tetraDenom (Real.cos t) (Real.sin t))
      (deriv (fun t : ℝ => tetraDenom (Real.cos t) (Real.sin t)) s) s :=
    (contDiff_tetraDenom.differentiable (by simp) s).hasDerivAt
  have hP : HasDerivAt (fun t : ℝ => Real.cos t * Real.sin t)
      (-Real.sin s * Real.sin s + Real.cos s * Real.cos s) s :=
    (Real.hasDerivAt_cos s).mul (Real.hasDerivAt_sin s)
  have hDpos := tetraDenom_pos (Real.cos_sq_add_sin_sq s)
  have h1 := (hP.div hD hDpos.ne').const_sub 1
  refine h1.congr_deriv ?_
  rw [h]
  field_simp
  ring

/-- For a frame `w` of unit vectors whose consecutive members have inner product `-1/3`, the curve
`Knot.tetraCurve w` does not have the derivative `0` at a parameter `s` with `cos s * sin s = 0`. -/
theorem false_of_hasDerivAt_zero_of_mul_eq_zero {w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hn : ∀ j, ‖w j‖ = 1) (hi : ∀ j, inner ℝ (w j) (w (j + 1)) = -(1 / 3 : ℝ)) {s : ℝ}
    (h : Real.cos s * Real.sin s = 0) (hd : HasDerivAt (tetraCurve w) 0 s) : False := by
  have h2 : HasDerivAt (fun t : ℝ => tetraRadius (Real.cos t) (Real.sin t) ^ 2) _ s :=
    (hasDerivAt_tetraRadius_of_mul_eq_zero h).pow 2
  have h3 : HasDerivAt (fun t => inner ℝ (tetraCurve w t) (tetraCurve w t)) 0 s := by
    simpa using hd.inner ℝ hd
  have heq : (fun t : ℝ => tetraRadius (Real.cos t) (Real.sin t) ^ 2) =
      fun t => inner ℝ (tetraCurve w t) (tetraCurve w t) := by
    funext t
    rw [real_inner_self_eq_norm_sq, tetraCurve, norm_tetraPoint hn hi (Real.cos_sq_add_sin_sq t)]
  rw [heq] at h2
  have h4 := h2.unique h3
  rw [tetraRadius_eq_one h] at h4
  have hDpos := tetraDenom_pos (Real.cos_sq_add_sin_sq s)
  have h5 : Real.cos s * Real.cos s - Real.sin s * Real.sin s = 0 := by
    have h6 : (Real.cos s * Real.cos s - Real.sin s * Real.sin s) /
        tetraDenom (Real.cos s) (Real.sin s) = 0 := by
      simpa using h4
    rcases div_eq_zero_iff.1 h6 with h7 | h7
    · exact h7
    · exact absurd h7 hDpos.ne'
  have hcirc := Real.cos_sq_add_sin_sq s
  rcases mul_eq_zero.1 h with hc | hs
  · rw [hc] at h5 hcirc
    nlinarith
  · rw [hs] at h5 hcirc
    nlinarith

/-- **The closed curves have nowhere vanishing velocity.** -/
theorem deriv_tetraCurve_ne_zero {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hn : ∀ j, ‖w j‖ = 1)
    (hi : ∀ j, inner ℝ (w j) (w (j + 1)) = -(1 / 3 : ℝ)) (s : ℝ) : deriv (tetraCurve w) s ≠ 0 := by
  intro h0
  have hd : HasDerivAt (tetraCurve w) 0 s := by
    rw [← h0]
    exact ((contDiff_tetraCurve hn hi).differentiable (by simp) s).hasDerivAt
  have hcirc := Real.cos_sq_add_sin_sq s
  have hc : tetraRadius (Real.cos s) (Real.sin s) *
      ‖tetraVector w (Real.cos s) (Real.sin s)‖⁻¹ ≠ 0 :=
    mul_ne_zero (tetraRadius_pos hcirc).ne'
      (inv_ne_zero (norm_ne_zero_iff.2 (tetraVector_ne_zero hn hi hcirc)))
  have hcos : ContinuousAt Real.cos s := Real.continuous_cos.continuousAt
  have hsin : ContinuousAt Real.sin s := Real.continuous_sin.continuousAt
  rcases lt_trichotomy (Real.cos s) 0 with hx | hx | hx <;>
    rcases lt_trichotomy (Real.sin s) 0 with hy | hy | hy
  · refine false_of_hasDerivAt_zero (hn 2) (hn 3) (hi 2) (p := fun t => -Real.cos t)
      (q := fun t => -Real.sin t) (c := fun t => tetraRadius (Real.cos t) (Real.sin t) *
        ‖tetraVector w (Real.cos t) (Real.sin t)‖⁻¹) ?_ ?_ ?_ (neg_pos.2 hx) (neg_pos.2 hy) hc hd
    · filter_upwards [hcos.eventually (gt_mem_nhds hx), hsin.eventually (gt_mem_nhds hy)]
        with t h1 h2
      rw [tetraCurve, tetraPoint, tetraVector_of_nonpos_of_nonpos w h1.le h2.le, smul_smul]
    · exact (Real.hasDerivAt_cos s).neg.congr_deriv (by simp)
    · exact (Real.hasDerivAt_sin s).neg
  · exact false_of_hasDerivAt_zero_of_mul_eq_zero hn hi (by rw [hy, mul_zero]) hd
  · refine false_of_hasDerivAt_zero (hn 1) (hn 2) (hi 1) (p := fun t => Real.sin t)
      (q := fun t => -Real.cos t) (c := fun t => tetraRadius (Real.cos t) (Real.sin t) *
        ‖tetraVector w (Real.cos t) (Real.sin t)‖⁻¹) ?_ ?_ ?_ hy (neg_pos.2 hx) hc hd
    · filter_upwards [hcos.eventually (gt_mem_nhds hx), hsin.eventually (lt_mem_nhds hy)]
        with t h1 h2
      rw [tetraCurve, tetraPoint, tetraVector_of_nonpos_of_nonneg w h1.le h2.le, smul_smul]
    · exact (Real.hasDerivAt_sin s).congr_deriv (by simp)
    · exact (Real.hasDerivAt_cos s).neg.congr_deriv (by simp)
  · exact false_of_hasDerivAt_zero_of_mul_eq_zero hn hi (by rw [hx, zero_mul]) hd
  · exact false_of_hasDerivAt_zero_of_mul_eq_zero hn hi (by rw [hx, zero_mul]) hd
  · exact false_of_hasDerivAt_zero_of_mul_eq_zero hn hi (by rw [hx, zero_mul]) hd
  · refine false_of_hasDerivAt_zero (hn 3) (hn 0) (hi 3) (p := fun t => -Real.sin t)
      (q := fun t => Real.cos t) (c := fun t => tetraRadius (Real.cos t) (Real.sin t) *
        ‖tetraVector w (Real.cos t) (Real.sin t)‖⁻¹) ?_ ?_ ?_ (neg_pos.2 hy) hx hc hd
    · filter_upwards [hcos.eventually (lt_mem_nhds hx), hsin.eventually (gt_mem_nhds hy)]
        with t h1 h2
      rw [tetraCurve, tetraPoint, tetraVector_of_nonneg_of_nonpos w h1.le h2.le, smul_smul]
    · exact (Real.hasDerivAt_sin s).neg
    · exact (Real.hasDerivAt_cos s).congr_deriv (by simp)
  · exact false_of_hasDerivAt_zero_of_mul_eq_zero hn hi (by rw [hy, mul_zero]) hd
  · refine false_of_hasDerivAt_zero (hn 0) (hn 1) (hi 0) (p := fun t => Real.cos t)
      (q := fun t => Real.sin t) (c := fun t => tetraRadius (Real.cos t) (Real.sin t) *
        ‖tetraVector w (Real.cos t) (Real.sin t)‖⁻¹) ?_ ?_ ?_ hx hy hc hd
    · filter_upwards [hcos.eventually (lt_mem_nhds hx), hsin.eventually (lt_mem_nhds hy)]
        with t h1 h2
      rw [tetraCurve, tetraPoint, tetraVector_of_nonneg_of_nonneg w h1.le h2.le, smul_smul]
    · exact Real.hasDerivAt_cos s
    · exact Real.hasDerivAt_sin s

/-! ### Injectivity -/

/-- The function `expNegInvGlue` is positive exactly at the positive reals. -/
theorem expNegInvGlue_pos_iff {x : ℝ} : 0 < expNegInvGlue x ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    rw [expNegInvGlue.zero_of_nonpos (not_lt.1 hx)] at h
    exact lt_irrefl 0 h
  · exact expNegInvGlue.pos_of_pos

/-- The values of `expNegInvGlue` at `x` and at `-x` add up to its value at `|x|`. -/
theorem expNegInvGlue_add_neg (x : ℝ) :
    expNegInvGlue x + expNegInvGlue (-x) = expNegInvGlue |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h), add_zero]
  · rw [abs_of_nonpos h, expNegInvGlue.zero_of_nonpos h, zero_add]

/-- Two pairs of positive reals with the same sum of squares are equal when the values of
`expNegInvGlue` at the first pair are one positive multiple of its values at the second pair. -/
theorem eq_of_expNegInvGlue_eq_mul {u v u' v' lam : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : 0 < u')
    (hv' : 0 < v') (hlam : 0 < lam) (hsq : u ^ 2 + v ^ 2 = u' ^ 2 + v' ^ 2)
    (h1 : expNegInvGlue u = lam * expNegInvGlue u')
    (h2 : expNegInvGlue v = lam * expNegInvGlue v') : u = u' ∧ v = v' := by
  have e1 : -u⁻¹ = Real.log lam + -u'⁻¹ := by
    rw [← log_expNegInvGlue hu, ← log_expNegInvGlue hu',
      ← Real.log_mul hlam.ne' (expNegInvGlue.pos_of_pos hu').ne', h1]
  have e2 : -v⁻¹ = Real.log lam + -v'⁻¹ := by
    rw [← log_expNegInvGlue hv, ← log_expNegInvGlue hv',
      ← Real.log_mul hlam.ne' (expNegInvGlue.pos_of_pos hv').ne', h2]
  have huu : u = u' := by
    rcases lt_trichotomy u u' with h | h | h
    · exfalso
      have i1 : u'⁻¹ < u⁻¹ := (inv_lt_inv₀ hu' hu).2 h
      have i2 : v'⁻¹ < v⁻¹ := by linarith
      have i3 : v < v' := (inv_lt_inv₀ hv' hv).1 i2
      nlinarith
    · exact h
    · exfalso
      have i1 : u⁻¹ < u'⁻¹ := (inv_lt_inv₀ hu hu').2 h
      have i2 : v⁻¹ < v'⁻¹ := by linarith
      have i3 : v' < v := (inv_lt_inv₀ hv hv').1 i2
      nlinarith
  subst huu
  refine ⟨rfl, ?_⟩
  have : v ^ 2 = v' ^ 2 := by linarith
  exact le_antisymm (by nlinarith) (by nlinarith)

/-- Two points of the unit circle with non-negative coordinates are equal when the values of
`expNegInvGlue` at the coordinates of the first are one positive multiple of its values at the
coordinates of the second. -/
theorem eq_of_expNegInvGlue_eq_mul_of_nonneg {u v u' v' lam : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (hlam : 0 < lam) (h : u ^ 2 + v ^ 2 = 1)
    (h' : u' ^ 2 + v' ^ 2 = 1) (h1 : expNegInvGlue u = lam * expNegInvGlue u')
      (h2 : expNegInvGlue v = lam * expNegInvGlue v') :
    u = u' ∧ v = v' := by
  have pu : 0 < u ↔ 0 < u' := by
    rw [← expNegInvGlue_pos_iff, h1, ← expNegInvGlue_pos_iff (x := u')]
    exact mul_pos_iff_of_pos_left hlam
  have pv : 0 < v ↔ 0 < v' := by
    rw [← expNegInvGlue_pos_iff, h2, ← expNegInvGlue_pos_iff (x := v')]
    exact mul_pos_iff_of_pos_left hlam
  rcases hu.eq_or_lt with rfl | hu0
  · have hu'0 : u' = 0 := le_antisymm (not_lt.1 fun hh => lt_irrefl _ (pu.2 hh)) hu'
    subst hu'0
    exact ⟨rfl, le_antisymm (by nlinarith) (by nlinarith)⟩
  rcases hv.eq_or_lt with rfl | hv0
  · have hv'0 : v' = 0 := le_antisymm (not_lt.1 fun hh => lt_irrefl _ (pv.2 hh)) hv'
    subst hv'0
    exact ⟨le_antisymm (by nlinarith) (by nlinarith), rfl⟩
  exact eq_of_expNegInvGlue_eq_mul hu0 hv0 (pu.1 hu0) (pv.1 hv0) hlam (by rw [h, h']) h1 h2

/-- Two reals with the same absolute value, of which one is positive exactly when the other is, are
equal. -/
theorem eq_of_abs_eq_of_pos_iff {x x' : ℝ} (h : |x| = |x'|) (hp : 0 < x ↔ 0 < x') : x = x' := by
  rcases abs_eq_abs.1 h with h1 | h1
  · exact h1
  · rcases lt_trichotomy x' 0 with h2 | h2 | h2
    · have h3 : 0 < x := by linarith
      linarith [hp.1 h3]
    · linarith
    · linarith [hp.2 h2]

/-- Two points `(x, y)`, `(x', y')` of the unit circle are equal when the values of `expNegInvGlue`
at `x`, `y`, `-x`, `-y` are one positive multiple of its values at `x'`, `y'`, `-x'`, `-y'`. -/
theorem circle_eq_of_expNegInvGlue_eq_mul {x y x' y' lam : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (h' : x' ^ 2 + y' ^ 2 = 1) (hlam : 0 < lam) (h1 : expNegInvGlue x = lam * expNegInvGlue x')
    (h2 : expNegInvGlue y = lam * expNegInvGlue y')
    (h3 : expNegInvGlue (-x) = lam * expNegInvGlue (-x'))
    (h4 : expNegInvGlue (-y) = lam * expNegInvGlue (-y')) : x = x' ∧ y = y' := by
  have a1 : expNegInvGlue |x| = lam * expNegInvGlue |x'| := by
    rw [← expNegInvGlue_add_neg, ← expNegInvGlue_add_neg, h1, h3]
    ring
  have a2 : expNegInvGlue |y| = lam * expNegInvGlue |y'| := by
    rw [← expNegInvGlue_add_neg, ← expNegInvGlue_add_neg, h2, h4]
    ring
  obtain ⟨ex, ey⟩ := eq_of_expNegInvGlue_eq_mul_of_nonneg (abs_nonneg x) (abs_nonneg y)
    (abs_nonneg x') (abs_nonneg y') hlam (by rw [sq_abs, sq_abs]; exact h)
    (by rw [sq_abs, sq_abs]; exact h') a1 a2
  have px : 0 < x ↔ 0 < x' := by
    rw [← expNegInvGlue_pos_iff, h1, ← expNegInvGlue_pos_iff (x := x')]
    exact mul_pos_iff_of_pos_left hlam
  have py : 0 < y ↔ 0 < y' := by
    rw [← expNegInvGlue_pos_iff, h2, ← expNegInvGlue_pos_iff (x := y')]
    exact mul_pos_iff_of_pos_left hlam
  exact ⟨eq_of_abs_eq_of_pos_iff ex px, eq_of_abs_eq_of_pos_iff ey py⟩

/-- Two points `(x, y)`, `(x', y')` of the unit circle are equal when the values of `expNegInvGlue`
at `x`, `y`, `-x`, `-y`, minus one positive multiple of its values at `x'`, `y'`, `-x'`, `-y'`, are
all the same number. -/
theorem circle_eq_of_expNegInvGlue_sub_eq {x y x' y' lam κ : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (h' : x' ^ 2 + y' ^ 2 = 1) (hlam : 0 < lam) (h1 : expNegInvGlue x - lam * expNegInvGlue x' = κ)
    (h2 : expNegInvGlue y - lam * expNegInvGlue y' = κ)
    (h3 : expNegInvGlue (-x) - lam * expNegInvGlue (-x') = κ)
    (h4 : expNegInvGlue (-y) - lam * expNegInvGlue (-y') = κ) : x = x' ∧ y = y' := by
  have hκ1 : κ ≤ 0 := by
    rcases le_total x 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx] at h1
      have := mul_nonneg hlam.le (expNegInvGlue.nonneg x')
      linarith
    · rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx)] at h3
      have := mul_nonneg hlam.le (expNegInvGlue.nonneg (-x'))
      linarith
  have hκ2 : 0 ≤ κ := by
    rcases le_total x' 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx] at h1
      have := expNegInvGlue.nonneg x
      linarith
    · rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx)] at h3
      have := expNegInvGlue.nonneg (-x)
      linarith
  have hκ : κ = 0 := le_antisymm hκ1 hκ2
  subst hκ
  exact circle_eq_of_expNegInvGlue_eq_mul h h' hlam (by linarith) (by linarith) (by linarith)
    (by linarith)

/-- Two equal points of the closed curves are at the same distance from the origin, and their
vectors are positive multiples of each other. -/
theorem exists_tetraVector_eq_smul {w w' : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hn : ∀ j, ‖w j‖ = 1)
    (hi : ∀ j, inner ℝ (w j) (w (j + 1)) = -(1 / 3 : ℝ)) (hn' : ∀ j, ‖w' j‖ = 1)
    (hi' : ∀ j, inner ℝ (w' j) (w' (j + 1)) = -(1 / 3 : ℝ)) {x y x' y' : ℝ}
    (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1)
    (he : tetraPoint w x y = tetraPoint w' x' y') :
    tetraRadius x y = tetraRadius x' y' ∧
      ∃ lam : ℝ, 0 < lam ∧ tetraVector w x y = lam • tetraVector w' x' y' := by
  have hr : tetraRadius x y = tetraRadius x' y' := by
    rw [← norm_tetraPoint hn hi h, ← norm_tetraPoint hn' hi' h', he]
  refine ⟨hr, ?_⟩
  have hV := tetraVector_ne_zero hn hi h
  have hV' := tetraVector_ne_zero hn' hi' h'
  rw [tetraPoint, tetraPoint, hr] at he
  have hu := smul_right_injective (EuclideanSpace ℝ (Fin 3)) (tetraRadius_pos h').ne' he
  refine ⟨‖tetraVector w x y‖ * ‖tetraVector w' x' y'‖⁻¹, by positivity, ?_⟩
  calc tetraVector w x y
      = ‖tetraVector w x y‖ • (‖tetraVector w x y‖⁻¹ • tetraVector w x y) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hV), one_smul]
    _ = ‖tetraVector w x y‖ • (‖tetraVector w' x' y'‖⁻¹ • tetraVector w' x' y') := by rw [hu]
    _ = (‖tetraVector w x y‖ * ‖tetraVector w' x' y'‖⁻¹) • tetraVector w' x' y' := by
        rw [smul_smul]

/-- The only linear relation between the four vertices of the tetrahedron is that their sum
vanishes. -/
theorem eq_of_sum_smul_tetraVertex_eq_zero {c : Fin 4 → ℝ} (h : ∑ k, c k • tetraVertex k = 0)
    (j k : Fin 4) : c j = c k := by
  have hin : ∀ i l : Fin 4,
      inner ℝ (tetraVertex i) (tetraVertex l) = if i = l then (1 : ℝ) else -(1 / 3) := by
    intro i l
    split_ifs with hil
    · subst hil
      rw [real_inner_self_eq_norm_sq, norm_tetraVertex, one_pow]
    · exact inner_tetraVertex_of_ne hil
  have key : ∀ i : Fin 4, 4 / 3 * c i = 1 / 3 * ∑ l, c l := by
    intro i
    have h1 := congrArg (fun v => inner ℝ (tetraVertex i) v) h
    simp only [inner_sum, real_inner_smul_right, inner_zero_right, hin] at h1
    have h2 : ∀ l, c l * (if i = l then (1 : ℝ) else -(1 / 3)) =
        4 / 3 * (if i = l then c l else 0) - 1 / 3 * c l := by
      intro l
      split_ifs <;> ring
    simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at h1
    linarith
  have h3 := key j
  have h4 := key k
  linarith

/-- The frame of four vertices of the tetrahedron with the indices `τ 0`, `τ 1`, `τ 2`, `τ 3`. -/
def tetraFrame (τ : Fin 4 → Fin 4) (j : Fin 4) : EuclideanSpace ℝ (Fin 3) := tetraVertex (τ j)

/-- The vectors of a frame `Knot.tetraFrame τ` have norm `1`. -/
theorem norm_tetraFrame (τ : Fin 4 → Fin 4) (j : Fin 4) : ‖tetraFrame τ j‖ = 1 :=
  norm_tetraVertex _

/-- Consecutive vectors of a frame `Knot.tetraFrame τ` with `τ j ≠ τ (j + 1)` for every `j` have
inner product `-1/3`. -/
theorem inner_tetraFrame {τ : Fin 4 → Fin 4} (hτ : ∀ j, τ j ≠ τ (j + 1)) (j : Fin 4) :
    inner ℝ (tetraFrame τ j) (tetraFrame τ (j + 1)) = -(1 / 3 : ℝ) :=
  inner_tetraVertex_of_ne (hτ j)

/-- **A closed curve through the four vertices is injective modulo the period.** -/
theorem cos_sin_eq_of_tetraCurve_eq {τ : Fin 4 → Fin 4} (hτ : Function.Injective τ) {s t : ℝ}
    (he : tetraCurve (tetraFrame τ) s = tetraCurve (tetraFrame τ) t) :
    Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t := by
  have hadj : ∀ j, τ j ≠ τ (j + 1) := fun j hj =>
    absurd (hτ hj) ((by decide : ∀ j : Fin 4, j ≠ j + 1) j)
  obtain ⟨-, lam, hlam, hV⟩ :=
      exists_tetraVector_eq_smul (norm_tetraFrame τ) (inner_tetraFrame hadj)
    (norm_tetraFrame τ) (inner_tetraFrame hadj) (Real.cos_sq_add_sin_sq s)
    (Real.cos_sq_add_sin_sq t) he
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  let d : Fin 4 → ℝ :=
    ![expNegInvGlue (Real.cos s) - lam * expNegInvGlue (Real.cos t), expNegInvGlue (Real.sin s) -
    lam * expNegInvGlue (Real.sin t),
    expNegInvGlue (-Real.cos s) - lam * expNegInvGlue (-Real.cos t), expNegInvGlue (-Real.sin s) -
      lam * expNegInvGlue (-Real.sin t)]
  have hsum : ∑ j, d j • tetraVertex (τ j) = 0 := by
    have : ∑ j, d j • tetraVertex (τ j) =
        tetraVector (tetraFrame τ) (Real.cos s) (Real.sin s) -
          lam • tetraVector (tetraFrame τ) (Real.cos t) (Real.sin t) := by
      rw [Fin.sum_univ_four]
      show (expNegInvGlue (Real.cos s) - lam * expNegInvGlue (Real.cos t)) • tetraVertex (τ 0) +
        (expNegInvGlue (Real.sin s) - lam * expNegInvGlue (Real.sin t)) • tetraVertex (τ 1) +
        (expNegInvGlue (-Real.cos s) - lam * expNegInvGlue (-Real.cos t)) • tetraVertex (τ 2) +
        (expNegInvGlue (-Real.sin s) - lam * expNegInvGlue (-Real.sin t)) • tetraVertex (τ 3) = _
      simp only [tetraVector, tetraFrame]
      module
    rw [this, hV, sub_self]
  have hsum' : ∑ k, d (e.symm k) • tetraVertex k = 0 := by
    rw [← hsum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Equiv.symm_apply_apply]
    rfl
  have hd : ∀ j k, d j = d k := fun j k => by
    have := eq_of_sum_smul_tetraVertex_eq_zero hsum' (e j) (e k)
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  exact circle_eq_of_expNegInvGlue_sub_eq (κ := d 0) (Real.cos_sq_add_sin_sq s)
    (Real.cos_sq_add_sin_sq t) hlam rfl (hd 1 0) (hd 2 0) (hd 3 0)

/-- For a frame `(a, b, a, b)` the vector `Knot.tetraVector` at `(x, y)` is `expNegInvGlue |x| • a +
expNegInvGlue |y| • b`. -/
theorem tetraVector_pair (a b : EuclideanSpace ℝ (Fin 3)) (x y : ℝ) :
    tetraVector ![a, b, a, b] x y = expNegInvGlue |x| • a + expNegInvGlue |y| • b := by
  rw [← expNegInvGlue_add_neg, ← expNegInvGlue_add_neg]
  show expNegInvGlue x • a + expNegInvGlue y • b + expNegInvGlue (-x) • a + expNegInvGlue (-y) • b =
      _
  module

/-- The vectors of a frame `(a, b, a, b)` of unit vectors have norm `1`. -/
theorem norm_pair {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (j : Fin 4) :
    ‖![a, b, a, b] j‖ = 1 := by
  fin_cases j
  · exact ha
  · exact hb
  · exact ha
  · exact hb

/-- Consecutive vectors of a frame `(a, b, a, b)` have inner product `-1/3` when `a` and `b` have.
-/
theorem inner_pair {a b : EuclideanSpace ℝ (Fin 3)} (hab : inner ℝ a b = -(1 / 3 : ℝ)) (j : Fin 4) :
    inner ℝ (![a, b, a, b] j) (![a, b, a, b] (j + 1)) = -(1 / 3 : ℝ) := by
  have hba : inner ℝ b a = -(1 / 3 : ℝ) := by rw [real_inner_comm, hab]
  fin_cases j
  · exact hab
  · exact hba
  · exact hab
  · exact hba

/-- If two points `(x, y)`, `(x', y')` of the unit circle have the same `Knot.tetraRadius` and `x' *
y' = -(x * y)`, then `x * y = 0`. -/
theorem mul_eq_zero_of_tetraRadius_eq {x y x' y' : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (h' : x' ^ 2 + y' ^ 2 = 1) (hr : tetraRadius x y = tetraRadius x' y')
    (hp : x' * y' = -(x * y)) : x * y = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := one_lt_tetraRadius h hlt
    have h2 := tetraRadius_lt_one h' (by rw [hp]; linarith)
    linarith
  · have h1 := tetraRadius_lt_one h hgt
    have h2 := one_lt_tetraRadius h' (by rw [hp]; linarith)
    linarith

/-- Two unit vectors with inner product `-1/3` are linearly independent. -/
theorem eq_zero_of_combo_eq_zero {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) {α β : ℝ} (h : α • a + β • b = 0) : α = 0 ∧ β = 0 := by
  have hz := norm_sq_combo ha hb hab α β
  rw [h, norm_zero] at hz
  have hα : α ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (α - β), sq_nonneg (α + β), sq_nonneg β]) (sq_nonneg _)
  have hβ : β ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (α - β), sq_nonneg (α + β), sq_nonneg α]) (sq_nonneg _)
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 hα, (pow_eq_zero_iff two_ne_zero).1 hβ⟩

/-- **A closed curve through two vertices runs through each of its points twice in a period.** -/
theorem cos_sin_eq_or_of_tetraCurve_pair_eq {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : inner ℝ a b = -(1 / 3 : ℝ)) {s t : ℝ}
    (he : tetraCurve ![a, b, a, b] s = tetraCurve ![a, b, a, b] t) :
    (Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t) ∨
      (Real.cos s = -Real.cos t ∧ Real.sin s = -Real.sin t) := by
  have hs := Real.cos_sq_add_sin_sq s
  have ht := Real.cos_sq_add_sin_sq t
  obtain ⟨hr, lam, hlam, hV⟩ := exists_tetraVector_eq_smul (norm_pair ha hb) (inner_pair hab)
    (norm_pair ha hb) (inner_pair hab) hs ht he
  rw [tetraVector_pair, tetraVector_pair] at hV
  have h0 : (expNegInvGlue |Real.cos s| - lam * expNegInvGlue |Real.cos t|) • a +
      (expNegInvGlue |Real.sin s| - lam * expNegInvGlue |Real.sin t|) • b = 0 := by
    have : (expNegInvGlue |Real.cos s| - lam * expNegInvGlue |Real.cos t|) • a +
        (expNegInvGlue |Real.sin s| - lam * expNegInvGlue |Real.sin t|) • b =
        (expNegInvGlue |Real.cos s| • a + expNegInvGlue |Real.sin s| • b) -
          lam • (expNegInvGlue |Real.cos t| • a + expNegInvGlue |Real.sin t| • b) := by module
    rw [this, hV, sub_self]
  obtain ⟨hα, hβ⟩ := eq_zero_of_combo_eq_zero ha hb hab h0
  obtain ⟨ex, ey⟩ := eq_of_expNegInvGlue_eq_mul_of_nonneg (abs_nonneg (Real.cos s))
    (abs_nonneg (Real.sin s)) (abs_nonneg (Real.cos t)) (abs_nonneg (Real.sin t)) hlam
    (by rw [sq_abs, sq_abs]; exact hs) (by rw [sq_abs, sq_abs]; exact ht) (by linarith)
    (by linarith)
  rcases abs_eq_abs.1 ex with hx | hx <;> rcases abs_eq_abs.1 ey with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · have hp := mul_eq_zero_of_tetraRadius_eq ht hs hr.symm (by rw [hx, hy]; ring)
    rcases mul_eq_zero.1 hp with h1 | h1
    · refine Or.inr ⟨?_, hy⟩
      rw [hx, h1, neg_zero]
    · refine Or.inl ⟨hx, ?_⟩
      rw [hy, h1, neg_zero]
  · have hp := mul_eq_zero_of_tetraRadius_eq ht hs hr.symm (by rw [hx, hy]; ring)
    rcases mul_eq_zero.1 hp with h1 | h1
    · refine Or.inl ⟨?_, hy⟩
      rw [hx, h1, neg_zero]
    · refine Or.inr ⟨hx, ?_⟩
      rw [hy, h1, neg_zero]
  · exact Or.inr ⟨hx, hy⟩

/-- The closed curve through the vertices `0`, `1` and the closed curve through the vertices
`2`, `3` are disjoint. -/
theorem tetraCurve_pair_ne (s t : ℝ) :
    tetraCurve ![tetraVertex 0, tetraVertex 1, tetraVertex 0, tetraVertex 1] s ≠
      tetraCurve ![tetraVertex 2, tetraVertex 3, tetraVertex 2, tetraVertex 3] t := by
  intro he
  have h01 : inner ℝ (tetraVertex 0) (tetraVertex 1) = -(1 / 3 : ℝ) :=
    inner_tetraVertex_of_ne (by decide)
  have h23 : inner ℝ (tetraVertex 2) (tetraVertex 3) = -(1 / 3 : ℝ) :=
    inner_tetraVertex_of_ne (by decide)
  have hs := Real.cos_sq_add_sin_sq s
  obtain ⟨-, lam, hlam, hV⟩ := exists_tetraVector_eq_smul
    (norm_pair (norm_tetraVertex 0) (norm_tetraVertex 1)) (inner_pair h01)
    (norm_pair (norm_tetraVertex 2) (norm_tetraVertex 3)) (inner_pair h23) hs
    (Real.cos_sq_add_sin_sq t) he
  rw [tetraVector_pair, tetraVector_pair] at hV
  let c : Fin 4 → ℝ :=
    ![expNegInvGlue |Real.cos s|, expNegInvGlue |Real.sin s|, -(lam * expNegInvGlue |Real.cos t|),
    -(lam * expNegInvGlue |Real.sin t|)]
  have hsum : ∑ k, c k • tetraVertex k = 0 := by
    have : ∑ k, c k • tetraVertex k =
        (expNegInvGlue |Real.cos s| • tetraVertex 0 + expNegInvGlue |Real.sin s| • tetraVertex 1) -
          lam • (expNegInvGlue |Real.cos t| • tetraVertex 2 + expNegInvGlue |Real.sin t| •
            tetraVertex 3) := by
      rw [Fin.sum_univ_four]
      show expNegInvGlue |Real.cos s| • tetraVertex 0 + expNegInvGlue |Real.sin s| • tetraVertex 1 +
        (-(lam * expNegInvGlue |Real.cos t|)) • tetraVertex 2 +
          (-(lam * expNegInvGlue |Real.sin t|)) • tetraVertex 3 = _
      module
    rw [this, hV, sub_self]
  have h02 : expNegInvGlue |Real.cos s| = -(lam * expNegInvGlue |Real.cos t|) :=
      eq_of_sum_smul_tetraVertex_eq_zero hsum 0 2
  have h13 : expNegInvGlue |Real.sin s| = -(lam * expNegInvGlue |Real.sin t|) :=
      eq_of_sum_smul_tetraVertex_eq_zero hsum 1 3
  have hc : expNegInvGlue |Real.cos s| = 0 := by
    have := mul_nonneg hlam.le (expNegInvGlue.nonneg |Real.cos t|)
    have := expNegInvGlue.nonneg |Real.cos s|
    linarith
  have hsn : expNegInvGlue |Real.sin s| = 0 := by
    have := mul_nonneg hlam.le (expNegInvGlue.nonneg |Real.sin t|)
    have := expNegInvGlue.nonneg |Real.sin s|
    linarith
  rw [expNegInvGlue.zero_iff_nonpos] at hc hsn
  have hc0 : Real.cos s = 0 := abs_eq_zero.1 (le_antisymm hc (abs_nonneg _))
  have hs0 : Real.sin s = 0 := abs_eq_zero.1 (le_antisymm hsn (abs_nonneg _))
  rw [hc0, hs0] at hs
  norm_num at hs

end Knot
