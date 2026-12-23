/-
Maps of the plane into `M × ℝ` that fail to be concordances, and a pair of knots that are not
concordant.
-/
import Canon.Lemmas.Knot.AnnulusWinding
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.Knot.Curl
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Annuli with a defect, and the core circle of a solid torus

Three examples around the definition of concordance, stated for plain maps so that they do not
depend on it.

## An immersed annulus with a double point

The closed curves `t ↦ (cos t, sin 2t, h sin t)` are the curl for `h = 1`, its mirror image for
`h = -1`, and a figure eight with a double point for `h = 0`.  Letting `h` run from `1` to `-1`
gives a map of the plane into `ℝ³ × ℝ` that has every property of a concordance from the curl to
its mirror image except that it is not injective: the strand of the curl passes through itself.

* `Knot.Annulus.crossing`: the map `(t, u) ↦ ((cos t, sin 2t, h u sin t), u)`, where `h` is `1`
  up to `u = 1/3`, `-1` from `u = 2/3` on and `0` at `u = 1/2`.
* `Knot.Annulus.contMDiff_crossing`, `Knot.Annulus.crossing_periodic`,
  `Knot.Annulus.crossing_of_le`, `Knot.Annulus.crossing_of_ge`,
  `Knot.Annulus.injective_mfderiv_crossing`: it is smooth, periodic, a product near both ends and
  an immersion.
* `Knot.Annulus.crossing_double_point`: it takes the same value at `(π/2, 1/2)` and
  `(3π/2, 1/2)`.

## A pinched annulus

For a knot `K` the map `(t, u) ↦ (K (t - c u sin t), u)`, where the coefficient `c` vanishes near
the two ends and is `1` at `u = 1/2`, is injective modulo the period, but its differential is not
injective at the point `(0, 1/2)`: there the reparametrization `t ↦ t - sin t` of the circle has
vanishing derivative.

* `Knot.Annulus.pinch K`: the map `(t, u) ↦ (K (t - pinchCoeff u * sin t), u)`.
* `Knot.Annulus.pinch_injective`: it is injective modulo the period.
* `Knot.Annulus.not_injective_mfderiv_pinch`: its differential at `(0, 1/2)` is not injective.

## The core circle of an open solid torus

The complement of the `z`-axis in `ℝ³` is an open solid torus, and the unit circle of the plane
`z = 0` is a core circle of it.  The winding number around the axis shows that no continuous map
of the cylinder into the solid torus times the line joins the core circle to the same circle run
backwards.

* `Knot.axisCompl`: the complement of the `z`-axis in `ℝ³`, as an open subset.
* `Knot.coreCircle`: the circle `t ↦ (cos t, sin t, 0)` as a knot in `Knot.axisCompl`.
* `Knot.not_exists_annulus_coreCircle_reverse`: no continuous map `ℝ × ℝ → axisCompl × ℝ` of
  period `2π` in the first variable is the core circle at `u = 0` and the reversed core circle at
  `u = 1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### An immersed annulus with a double point -/

/-- The curl and the unknot pass through different points at the parameter `π / 2`. -/
theorem curl_apply_ne_unknot_apply : curl 0 (Real.pi / 2) ≠ unknot 0 (Real.pi / 2) := by
  intro h
  have h1 : curl 0 (Real.pi / 2) 2 = unknot 0 (Real.pi / 2) 2 := by rw [h]
  have h2 : curl 0 (Real.pi / 2) 2 = 1 := by
    rw [curl_apply]
    simp [curlCurve]
  have h3 : unknot 0 (Real.pi / 2) 2 = 0 := by
    simp [unknot, unknotCurve]
  rw [h2, h3] at h1
  exact one_ne_zero h1

namespace Annulus

/-- The coefficient of the crossing family: a smooth function of `u` that is `1` for `u ≤ 1/3`,
`-1` for `u ≥ 2/3`, and `0` at `u = 1/2`. -/
def crossingCoeff (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - 3 * u) - Real.smoothTransition (3 * u - 1)

/-- The coefficient of the crossing family is `1` up to `u = 1/3`. -/
theorem crossingCoeff_of_le {u : ℝ} (h : u ≤ 1 / 3) : crossingCoeff u = 1 := by
  rw [crossingCoeff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The coefficient of the crossing family is `-1` from `u = 2/3` on. -/
theorem crossingCoeff_of_ge {u : ℝ} (h : 2 / 3 ≤ u) : crossingCoeff u = -1 := by
  rw [crossingCoeff, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), zero_sub]

/-- The coefficient of the crossing family vanishes at `u = 1/2`. -/
theorem crossingCoeff_half : crossingCoeff (1 / 2) = 0 := by
  have h : (2 : ℝ) - 3 * (1 / 2) = 3 * (1 / 2) - 1 := by norm_num
  rw [crossingCoeff, h, sub_self]

/-- The coefficient of the crossing family is smooth. -/
theorem contDiff_crossingCoeff : ContDiff ℝ ∞ crossingCoeff :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The crossing family of closed curves in `ℝ³`:
`(t, u) ↦ (cos t, sin 2t, crossingCoeff u * sin t)`. -/
def crossingCurve (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos p.1, Real.sin (2 * p.1), crossingCoeff p.2 * Real.sin p.1]

/-- The crossing annulus: the map `(t, u) ↦ ((cos t, sin 2t, crossingCoeff u * sin t), u)` of the
plane into `ℝ³ × ℝ`. -/
def crossing (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ := (crossingCurve p, p.2)

/-- The value of the crossing annulus. -/
theorem crossing_apply (t u : ℝ) :
    crossing (t, u) = (!₂[Real.cos t, Real.sin (2 * t), crossingCoeff u * Real.sin t], u) := rfl

/-- The crossing family is smooth in both variables. -/
theorem contDiff_crossingCurve : ContDiff ℝ ∞ crossingCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp contDiff_fst
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  · exact (contDiff_crossingCoeff.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst)

/-- The crossing annulus is smooth. -/
theorem contMDiff_crossing :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) ∞ crossing :=
  (Link.contMDiff_prod_iff_contDiff.2 contDiff_crossingCurve).prodMk contMDiff_snd

/-- The crossing annulus has period `2π` in its first variable. -/
theorem crossing_periodic (t u : ℝ) : crossing (t + 2 * Real.pi, u) = crossing (t, u) := by
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [crossing_apply, h2, Real.cos_add_two_pi, Real.sin_add_two_pi,
    Real.sin_add_nat_mul_two_pi]

/-- Up to `u = 1/3` the crossing annulus is the product annulus over the curl. -/
theorem crossing_of_le {t u : ℝ} (h : u ≤ 1 / 3) : crossing (t, u) = (curl 0 t, u) := by
  rw [crossing_apply, crossingCoeff_of_le h, one_mul, curl_apply]
  rfl

/-- From `u = 2/3` on the crossing annulus is the product annulus over the mirror image of the
curl. -/
theorem crossing_of_ge {t u : ℝ} (h : 2 / 3 ≤ u) : crossing (t, u) = (curl.mirror 0 t, u) := by
  rw [crossing_apply, crossingCoeff_of_ge h]
  refine Prod.ext ?_ rfl
  simp only [Link.mirror, Link.map_apply, mirrorMap_apply, curl_apply, curlCurve]
  ext i
  fin_cases i <;> simp

/-- The crossing annulus has a double point: the parameters `(π/2, 1/2)` and `(3π/2, 1/2)` have
the same image, the origin at height `1/2`. -/
theorem crossing_double_point :
    crossing (Real.pi / 2, 1 / 2) = crossing (3 * Real.pi / 2, 1 / 2) := by
  have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
  have h2 : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
  have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [crossing_apply, crossing_apply, crossingCoeff_half, h1, h2, Real.sin_add_two_pi, h3,
    Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, zero_mul, zero_mul]

/-- The velocity of a curve of the crossing family. -/
theorem hasDerivAt_crossingCurve (t u : ℝ) : HasDerivAt (fun s => crossingCurve (s, u))
    (!₂[-Real.sin t, 2 * Real.cos (2 * t), crossingCoeff u * Real.cos t] :
      EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact hasDerivAt_sin_mul 2 t
  · exact (Real.hasDerivAt_sin t).const_mul (crossingCoeff u)

/-- The crossing annulus has injective differential at every point: each curve of the crossing
family has non-zero velocity. -/
theorem injective_mfderiv_crossing (p : ℝ × ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) crossing p) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      crossingCurve p :=
    ((Link.contMDiff_prod_iff_contDiff.2 contDiff_crossingCurve).mdifferentiable (by simp)) p
  refine injective_mfderiv_prodMk_snd h1 ?_
  rw [mfderiv_eq_fderiv]
  intro h0
  have h2 := (hasDerivAt_crossingCurve p.1 p.2).deriv
  rw [← fderiv_apply_one_eq_deriv, h0] at h2
  have h3 : -Real.sin p.1 = 0 := (congrFun (congrArg WithLp.ofLp h2) 0).symm
  have h4 : 2 * Real.cos (2 * p.1) = 0 := (congrFun (congrArg WithLp.ofLp h2) 1).symm
  rw [Real.cos_two_mul'] at h4
  nlinarith [Real.sin_sq_add_cos_sq p.1]

end Annulus

/-! ### A pinched annulus -/

namespace Annulus

/-- The coefficient of the pinched annulus: a smooth function of `u` with values in `[0, 1]` that
vanishes for `u ≤ 1/4` and for `u ≥ 3/4` and is `1` at `u = 1/2`. -/
def pinchCoeff (u : ℝ) : ℝ :=
  Real.smoothTransition (4 * u - 1) * Real.smoothTransition (3 - 4 * u)

/-- The coefficient of the pinched annulus is `1` at `u = 1/2`. -/
theorem pinchCoeff_half : pinchCoeff (1 / 2) = 1 := by
  rw [pinchCoeff, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

/-- The coefficient of the pinched annulus is non-negative. -/
theorem pinchCoeff_nonneg (u : ℝ) : 0 ≤ pinchCoeff u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The coefficient of the pinched annulus is at most `1`. -/
theorem pinchCoeff_le_one (u : ℝ) : pinchCoeff u ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The coefficient of the pinched annulus is smooth. -/
theorem contDiff_pinchCoeff : ContDiff ℝ ∞ pinchCoeff :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The reparametrization of the pinched annulus: `(t, u) ↦ t - pinchCoeff u * sin t`. -/
def pinchParam (p : ℝ × ℝ) : ℝ := p.1 - pinchCoeff p.2 * Real.sin p.1

/-- The reparametrization of the pinched annulus is smooth. -/
theorem contDiff_pinchParam : ContDiff ℝ ∞ pinchParam :=
  contDiff_fst.sub
    ((contDiff_pinchCoeff.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst))

/-- The reparametrization of the pinched annulus commutes with the shift by a multiple of the
period. -/
theorem pinchParam_add_int_mul (t u : ℝ) (k : ℤ) :
    pinchParam (t + k * (2 * Real.pi), u) = pinchParam (t, u) + k * (2 * Real.pi) := by
  simp only [pinchParam]
  rw [Real.sin_add_int_mul_two_pi]
  ring

/-- The sine function moves two distinct points strictly closer together. -/
theorem abs_sin_sub_sin_lt {a b : ℝ} (h : a < b) : |Real.sin b - Real.sin a| < b - a := by
  have hd : 0 < (b - a) / 2 := by linarith
  have h1 : |Real.sin ((b - a) / 2)| < (b - a) / 2 := by
    rw [abs_lt]
    constructor
    · rcases le_or_gt ((b - a) / 2) 1 with h2 | h2
      · have := Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.two_le_pi])
        linarith
      · have := Real.neg_one_le_sin ((b - a) / 2)
        linarith
    · exact Real.sin_lt hd
  have h2 : |Real.cos ((b + a) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : 0 ≤ |Real.sin ((b - a) / 2)| := abs_nonneg _
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  nlinarith

/-- Each reparametrization `t ↦ t - pinchCoeff u * sin t` is strictly increasing. -/
theorem pinchParam_lt (u : ℝ) {s t : ℝ} (h : s < t) : pinchParam (s, u) < pinchParam (t, u) := by
  have h1 := abs_sin_sub_sin_lt h
  have h2 := pinchCoeff_nonneg u
  have h3 := pinchCoeff_le_one u
  have h4 : Real.sin t - Real.sin s ≤ |Real.sin t - Real.sin s| := le_abs_self _
  have h5 : 0 ≤ |Real.sin t - Real.sin s| := abs_nonneg _
  simp only [pinchParam]
  nlinarith

/-- Each reparametrization `t ↦ t - pinchCoeff u * sin t` is injective. -/
theorem pinchParam_injective (u : ℝ) {s t : ℝ} (h : pinchParam (s, u) = pinchParam (t, u)) :
    s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (pinchParam_lt u h1).ne
  · exact h1
  · exact absurd h (pinchParam_lt u h1).ne'

/-- At `u = 1/2` the reparametrization is `t ↦ t - sin t`, whose derivative vanishes at `0`. -/
theorem hasDerivAt_pinchParam_half : HasDerivAt (fun t : ℝ => pinchParam (t, 1 / 2)) 0 0 := by
  have h : HasDerivAt (fun t : ℝ => t - pinchCoeff (1 / 2) * Real.sin t)
      (1 - pinchCoeff (1 / 2) * Real.cos 0) 0 :=
    (hasDerivAt_id 0).sub ((Real.hasDerivAt_sin 0).const_mul _)
  have h' : HasDerivAt (fun t : ℝ => pinchParam (t, 1 / 2))
      (1 - pinchCoeff (1 / 2) * Real.cos 0) 0 := h
  rw [pinchCoeff_half, Real.cos_zero, one_mul, sub_self] at h'
  exact h'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The pinched annulus over a knot `K`: the map `(t, u) ↦ (K (t - pinchCoeff u * sin t), u)` of
the plane into `M × ℝ`. -/
def pinch (K : Link I M 1) (p : ℝ × ℝ) : M × ℝ := (K 0 (pinchParam p), p.2)

/-- The pinched annulus identifies two points only if they lie on the same level and their first
coordinates differ by a multiple of the period. -/
theorem pinch_injective (K : Link I M 1) {s t u v : ℝ} (h : pinch K (s, u) = pinch K (t, v)) :
    u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  obtain ⟨-, k, hk⟩ := K.injective h1
  refine ⟨rfl, k, ?_⟩
  have h2 : pinchParam (s, u) = pinchParam (t + k * (2 * Real.pi), u) := by
    rw [pinchParam_add_int_mul]
    linarith
  have h3 := pinchParam_injective u h2
  linarith

/-- The differential of the pinched annulus at the point `(0, 1/2)` is not injective: it kills
the direction of the circle. -/
theorem not_injective_mfderiv_pinch (K : Link I M 1) :
    ¬ Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (pinch K) (0, 1 / 2)) := by
  intro hinj
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun q : ℝ × ℝ => K 0 (pinchParam q) :=
    (K.contMDiff 0).comp (Link.contMDiff_prod_iff_contDiff.2 contDiff_pinchParam)
  have hg' : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (fun q : ℝ × ℝ => K 0 (pinchParam q))
      (0, 1 / 2) := (hg.mdifferentiable (by simp)) _
  refine mfderiv_slice_ne_zero_of_injective hg' hinj ?_
  have hK : MDifferentiableAt 𝓘(ℝ, ℝ) I (K 0) (pinchParam (0, 1 / 2)) :=
    ((K.contMDiff 0).mdifferentiable (by simp)) _
  have hφ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => pinchParam (t, 1 / 2)) 0 :=
    hasDerivAt_pinchParam_half.differentiableAt.mdifferentiableAt
  have h4 : mfderiv 𝓘(ℝ, ℝ) I (K 0 ∘ fun t : ℝ => pinchParam (t, 1 / 2)) 0 =
      (mfderiv 𝓘(ℝ, ℝ) I (K 0) (pinchParam (0, 1 / 2))).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => pinchParam (t, 1 / 2)) 0) :=
    mfderiv_comp 0 hK hφ
  have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => pinchParam (t, 1 / 2)) 0 = 0 := by
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, hasDerivAt_pinchParam_half.deriv,
      ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  rw [h5] at h4
  exact h4.trans (ContinuousLinearMap.comp_zero _)

end Annulus

/-! ### The core circle of an open solid torus -/

/-- The complement of the `z`-axis in `ℝ³`: the points `(x, y, z)` with `(x, y) ≠ (0, 0)`, an
open solid torus. -/
def axisCompl : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {p | p 0 ≠ 0 ∨ p 1 ≠ 0}
  is_open' := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 := by fun_prop
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 := by fun_prop
    exact (isOpen_ne_fun h0 continuous_const).union (isOpen_ne_fun h1 continuous_const)

/-- A point of `ℝ³` lies off the `z`-axis when its first or its second coordinate is non-zero. -/
theorem mem_axisCompl {p : EuclideanSpace ℝ (Fin 3)} : p ∈ axisCompl ↔ p 0 ≠ 0 ∨ p 1 ≠ 0 :=
  Iff.rfl

/-- The unit circle of the plane `z = 0` misses the `z`-axis. -/
theorem unknotCurve_mem_axisCompl (t : ℝ) : unknotCurve t ∈ axisCompl := by
  rw [mem_axisCompl]
  by_contra hne
  have h0 : Real.cos t = 0 := by
    by_contra h
    exact hne (Or.inl h)
  have h1 : Real.sin t = 0 := by
    by_contra h
    exact hne (Or.inr h)
  have h2 := Real.sin_sq_add_cos_sq t
  rw [h0, h1] at h2
  norm_num at h2

/-- The core circle of the open solid torus `Knot.axisCompl`: the knot `t ↦ (cos t, sin t, 0)`. -/
noncomputable def coreCircle : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) axisCompl 1 :=
  (Link.ofContDiff (fun _ => unknotCurve) (fun _ => contDiff_unknotCurve)
    (fun _ => periodic_unknotCurve) (fun _ => deriv_unknotCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, unknotCurve_injective h⟩)).restrict axisCompl
    fun _ t => unknotCurve_mem_axisCompl t

/-- The points of the core circle. -/
theorem coreCircle_apply (i : Fin 1) (t : ℝ) :
    (coreCircle i t : EuclideanSpace ℝ (Fin 3)) = unknotCurve t := rfl

/-- The projection of the complement of the `z`-axis to the punctured plane,
`(x, y, z) ↦ x + i y`. -/
noncomputable def axisProj (p : axisCompl) : ℂ :=
  ⟨(p : EuclideanSpace ℝ (Fin 3)) 0, (p : EuclideanSpace ℝ (Fin 3)) 1⟩

/-- The projection to the punctured plane is continuous. -/
theorem continuous_axisProj : Continuous axisProj := by
  have h0 : Continuous fun p : axisCompl => (p : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have h1 : Continuous fun p : axisCompl => (p : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  have h2 : axisProj = fun p : axisCompl =>
      (((p : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) +
        (((p : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [axisProj]
  rw [h2]
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-- The projection to the plane of a point off the `z`-axis is not the origin. -/
theorem axisProj_ne_zero (p : axisCompl) : axisProj p ≠ 0 := by
  intro h
  have h0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 := congrArg Complex.re h
  have h1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := congrArg Complex.im h
  rcases mem_axisCompl.1 p.2 with h2 | h2
  · exact h2 h0
  · exact h2 h1

/-- The projection of the core circle is the unit circle of the plane, `t ↦ exp (i t)`. -/
theorem axisProj_coreCircle (t : ℝ) : axisProj (coreCircle 0 t) = Complex.exp (t * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    simp [axisProj, coreCircle_apply, unknotCurve]
  · rw [Complex.exp_ofReal_mul_I_im]
    simp [axisProj, coreCircle_apply, unknotCurve]

/-- No continuous map of the plane into the solid torus times the line, of period `2π` in its
first variable, is the core circle at `u = 0` and the core circle run backwards at `u = 1`: the
winding number around the axis of the circles `t ↦ F (t, u)` would jump from `1` to `-1`. -/
theorem not_exists_annulus_coreCircle_reverse (F : ℝ × ℝ → axisCompl × ℝ) (hF : Continuous F)
    (hper : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u))
    (h0 : ∀ t, (F (t, 0)).1 = coreCircle 0 t) (h1 : ∀ t, (F (t, 1)).1 = coreCircle 0 (-t)) :
    False := by
  have hsw : Continuous fun p : ℝ × ℝ => F (p.2, p.1) := hF.comp continuous_swap
  refine Complex.not_exists_annulus_circle_reverse (fun p => axisProj (F (p.2, p.1)).1)
    (continuous_axisProj.comp (continuous_fst.comp hsw)) (fun p => axisProj_ne_zero _)
    (fun s t => by simp only; rw [hper]) (fun t => ?_) (fun t => ?_)
  · simp only
    rw [h0, axisProj_coreCircle]
  · simp only
    rw [h1, axisProj_coreCircle]
    push_cast
    ring_nf

end Knot
