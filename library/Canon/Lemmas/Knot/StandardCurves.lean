/-
Standard parametrized closed curves in Euclidean 3-space: the plane circle, coplanar circles,
the two circles of the Hopf link and the trefoil curve, with their regularity and injectivity.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Standard closed curves in `ℝ³`

This file holds the explicit `2π`-periodic curves `ℝ → EuclideanSpace ℝ (Fin 3)` from which the
standard knots and links are built, and proves for each of them the four facts that make it (a
component of) a parametrized link: smoothness, periodicity, nowhere vanishing velocity, and
injectivity modulo the period (together with disjointness of distinct components).

* `Knot.unknotCurve`: the unit circle of the plane `z = 0`, run counterclockwise.
* `Knot.unlinkCurve i`: the same circle translated by `3 i` along the `x`-axis.
* `Knot.hopfCurve`: the plane unit circle and a unit circle of the plane `y = 0` through its centre
  region.
* `Knot.trefoilCurve`: the curve on a torus of revolution that winds twice around the axis and three
  times around the core, and `Knot.trefoilFamily u`, the same with core radius `u`.
* `Knot.astroidCurve`, `Knot.lemniscateCurve`: closed curves that are not knots, the first because
  its velocity vanishes somewhere, the second because it crosses itself.
-/

open scoped ContDiff

noncomputable section

namespace Knot

/-- A curve in a Euclidean space has derivative `f'` at `t` if and only if each coordinate has the
corresponding coordinate of `f'` as derivative. -/
theorem hasDerivAt_euclidean_iff {ι : Type*} [Fintype ι] {f : ℝ → EuclideanSpace ℝ ι}
    {f' : EuclideanSpace ℝ ι} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s => f s i) (f' i) t := by
  rw [← hasDerivAt_pi (φ := fun s i => f s i) (φ' := fun i => f' i)]
  constructor
  · intro h
    exact ((EuclideanSpace.equiv ι ℝ).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h
  · intro h
    exact ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h

/-- The derivative of `s ↦ cos (a s)`. -/
theorem hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (a * s)) (-(a * Real.sin (a * t))) t := by
  have h := (Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  have e : -Real.sin (a * t) * (a * 1) = -(a * Real.sin (a * t)) := by ring
  rw [e] at h
  exact h

/-- The derivative of `s ↦ sin (a s)`. -/
theorem hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (a * s)) (a * Real.cos (a * t)) t := by
  have h := (Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  have e : Real.cos (a * t) * (a * 1) = a * Real.cos (a * t) := by ring
  rw [e] at h
  exact h

/-- Two real numbers with the same cosine and the same sine differ by a multiple of `2π`. -/
theorem exists_int_sub_eq_of_cos_eq_of_sin_eq {a b : ℝ} (hc : Real.cos a = Real.cos b)
    (hs : Real.sin a = Real.sin b) : ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by rw [hk]; ring⟩

/-- A point of the unit circle of the plane is `(cos t, sin t)` for some `t`. -/
theorem exists_cos_eq_sin_eq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = x ∧ Real.sin t = y := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linarith
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
  · rw [Complex.cos_arg h0, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-! ### Round circles parallel to the plane `z = 0` and to the plane `y = 0` -/

/-- The unit circle with centre `(c, 0, 0)` in the plane `z = 0`, run counterclockwise. -/
def xyCircle (c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[c + Real.cos t, Real.sin t, 0]

/-- The unit circle with centre `(c, 0, 0)` in the plane `y = 0`. -/
def xzCircle (c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[c + Real.cos t, 0, Real.sin t]

theorem xyCircle_apply_zero (c t : ℝ) : xyCircle c t 0 = c + Real.cos t := rfl

theorem xyCircle_apply_one (c t : ℝ) : xyCircle c t 1 = Real.sin t := rfl

theorem xyCircle_apply_two (c t : ℝ) : xyCircle c t 2 = 0 := rfl

theorem xzCircle_apply_zero (c t : ℝ) : xzCircle c t 0 = c + Real.cos t := rfl

theorem xzCircle_apply_one (c t : ℝ) : xzCircle c t 1 = 0 := rfl

theorem xzCircle_apply_two (c t : ℝ) : xzCircle c t 2 = Real.sin t := rfl

/-- A horizontal unit circle is a smooth curve. -/
theorem contDiff_xyCircle (c : ℝ) : ContDiff ℝ ∞ (xyCircle c) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

/-- A vertical unit circle is a smooth curve. -/
theorem contDiff_xzCircle (c : ℝ) : ContDiff ℝ ∞ (xzCircle c) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add Real.contDiff_cos
  · exact contDiff_const
  · exact Real.contDiff_sin

/-- A horizontal unit circle has period `2π`. -/
theorem periodic_xyCircle (c : ℝ) : Function.Periodic (xyCircle c) (2 * Real.pi) := by
  intro t
  simp only [xyCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A vertical unit circle has period `2π`. -/
theorem periodic_xzCircle (c : ℝ) : Function.Periodic (xzCircle c) (2 * Real.pi) := by
  intro t
  simp only [xzCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a horizontal unit circle. -/
theorem hasDerivAt_xyCircle (c t : ℝ) :
    HasDerivAt (xyCircle c) (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos t).const_add c
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of a vertical unit circle. -/
theorem hasDerivAt_xzCircle (c t : ℝ) :
    HasDerivAt (xzCircle c) (!₂[-Real.sin t, 0, Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos t).const_add c
  · exact hasDerivAt_const t (0 : ℝ)
  · exact Real.hasDerivAt_sin t

/-- The velocity of a horizontal unit circle vanishes nowhere. -/
theorem deriv_xyCircle_ne_zero (c t : ℝ) : deriv (xyCircle c) t ≠ 0 := by
  rw [(hasDerivAt_xyCircle c t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- The velocity of a vertical unit circle vanishes nowhere. -/
theorem deriv_xzCircle_ne_zero (c t : ℝ) : deriv (xzCircle c) t ≠ 0 := by
  rw [(hasDerivAt_xzCircle c t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- A horizontal unit circle is injective modulo its period. -/
theorem xyCircle_injective {c s t : ℝ} (h : xyCircle c s = xyCircle c t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : c + Real.cos s = c + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h1

/-- A vertical unit circle is injective modulo its period. -/
theorem xzCircle_injective {c s t : ℝ} (h : xzCircle c s = xzCircle c t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : c + Real.cos s = c + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h2

/-- The image of a horizontal unit circle: the unit circle with centre `(c, 0, 0)` in the plane
`z = 0`. -/
theorem range_xyCircle (c : ℝ) :
    Set.range (xyCircle c) = {p | (p 0 - c) ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, rfl⟩
    rw [xyCircle_apply_zero, xyCircle_apply_one]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rintro ⟨h1, h2⟩
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq h1
    refine ⟨t, ?_⟩
    ext i
    fin_cases i
    · show c + Real.cos t = p 0
      rw [hc]
      ring
    · exact hs
    · exact h2.symm

/-- The image of a vertical unit circle: the unit circle with centre `(c, 0, 0)` in the plane
`y = 0`. -/
theorem range_xzCircle (c : ℝ) :
    Set.range (xzCircle c) = {p | (p 0 - c) ^ 2 + p 2 ^ 2 = 1 ∧ p 1 = 0} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, rfl⟩
    rw [xzCircle_apply_zero, xzCircle_apply_two]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rintro ⟨h1, h2⟩
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq h1
    refine ⟨t, ?_⟩
    ext i
    fin_cases i
    · show c + Real.cos t = p 0
      rw [hc]
      ring
    · exact h2.symm
    · exact hs

/-- Two horizontal unit circles that meet have centres at distance at most `2`. -/
theorem abs_sub_le_two_of_xyCircle_eq {c d s t : ℝ} (h : xyCircle c s = xyCircle d t) :
    |c - d| ≤ 2 := by
  have h0 : c + Real.cos s = d + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  rw [abs_le]
  constructor <;> linarith [Real.neg_one_le_cos s, Real.cos_le_one s, Real.neg_one_le_cos t,
    Real.cos_le_one t]

/-- The horizontal unit circle centred at the origin and the vertical unit circle centred at
`(1, 0, 0)` are disjoint. -/
theorem xyCircle_zero_ne_xzCircle_one (s t : ℝ) : xyCircle 0 s ≠ xzCircle 1 t := by
  intro h
  have h0 : 0 + Real.cos s = 1 + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : 0 = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  rw [h1] at hs
  rw [← h2] at ht
  have hcs : Real.cos s = 1 + Real.cos t := by linarith
  rw [hcs] at hs
  nlinarith

/-! ### The plane circle -/

/-- The unit circle of the plane `z = 0`, run counterclockwise: `t ↦ (cos t, sin t, 0)`. -/
def unknotCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos t, Real.sin t, 0]

theorem unknotCurve_eq_xyCircle : unknotCurve = xyCircle 0 := by
  funext t
  simp [unknotCurve, xyCircle]

/-- The plane circle is a smooth curve. -/
theorem contDiff_unknotCurve : ContDiff ℝ ∞ unknotCurve := by
  rw [unknotCurve_eq_xyCircle]
  exact contDiff_xyCircle 0

/-- The plane circle has period `2π`. -/
theorem periodic_unknotCurve : Function.Periodic unknotCurve (2 * Real.pi) := by
  rw [unknotCurve_eq_xyCircle]
  exact periodic_xyCircle 0

/-- The velocity of the plane circle at `t` is `(-sin t, cos t, 0)`. -/
theorem hasDerivAt_unknotCurve (t : ℝ) :
    HasDerivAt unknotCurve (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [unknotCurve_eq_xyCircle]
  exact hasDerivAt_xyCircle 0 t

/-- The velocity of the plane circle vanishes nowhere. -/
theorem deriv_unknotCurve_ne_zero (t : ℝ) : deriv unknotCurve t ≠ 0 := by
  rw [unknotCurve_eq_xyCircle]
  exact deriv_xyCircle_ne_zero 0 t

/-- The plane circle is injective modulo its period. -/
theorem unknotCurve_injective {s t : ℝ} (h : unknotCurve s = unknotCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [unknotCurve_eq_xyCircle] at h
  exact xyCircle_injective h

/-! ### Coplanar circles -/

/-- The `i`-th circle of the standard family of coplanar circles: the plane circle translated by
`3 i` along the `x`-axis, `t ↦ (3 i + cos t, sin t, 0)`. -/
def unlinkCurve (i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 * (i : ℝ) + Real.cos t, Real.sin t, 0]

theorem unlinkCurve_eq_xyCircle (i : ℕ) : unlinkCurve i = xyCircle (3 * (i : ℝ)) := rfl

theorem unlinkCurve_zero : unlinkCurve 0 = unknotCurve := by
  funext t
  simp [unlinkCurve, unknotCurve]

/-- Each of the coplanar circles is a smooth curve. -/
theorem contDiff_unlinkCurve (i : ℕ) : ContDiff ℝ ∞ (unlinkCurve i) :=
  contDiff_xyCircle _

/-- Each of the coplanar circles has period `2π`. -/
theorem periodic_unlinkCurve (i : ℕ) : Function.Periodic (unlinkCurve i) (2 * Real.pi) :=
  periodic_xyCircle _

/-- The velocity of each of the coplanar circles vanishes nowhere. -/
theorem deriv_unlinkCurve_ne_zero (i : ℕ) (t : ℝ) : deriv (unlinkCurve i) t ≠ 0 :=
  deriv_xyCircle_ne_zero _ t

/-- The coplanar circles are pairwise disjoint, and each is injective modulo its period. -/
theorem unlinkCurve_injective {i j : ℕ} {s t : ℝ} (h : unlinkCurve i s = unlinkCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hij : i = j := by
    have h2 := abs_sub_le_two_of_xyCircle_eq h
    have h3 : |(i : ℝ) - (j : ℝ)| < 1 := by
      have e : 3 * (i : ℝ) - 3 * (j : ℝ) = 3 * ((i : ℝ) - (j : ℝ)) := by ring
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
      linarith
    have h4 : |((i : ℤ) : ℝ) - ((j : ℤ) : ℝ)| < 1 := by simpa using h3
    have h5 : (i : ℤ) = (j : ℤ) := by
      rw [← Int.cast_sub, ← Int.cast_abs] at h4
      have h6 : |(i : ℤ) - (j : ℤ)| < 1 := by exact_mod_cast h4
      have h7 := abs_lt.mp h6
      omega
    exact_mod_cast h5
  subst hij
  exact ⟨rfl, xyCircle_injective h⟩

/-! ### The two circles of the Hopf link -/

/-- The two circles of the standard Hopf link: the plane circle `t ↦ (cos t, sin t, 0)` and the
circle `t ↦ (1 + cos t, 0, sin t)` of the plane `y = 0`, which passes through the centre of the disc
spanned by the first. -/
def hopfCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then !₂[Real.cos t, Real.sin t, 0] else !₂[1 + Real.cos t, 0, Real.sin t]

theorem hopfCurve_zero : hopfCurve 0 = unknotCurve := by
  funext t
  simp [hopfCurve, unknotCurve]

theorem hopfCurve_one : hopfCurve 1 = xzCircle 1 := by
  funext t
  simp [hopfCurve, xzCircle]

/-- Each circle of the Hopf link is a smooth curve. -/
theorem contDiff_hopfCurve (i : Fin 2) : ContDiff ℝ ∞ (hopfCurve i) := by
  fin_cases i
  · exact hopfCurve_zero ▸ contDiff_unknotCurve
  · exact hopfCurve_one ▸ contDiff_xzCircle 1

/-- Each circle of the Hopf link has period `2π`. -/
theorem periodic_hopfCurve (i : Fin 2) : Function.Periodic (hopfCurve i) (2 * Real.pi) := by
  fin_cases i
  · exact hopfCurve_zero ▸ periodic_unknotCurve
  · exact hopfCurve_one ▸ periodic_xzCircle 1

/-- The velocity of each circle of the Hopf link vanishes nowhere. -/
theorem deriv_hopfCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (hopfCurve i) t ≠ 0 := by
  fin_cases i
  · exact hopfCurve_zero ▸ deriv_unknotCurve_ne_zero t
  · exact hopfCurve_one ▸ deriv_xzCircle_ne_zero 1 t

/-- The two circles of the Hopf link are disjoint, and each is injective modulo its period. -/
theorem hopfCurve_injective {i j : Fin 2} {s t : ℝ} (h : hopfCurve i s = hopfCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  fin_cases i <;> fin_cases j
  · refine ⟨rfl, ?_⟩
    have h' : hopfCurve 0 s = hopfCurve 0 t := h
    rw [hopfCurve_zero] at h'
    exact unknotCurve_injective h'
  · exfalso
    have h' : hopfCurve 0 s = hopfCurve 1 t := h
    rw [hopfCurve_zero, hopfCurve_one, unknotCurve_eq_xyCircle] at h'
    exact xyCircle_zero_ne_xzCircle_one s t h'
  · exfalso
    have h' : hopfCurve 1 s = hopfCurve 0 t := h
    rw [hopfCurve_zero, hopfCurve_one, unknotCurve_eq_xyCircle] at h'
    exact xyCircle_zero_ne_xzCircle_one t s h'.symm
  · refine ⟨rfl, ?_⟩
    have h' : hopfCurve 1 s = hopfCurve 1 t := h
    rw [hopfCurve_one] at h'
    exact xzCircle_injective h'

/-! ### The trefoil curve and its family -/

/-- The family of closed curves
`t ↦ ((u + cos 3t) cos 2t, (u + cos 3t) sin 2t, sin 3t)`, one for each real `u`.  For `u > 1` the
curve lies on the torus of revolution with core radius `u` and tube radius `1`, winds twice around
the axis and three times around the core. -/
def trefoilFamily (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(u + Real.cos (3 * t)) * Real.cos (2 * t), (u + Real.cos (3 * t)) * Real.sin (2 * t),
    Real.sin (3 * t)]

/-- The trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`: it lies on the torus
of revolution with core radius `2` and tube radius `1`, winds twice around the axis and three times
around the core. -/
def trefoilCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t),
    Real.sin (3 * t)]

theorem trefoilFamily_two : trefoilFamily 2 = trefoilCurve := rfl

/-- The curves of the trefoil family depend smoothly on the parameter of the family and on the
parameter of the curve jointly. -/
theorem contDiff_trefoilFamily_uncurry :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => trefoilFamily p.1 p.2 := by
  rw [contDiff_euclidean]
  have c3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (3 * p.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have s3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin (3 * p.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have c2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (2 * p.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have s2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin (2 * p.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  intro i
  fin_cases i
  · exact (contDiff_fst.add c3).mul c2
  · exact (contDiff_fst.add c3).mul s2
  · exact s3

/-- Each curve of the trefoil family is smooth. -/
theorem contDiff_trefoilFamily (u : ℝ) : ContDiff ℝ ∞ (trefoilFamily u) :=
  contDiff_trefoilFamily_uncurry.comp (contDiff_const.prodMk contDiff_id)

/-- Each curve of the trefoil family has period `2π`. -/
theorem periodic_trefoilFamily (u : ℝ) : Function.Periodic (trefoilFamily u) (2 * Real.pi) := by
  intro t
  have h3 : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [trefoilFamily, h3, h2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The velocity of a curve of the trefoil family. -/
theorem hasDerivAt_trefoilFamily (u t : ℝ) : HasDerivAt (trefoilFamily u)
    (!₂[-(3 * Real.sin (3 * t)) * Real.cos (2 * t)
        + (u + Real.cos (3 * t)) * (-(2 * Real.sin (2 * t))),
      -(3 * Real.sin (3 * t)) * Real.sin (2 * t)
        + (u + Real.cos (3 * t)) * (2 * Real.cos (2 * t)),
      3 * Real.cos (3 * t)] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact ((hasDerivAt_cos_mul 3 t).const_add u).mul (hasDerivAt_cos_mul 2 t)
  · exact ((hasDerivAt_cos_mul 3 t).const_add u).mul (hasDerivAt_sin_mul 2 t)
  · exact hasDerivAt_sin_mul 3 t

/-- For `u > 1` the velocity of the curve `trefoilFamily u` vanishes nowhere: already its
horizontal part has squared length `9 sin² 3t + 4 (u + cos 3t)² > 0`. -/
theorem deriv_trefoilFamily_ne_zero {u : ℝ} (hu : 1 < u) (t : ℝ) :
    deriv (trefoilFamily u) t ≠ 0 := by
  rw [(hasDerivAt_trefoilFamily u t).deriv]
  intro h
  have h0 : -(3 * Real.sin (3 * t)) * Real.cos (2 * t)
      + (u + Real.cos (3 * t)) * (-(2 * Real.sin (2 * t))) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : -(3 * Real.sin (3 * t)) * Real.sin (2 * t)
      + (u + Real.cos (3 * t)) * (2 * Real.cos (2 * t)) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hcs2 := Real.sin_sq_add_cos_sq (2 * t)
  have key : (-(3 * Real.sin (3 * t)) * Real.cos (2 * t)
        + (u + Real.cos (3 * t)) * (-(2 * Real.sin (2 * t)))) ^ 2
      + (-(3 * Real.sin (3 * t)) * Real.sin (2 * t)
        + (u + Real.cos (3 * t)) * (2 * Real.cos (2 * t))) ^ 2
      = (9 * Real.sin (3 * t) ^ 2 + 4 * (u + Real.cos (3 * t)) ^ 2)
        * (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2) := by ring
  rw [h0, h1, hcs2] at key
  have hpos : 0 < u + Real.cos (3 * t) := by linarith [Real.neg_one_le_cos (3 * t)]
  nlinarith [sq_nonneg (Real.sin (3 * t)), sq_pos_of_pos hpos]

/-- For `u > 1` the curve `trefoilFamily u` is injective modulo its period: the distance to the
axis gives `cos 3t`, the height gives `sin 3t`, the direction of the horizontal part gives `cos 2t`
and `sin 2t`. -/
theorem trefoilFamily_injective {u : ℝ} (hu : 1 < u) {s t : ℝ}
    (h : trefoilFamily u s = trefoilFamily u t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (u + Real.cos (3 * s)) * Real.cos (2 * s)
      = (u + Real.cos (3 * t)) * Real.cos (2 * t) := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (u + Real.cos (3 * s)) * Real.sin (2 * s)
      = (u + Real.cos (3 * t)) * Real.sin (2 * t) := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin (3 * s) = Real.sin (3 * t) := congrFun (congrArg WithLp.ofLp h) 2
  have hps : 0 < u + Real.cos (3 * s) := by linarith [Real.neg_one_le_cos (3 * s)]
  have hpt : 0 < u + Real.cos (3 * t) := by linarith [Real.neg_one_le_cos (3 * t)]
  have hsq : (u + Real.cos (3 * s)) ^ 2 = (u + Real.cos (3 * t)) ^ 2 := by
    have e1 : (u + Real.cos (3 * s)) ^ 2 = ((u + Real.cos (3 * s)) * Real.cos (2 * s)) ^ 2
        + ((u + Real.cos (3 * s)) * Real.sin (2 * s)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * s); nlinarith
    have e2 : (u + Real.cos (3 * t)) ^ 2 = ((u + Real.cos (3 * t)) * Real.cos (2 * t)) ^ 2
        + ((u + Real.cos (3 * t)) * Real.sin (2 * t)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * t); nlinarith
    rw [e1, e2, h0, h1]
  have hr : u + Real.cos (3 * s) = u + Real.cos (3 * t) := by nlinarith
  have hc3 : Real.cos (3 * s) = Real.cos (3 * t) := by linarith
  rw [hr] at h0 h1
  have hc2 : Real.cos (2 * s) = Real.cos (2 * t) := mul_left_cancel₀ hpt.ne' h0
  have hs2 : Real.sin (2 * s) = Real.sin (2 * t) := mul_left_cancel₀ hpt.ne' h1
  obtain ⟨a, ha⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc3 h2
  obtain ⟨b, hb⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc2 hs2
  refine ⟨a - b, ?_⟩
  push_cast
  linarith

/-- For `u = 1` the curve of the trefoil family passes through the origin at `t = π / 3`. -/
theorem trefoilFamily_one_pi_div_three : trefoilFamily 1 (Real.pi / 3) = 0 := by
  have h3 : 3 * (Real.pi / 3) = Real.pi := by ring
  ext i
  fin_cases i <;> simp [trefoilFamily, h3]

/-- For `u = 1` the curve of the trefoil family passes through the origin at `t = π`. -/
theorem trefoilFamily_one_pi : trefoilFamily 1 Real.pi = 0 := by
  have h3 : 3 * Real.pi = Real.pi + (1 : ℕ) * (2 * Real.pi) := by push_cast; ring
  ext i
  fin_cases i <;> simp [trefoilFamily, h3]

/-- For `u = 1` the curve of the trefoil family is not injective modulo its period: it passes
through the origin at the parameters `π / 3` and `π`. -/
theorem trefoilFamily_one_not_injective :
    ¬ ∀ s t : ℝ, trefoilFamily 1 s = trefoilFamily 1 t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  intro h
  obtain ⟨k, hk⟩ := h (Real.pi / 3) Real.pi
    (trefoilFamily_one_pi_div_three.trans trefoilFamily_one_pi.symm)
  have hpi := Real.pi_pos
  have h1 : (k : ℝ) * 2 = 1 / 3 - 1 := by
    have : (k : ℝ) * 2 * Real.pi = (1 / 3 - 1) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' this
  have h2 : ((3 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : (3 * k : ℤ) = -1 := by exact_mod_cast h2
  omega

/-- The trefoil curve is smooth. -/
theorem contDiff_trefoilCurve : ContDiff ℝ ∞ trefoilCurve :=
  contDiff_trefoilFamily 2

/-- The trefoil curve has period `2π`. -/
theorem periodic_trefoilCurve : Function.Periodic trefoilCurve (2 * Real.pi) :=
  periodic_trefoilFamily 2

/-- The velocity of the trefoil curve. -/
theorem hasDerivAt_trefoilCurve (t : ℝ) : HasDerivAt trefoilCurve
    (!₂[-(3 * Real.sin (3 * t)) * Real.cos (2 * t)
        + (2 + Real.cos (3 * t)) * (-(2 * Real.sin (2 * t))),
      -(3 * Real.sin (3 * t)) * Real.sin (2 * t)
        + (2 + Real.cos (3 * t)) * (2 * Real.cos (2 * t)),
      3 * Real.cos (3 * t)] : EuclideanSpace ℝ (Fin 3)) t :=
  hasDerivAt_trefoilFamily 2 t

/-- The velocity of the trefoil curve vanishes nowhere. -/
theorem deriv_trefoilCurve_ne_zero (t : ℝ) : deriv trefoilCurve t ≠ 0 :=
  deriv_trefoilFamily_ne_zero (by norm_num) t

/-- The trefoil curve is injective modulo its period. -/
theorem trefoilCurve_injective {s t : ℝ} (h : trefoilCurve s = trefoilCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  trefoilFamily_injective (by norm_num) h

theorem trefoilCurve_apply_zero (t : ℝ) :
    trefoilCurve t 0 = (2 + Real.cos (3 * t)) * Real.cos (2 * t) := rfl

theorem trefoilCurve_apply_one (t : ℝ) :
    trefoilCurve t 1 = (2 + Real.cos (3 * t)) * Real.sin (2 * t) := rfl

theorem trefoilCurve_apply_two (t : ℝ) : trefoilCurve t 2 = Real.sin (3 * t) := rfl

/-- The trefoil curve lies on the torus of revolution with core radius `2` and tube radius `1`:
the set of points at distance `1` from the circle of radius `2` in the plane `z = 0`. -/
theorem trefoilCurve_mem_torus (t : ℝ) :
    (√(trefoilCurve t 0 ^ 2 + trefoilCurve t 1 ^ 2) - 2) ^ 2 + trefoilCurve t 2 ^ 2 = 1 := by
  have hpos : 0 ≤ 2 + Real.cos (3 * t) := by linarith [Real.neg_one_le_cos (3 * t)]
  have h : trefoilCurve t 0 ^ 2 + trefoilCurve t 1 ^ 2 = (2 + Real.cos (3 * t)) ^ 2 := by
    rw [trefoilCurve_apply_zero, trefoilCurve_apply_one]
    nlinarith [Real.sin_sq_add_cos_sq (2 * t)]
  rw [h, Real.sqrt_sq hpos, trefoilCurve_apply_two]
  nlinarith [Real.sin_sq_add_cos_sq (3 * t)]

/-! ### Closed curves that are not knots -/

/-- The astroid `t ↦ (cos³ t, sin³ t, 0)`: a smooth closed curve that is injective modulo its
period but whose velocity vanishes at its four cusps. -/
def astroidCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos t ^ 3, Real.sin t ^ 3, 0]

/-- The astroid is a smooth curve. -/
theorem contDiff_astroidCurve : ContDiff ℝ ∞ astroidCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.pow 3
  · exact Real.contDiff_sin.pow 3
  · exact contDiff_const

/-- The astroid has period `2π`. -/
theorem periodic_astroidCurve : Function.Periodic astroidCurve (2 * Real.pi) := by
  intro t
  simp only [astroidCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The astroid is injective modulo its period. -/
theorem astroidCurve_injective {s t : ℝ} (h : astroidCurve s = astroidCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s ^ 3 = Real.cos t ^ 3 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s ^ 3 = Real.sin t ^ 3 := congrFun (congrArg WithLp.ofLp h) 1
  have hodd : Odd 3 := by decide
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq ((Odd.pow_inj hodd).1 h0) ((Odd.pow_inj hodd).1 h1)

/-- The velocity of the astroid vanishes at `t = 0`. -/
theorem deriv_astroidCurve_zero : deriv astroidCurve 0 = 0 := by
  have h : HasDerivAt astroidCurve (0 : EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · have h : HasDerivAt (fun s : ℝ => Real.cos s ^ 3)
          (3 * Real.cos 0 ^ 2 * -Real.sin 0) 0 := (Real.hasDerivAt_cos 0).pow 3
      rw [Real.sin_zero, neg_zero, mul_zero] at h
      exact h
    · have h : HasDerivAt (fun s : ℝ => Real.sin s ^ 3)
          (3 * Real.sin 0 ^ 2 * Real.cos 0) 0 := (Real.hasDerivAt_sin 0).pow 3
      rw [Real.sin_zero] at h
      norm_num at h
      exact h
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  exact h.deriv

/-- The plane figure-eight curve `t ↦ (sin t, sin t cos t, 0)`: a smooth closed curve with nowhere
vanishing velocity that crosses itself at the origin. -/
def lemniscateCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.sin t * Real.cos t, 0]

/-- The plane figure-eight curve is smooth. -/
theorem contDiff_lemniscateCurve : ContDiff ℝ ∞ lemniscateCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_sin.mul Real.contDiff_cos
  · exact contDiff_const

/-- The plane figure-eight curve has period `2π`. -/
theorem periodic_lemniscateCurve : Function.Periodic lemniscateCurve (2 * Real.pi) := by
  intro t
  simp only [lemniscateCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the plane figure-eight curve vanishes nowhere. -/
theorem deriv_lemniscateCurve_ne_zero (t : ℝ) : deriv lemniscateCurve t ≠ 0 := by
  have h : HasDerivAt lemniscateCurve
      (!₂[Real.cos t, Real.cos t * Real.cos t + Real.sin t * (-Real.sin t), 0] :
        EuclideanSpace ℝ (Fin 3)) t := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_sin t
    · exact (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
    · exact hasDerivAt_const t (0 : ℝ)
  rw [h.deriv]
  intro h0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : Real.cos t * Real.cos t + Real.sin t * (-Real.sin t) = 0 :=
    congrFun (congrArg WithLp.ofLp h0) 1
  have := Real.sin_sq_add_cos_sq t
  rw [h1] at h2 this
  nlinarith

/-- The plane figure-eight curve is not injective modulo its period: it passes through the origin
at the parameters `0` and `π`. -/
theorem lemniscateCurve_not_injective :
    ¬ ∀ s t : ℝ, lemniscateCurve s = lemniscateCurve t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  intro h
  have h0 : lemniscateCurve 0 = lemniscateCurve Real.pi := by
    simp [lemniscateCurve]
  obtain ⟨k, hk⟩ := h 0 Real.pi h0
  have hpi := Real.pi_pos
  have h1 : (k : ℝ) * 2 = -1 := by
    have : (k : ℝ) * 2 * Real.pi = (-1) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' this
  have h2 : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : (2 * k : ℤ) = -1 := by exact_mod_cast h2
  omega

end Knot
