import Canon.Knot.Basic
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Algebra.CubicDiscriminant

/-!
# Links with triple points in their projection

* `Published3.triplePointKnot`: the knot `t ↦ (cos 2t + cos t, sin 2t - sin t, sin t)`, whose
  projection is a closed curve with three leaves that meet at the origin.
* `Published3.threeCircles`: three circles, one above the other.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

/-- The curve `t ↦ (cos 2t + cos t, sin 2t - sin t, sin t)`. -/
def triplePointCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * t) + Real.cos t, Real.sin (2 * t) - Real.sin t, Real.sin t]

/-- The curve is smooth. -/
theorem contDiff_triplePointCurve : ContDiff ℝ ∞ triplePointCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add Real.contDiff_cos
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).sub Real.contDiff_sin
  · exact Real.contDiff_sin

/-- The curve has period `2π`. -/
theorem periodic_triplePointCurve : Function.Periodic triplePointCurve (2 * Real.pi) := by
  intro t
  simp only [triplePointCurve, Real.cos_two_mul, Real.sin_two_mul, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_triplePointCurve_ne_zero (t : ℝ) : deriv triplePointCurve t ≠ 0 := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h : HasDerivAt triplePointCurve (!₂[-Real.sin (2 * t) * 2 + -Real.sin t,
      Real.cos (2 * t) * 2 - Real.cos t, Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact ((Real.hasDerivAt_cos (2 * t)).comp t h2).add (Real.hasDerivAt_cos t)
    · exact ((Real.hasDerivAt_sin (2 * t)).comp t h2).sub (Real.hasDerivAt_sin t)
    · exact Real.hasDerivAt_sin t
  rw [h.deriv]
  intro h0
  have h1 : Real.cos (2 * t) * 2 - Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
  have h2 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 2
  rw [Real.cos_two_mul, h2] at h1
  norm_num at h1

/-- The curve is injective modulo its period. -/
theorem triplePointCurve_injective {s t : ℝ} (h : triplePointCurve s = triplePointCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos (2 * s) + Real.cos s = Real.cos (2 * t) + Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ h2
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_sq', Real.cos_sq', h2] at h0
  linarith

/-- The knot `t ↦ (cos 2t + cos t, sin 2t - sin t, sin t)`: three of its points lie over the
origin. -/
def triplePointKnot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => triplePointCurve) (fun _ => contDiff_triplePointCurve)
    (fun _ => periodic_triplePointCurve) (fun _ => deriv_triplePointCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, triplePointCurve_injective h⟩)

/-- The points of the knot. -/
theorem triplePointKnot_apply (i : Fin 1) (t : ℝ) : triplePointKnot i t =
    !₂[Real.cos (2 * t) + Real.cos t, Real.sin (2 * t) - Real.sin t, Real.sin t] := rfl

/-- At most three points of the knot lie on one vertical line. -/
theorem encard_triplePointKnot_le (a b : ℝ) :
    {p ∈ triplePointKnot.carrier | p 0 = a ∧ p 1 = b}.encard ≤ 3 := by
  let P : Cubic ℝ := ⟨4, 0, 2 * a - 3, -b⟩
  have hinj : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
      {p ∈ triplePointKnot.carrier | p 0 = a ∧ p 1 = b} := by
    rintro p ⟨-, hp0, hp1⟩ q ⟨-, hq0, hq1⟩ h
    ext k
    fin_cases k
    · exact hp0.trans hq0.symm
    · exact hp1.trans hq1.symm
    · exact h
  rw [← hinj.encard_image]
  have hsub : (fun p : EuclideanSpace ℝ (Fin 3) => p 2) ''
      {p ∈ triplePointKnot.carrier | p 0 = a ∧ p 1 = b} ⊆ P.roots.toFinset := by
    rintro _ ⟨p, ⟨hp, hp0, hp1⟩, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp
    have h0 : Real.cos (2 * t) + Real.cos t = a := hp0
    have h1 : Real.sin (2 * t) - Real.sin t = b := hp1
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero (four_ne_zero (α := ℝ)))]
    show 4 * Real.sin t ^ 3 + 0 * Real.sin t ^ 2 + (2 * a - 3) * Real.sin t + -b = 0
    rw [← h0, ← h1, Real.cos_two_mul, Real.sin_two_mul, Real.cos_sq']
    ring
  calc _ ≤ (P.roots.toFinset : Set ℝ).encard := Set.encard_le_encard hsub
    _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ 3 := by exact_mod_cast Cubic.card_roots_le

/-- The unit circle at the height `i`. -/
def levelCircle (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin t, (i : ℝ)]

/-- The circle is a smooth curve. -/
theorem contDiff_levelCircle (i : Fin 3) : ContDiff ℝ ∞ (levelCircle i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

/-- The circle has period `2π`. -/
theorem periodic_levelCircle (i : Fin 3) : Function.Periodic (levelCircle i) (2 * Real.pi) := by
  intro t
  simp only [levelCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the circle vanishes nowhere. -/
theorem deriv_levelCircle_ne_zero (i : Fin 3) (t : ℝ) : deriv (levelCircle i) t ≠ 0 := by
  have h : HasDerivAt (levelCircle i)
      (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro k
    fin_cases k
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
    · exact hasDerivAt_const t _
  rw [h.deriv]
  intro h0
  have h1 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Three circles, one above the other: the unit circles at the heights `0`, `1` and `2`. -/
def threeCircles : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Knot.Link.ofContDiff levelCircle contDiff_levelCircle periodic_levelCircle
    deriv_levelCircle_ne_zero fun i j s t h => by
      have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
      have h2 : (i : ℝ) = (j : ℝ) := congrFun (congrArg WithLp.ofLp h) 2
      exact ⟨Fin.ext (by exact_mod_cast h2), Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩

/-- The points of the three circles. -/
theorem threeCircles_apply (i : Fin 3) (t : ℝ) :
    threeCircles i t = !₂[Real.cos t, Real.sin t, (i : ℝ)] := rfl

end Published3
