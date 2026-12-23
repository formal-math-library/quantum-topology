/-
Closed curves with double points as maps of the circle: the double points of a singular link
with one component, the figure-eight, a circle run through twice, and a map with a jump.
-/
import Canon.Lemmas.Knot.BasicSingularKnots
import Canon.Lemmas.Knot.SingularKnotOfDoublePoints
import Canon.Lemmas.Manifold.DoublePointCurve

/-!
# Closed curves with double points as maps of the circle

A periodic curve `γ` gives the map `Manifold.circleDescent γ` of the unit circle.  This file
collects what is needed to test notions of singular knots on such maps.

## Main definitions and results

* `Knot.MarkedSingularLink.isDoublePoint_circleDescent_iff`: the double points of the map of the
  circle given by a singular link `K` with one component are the images of the pairs
  `K.branch j`.
* `Knot.MarkedSingularLink.ncard_isDoublePoint_circleDescent`: there are exactly `k` of them.
* `Knot.lemniscateKnot`: the plane figure-eight curve as a singular link with one double point.
* `Knot.doubledCircleCurve`: the plane unit circle run through twice, a closed curve with nowhere
  vanishing derivative that meets itself tangentially at every point.
* `Knot.jumpMap`: a map of the circle to `ℝ³` with two values, which is not continuous.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### The double points of a singular link with one component -/

namespace MarkedSingularLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- **The double points of a singular knot.**  The double points of the map of the circle
given by a singular link `K` with one component are the common images of the pairs of
parameters `K.branch j`. -/
theorem isDoublePoint_circleDescent_iff (K : MarkedSingularLink 𝓘(ℝ, F) F 1 k) (p : F) :
    Manifold.IsDoublePoint (𝓡 1) (Manifold.circleDescent (K 0)) p ↔
      ∃ j : Fin k, K 0 (K.branch j true).2 = p := by
  rw [Manifold.isDoublePoint_circleDescent_iff (K.contDiff 0) (K.periodic 0)]
  constructor
  · rintro ⟨s, t, hst, hs, ht, -, -⟩
    obtain ⟨j, b, h1, -⟩ := K.exists_branch_of_eq (p := (0, s)) (q := (0, t)) (hs.trans ht.symm)
      fun h => hst h.2
    refine ⟨j, ?_⟩
    have h2 := K.apply_eq_of_sameParam h1
    have h3 : K (K.branch j b).1 (K.branch j b).2 = p := h2.symm.trans hs
    have h4 : K (K.branch j true).1 (K.branch j true).2 = p := by
      cases b
      · exact (K.apply_branch j).trans h3
      · exact h3
    rwa [Subsingleton.elim (K.branch j true).1 0] at h4
  · rintro ⟨j, rfl⟩
    have h0 : ∀ b, (K.branch j b).1 = 0 := fun b => Subsingleton.elim _ _
    have hb := K.apply_branch j
    rw [h0 true, h0 false] at hb
    refine ⟨(K.branch j true).2, (K.branch j false).2, fun h => ?_, rfl, hb.symm,
      fun r hr => ?_, ?_⟩
    · exact K.not_sameParam_branch j ⟨Subsingleton.elim _ _, h⟩
    · have h1 := K.sameParam_or_of_eq (p := (0, r)) (q := (0, (K.branch j true).2))
        (r := (0, (K.branch j false).2)) hr (hr.trans hb)
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1.2
      · exact Or.inr h1.2
      · exact absurd (show SameParam (K.branch j true) (K.branch j false) from
          ⟨Subsingleton.elim _ _, h1.2⟩) (K.not_sameParam_branch j)
    · have h1 := K.linearIndependent_deriv j
      rwa [h0 true, h0 false] at h1

/-- The map of the circle given by a singular link with one component and `k` double points
has exactly `k` double points. -/
theorem ncard_isDoublePoint_circleDescent (K : MarkedSingularLink 𝓘(ℝ, F) F 1 k) :
    {p | Manifold.IsDoublePoint (𝓡 1) (Manifold.circleDescent (K 0)) p}.ncard = k := by
  have h1 : {p | Manifold.IsDoublePoint (𝓡 1) (Manifold.circleDescent (K 0)) p} =
      Set.range fun j : Fin k => K 0 (K.branch j true).2 := by
    ext p
    rw [Set.mem_ofPred_eq, K.isDoublePoint_circleDescent_iff, Set.mem_range]
  have h2 : Function.Injective fun j : Fin k => K 0 (K.branch j true).2 := by
    intro j j' h
    have h0 : ∀ j, (K.branch j true).1 = 0 := fun j => Subsingleton.elim _ _
    have h3 : K (K.branch j true).1 (K.branch j true).2 =
        K (K.branch j' true).1 (K.branch j' true).2 := by
      rw [h0 j, h0 j']; exact h
    exact K.apply_branch_eq_iff.1 h3
  rw [h1, Set.ncard_range_of_injective h2, Nat.card_fin]

end MarkedSingularLink

/-! ### The figure-eight curve -/

/-- The plane figure-eight curve `t ↦ (sin t, sin t cos t, 0)` as a singular link with one
component and one double point, the origin, with preimages `0` and `π`. -/
def lemniscateKnot : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1 1 :=
  MarkedSingularLink.ofContDiff (fun _ => lemniscateCurve) lemniscateBranch
    (fun _ => contDiff_lemniscateCurve) (fun _ => deriv_lemniscateCurve_ne_zero)
    lemniscateCurve_eq_iff_branch lemniscateBranch_injective lemniscateCurve_transversal

/-- The figure-eight curve is at the origin at the parameter `0`. -/
theorem lemniscateCurve_zero : lemniscateCurve 0 = 0 := by
  ext i
  fin_cases i <;> simp [lemniscateCurve]

/-! ### The circle run through twice -/

/-- The plane unit circle run through twice: `t ↦ (cos 2t, sin 2t, 0)`. -/
def doubledCircleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := unknotCurve (2 * t)

/-- The doubled circle is a smooth curve. -/
theorem contDiff_doubledCircleCurve : ContDiff ℝ ∞ doubledCircleCurve :=
  contDiff_unknotCurve.comp (contDiff_const.mul contDiff_id)

/-- The doubled circle has period `2π`. -/
theorem periodic_doubledCircleCurve : Function.Periodic doubledCircleCurve (2 * Real.pi) := by
  intro t
  have h : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  simp only [doubledCircleCurve, h]
  rw [periodic_unknotCurve, periodic_unknotCurve]

/-- The velocity of the doubled circle at `t` is `(-2 sin 2t, 2 cos 2t, 0)`. -/
theorem hasDerivAt_doubledCircleCurve (t : ℝ) : HasDerivAt doubledCircleCurve
    (!₂[-(2 * Real.sin (2 * t)), 2 * Real.cos (2 * t), 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_cos_mul 2 t
  · exact hasDerivAt_sin_mul 2 t
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of the doubled circle vanishes nowhere. -/
theorem deriv_doubledCircleCurve_ne_zero (t : ℝ) : deriv doubledCircleCurve t ≠ 0 := by
  rw [(hasDerivAt_doubledCircleCurve t).deriv]
  intro h
  have h0 : -(2 * Real.sin (2 * t)) = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 2 * Real.cos (2 * t) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  nlinarith [Real.sin_sq_add_cos_sq (2 * t)]

/-- The doubled circle is at the same point at the parameters `0` and `π`. -/
theorem doubledCircleCurve_zero_eq_pi : doubledCircleCurve 0 = doubledCircleCurve Real.pi := by
  simp [doubledCircleCurve, unknotCurve]

/-- The doubled circle has the same velocity at the parameters `0` and `π`. -/
theorem deriv_doubledCircleCurve_zero_eq_pi :
    deriv doubledCircleCurve 0 = deriv doubledCircleCurve Real.pi := by
  rw [(hasDerivAt_doubledCircleCurve 0).deriv, (hasDerivAt_doubledCircleCurve Real.pi).deriv]
  simp

/-- The parameters `0` and `π` do not differ by a multiple of `2π`. -/
theorem not_exists_zero_sub_pi : ¬ ∃ m : ℤ, (0 : ℝ) - Real.pi = m * (2 * Real.pi) := by
  rintro ⟨m, hm⟩
  apply pi_ne_int_mul_two_pi (-m)
  push_cast
  linarith

/-! ### A map with a jump -/

/-- A parameter strictly between `0` and `2π` is not sent to the point `1` of the circle. -/
theorem circleExp_ne_one {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * Real.pi) : Circle.exp t ≠ 1 := by
  intro h
  rw [← Circle.exp_zero] at h
  obtain ⟨m, hm⟩ := (Manifold.circleExp_eq_iff_sub t 0).1 h
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < m := by
    by_contra hc
    push Not at hc
    nlinarith
  have h4 : (1 : ℝ) ≤ m := by exact_mod_cast Int.cast_pos.1 h3
  nlinarith

open Classical in
/-- The map of the circle to `ℝ³` with the value `(1, 0, 0)` at the point `1` and the value `0`
elsewhere. -/
def jumpMap (z : Circle) : EuclideanSpace ℝ (Fin 3) := if z = 1 then !₂[1, 0, 0] else 0

/-- The map `jumpMap` is not injective: it vanishes at `exp (i π)` and at `exp (i π / 2)`. -/
theorem not_injective_jumpMap : ¬ Function.Injective jumpMap := by
  intro h
  have hpi := Real.pi_pos
  have h1 : Circle.exp Real.pi ≠ 1 := circleExp_ne_one hpi (by linarith)
  have h2 : Circle.exp (Real.pi / 2) ≠ 1 := circleExp_ne_one (by linarith) (by linarith)
  have h3 : Circle.exp Real.pi = Circle.exp (Real.pi / 2) := h (by simp [jumpMap, h1, h2])
  obtain ⟨m, hm⟩ := (Manifold.circleExp_eq_iff_sub _ _).1 h3
  have h5 : (1 / 2 - 2 * (m : ℝ)) * Real.pi = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · have h7 : ((4 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h8 : (4 * m : ℤ) = 1 := by exact_mod_cast h7
    omega
  · exact hpi.ne' h6

/-- The map `jumpMap` is not continuous: along `t ↦ exp (i t)` it is `0` for small `t > 0` and
`(1, 0, 0)` at `t = 0`. -/
theorem not_continuous_jumpMap : ¬ Continuous jumpMap := by
  intro h
  have hg : Continuous (jumpMap ∘ Circle.exp) := h.comp Circle.exp.continuous
  have h1 : Filter.Tendsto (jumpMap ∘ Circle.exp) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((jumpMap ∘ Circle.exp) 0)) := hg.continuousWithinAt.tendsto
  have h2 : Filter.Tendsto (jumpMap ∘ Circle.exp) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) (2 * Real.pi) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT Real.two_pi_pos
    filter_upwards [hmem] with t ht
    have h3 : Circle.exp t ≠ 1 := circleExp_ne_one ht.1 ht.2
    simp [jumpMap, h3]
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : (jumpMap ∘ Circle.exp) 0 = !₂[1, 0, 0] := by simp [jumpMap]
  rw [h4] at h3
  have h5 : (1 : ℝ) = 0 := congrFun (congrArg WithLp.ofLp h3) 0
  exact one_ne_zero h5

end Knot
