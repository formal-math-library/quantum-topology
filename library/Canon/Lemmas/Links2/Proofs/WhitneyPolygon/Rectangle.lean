import Canon.Lemmas.FloerAnalysis.TRI.RectangleClass
import Canon.Published2.WhitneyPolygon.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Rectangles are Whitney polygons with four sides

The proofs about holomorphic rectangles write a rectangle as a map of the closed unit disc with the
vertices `-i` and `i` and two vertices on the left half of the circle, at the heights `l < m`.
These are the official Whitney polygons with four sides, in the polygon with these four vertices.

## Main results

* `rectanglePolygon`: the four vertices as the vertices of an official polygon.
* `boundaryIn_rectangleBoundary_iff`: the rectangles are the official Whitney polygons.
* `rectangleClassEquiv`: their homotopy classes are the official ones.
-/

open Metric Set FloerAnalysis Published2

namespace Published2.Links.WhitneyPolygon

/-- The polygon with the vertices `i`, `-i` and the two points of the left half of the circle at the
heights `l` and `m`, in clockwise order. -/
noncomputable def rectanglePolygon {l m : ℝ} (hl : -1 < l) (hlm : l < m) (hm : m < 1) :
    PolygonVertices 3 where
  angle := ![Real.pi / 2, -(Real.pi / 2), -Real.pi - Real.arcsin l, -Real.pi - Real.arcsin m,
    -(3 * Real.pi / 2)]
  strictAnti_angle := by
    have h1 := Real.neg_pi_div_two_lt_arcsin.2 hl
    have h2 := Real.arcsin_lt_arcsin hl.le hlm hm.le
    have h3 := Real.arcsin_lt_pi_div_two.2 hm
    have hpi := Real.pi_pos
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i <;> simp <;> linarith
  angle_last := by
    change -(3 * Real.pi / 2) = Real.pi / 2 - 2 * Real.pi
    ring

/-- A point of the right half of the circle, from its height. -/
theorem eq_exp_of_re_nonneg {ζ : ℂ} (h : ‖ζ‖ = 1) (hr : 0 ≤ ζ.re) :
    ζ = Complex.exp ((Real.arcsin ζ.im : ℝ) * Complex.I) := by
  have hi := abs_le.1 ((Complex.abs_im_le_norm ζ).trans_eq h)
  have hs : 1 - ζ.im ^ 2 = ζ.re ^ 2 := by
    have := Complex.sq_norm ζ
    rw [Complex.normSq_apply, h] at this
    linarith
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin, hs, Real.sqrt_sq hr]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hi.1 hi.2]

/-- A point of the left half of the circle, from its height. -/
theorem eq_exp_of_re_nonpos {ζ : ℂ} (h : ‖ζ‖ = 1) (hr : ζ.re ≤ 0) :
    ζ = Complex.exp ((-Real.pi - Real.arcsin ζ.im : ℝ) * Complex.I) := by
  have h1 := eq_exp_of_re_nonneg (ζ := -(starRingEnd ℂ ζ)) (by simpa using h) (by simpa using hr)
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  simp only [Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h2 h3
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, ← Real.cos_neg, neg_sub, sub_neg_eq_add, Real.cos_add_pi]
    linarith
  · rw [Complex.exp_ofReal_mul_I_im, ← neg_neg (Real.sin _), ← Real.sin_neg, neg_sub,
      sub_neg_eq_add, Real.sin_add_pi, neg_neg]
    exact h3

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X} {l m : ℝ}

/-- The rectangles of the proofs with left vertices at the heights `l < m` are the official Whitney
polygons with four sides in the polygon with these vertices, which connect the points `x`, `y`, `z`
and `v`. -/
theorem boundaryIn_rectangleBoundary_iff (hl : -1 < l) (hlm : l < m) (hm : m < 1)
    (u : C(closedBall (0 : ℂ) 1, X)) :
    BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u ↔
      IsWhitneyPolygon (rectanglePolygon hl hlm hm) ![Ta, Tb, Tc, Td] ![x, y, z] v u := by
  have hl' := Real.neg_pi_div_two_lt_arcsin.2 hl
  have hlm' := Real.arcsin_lt_arcsin hl.le hlm hm.le
  have hm' := Real.arcsin_lt_pi_div_two.2 hm
  have hsl := Real.sin_arcsin hl.le (hlm.trans hm).le
  have hsm := Real.sin_arcsin (hl.trans hlm).le hm.le
  have hpi := Real.pi_pos
  constructor
  · intro h
    have hc (t : ℝ) (ζ : closedBall (0 : ℂ) 1) (e : (ζ : ℂ) = Complex.exp (t * Complex.I)) :
        u ζ ∈ rectangleBoundary l m Ta Tb Tc Td x y z v ζ ∧ (ζ : ℂ).re = Real.cos t ∧
          (ζ : ℂ).im = Real.sin t :=
      ⟨h ζ (by rw [e, Complex.norm_exp_ofReal_mul_I]), by rw [e, Complex.exp_ofReal_mul_I_re],
        by rw [e, Complex.exp_ofReal_mul_I_im]⟩
    have hleft (s : ℝ) (hs : s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
        Real.cos (-Real.pi - s) ≤ 0 ∧ Real.sin (-Real.pi - s) = Real.sin s := by
      rw [← Real.cos_neg, ← neg_neg (Real.sin _), ← Real.sin_neg, neg_sub, sub_neg_eq_add,
        Real.cos_add_pi, Real.sin_add_pi, neg_neg]
      exact ⟨neg_nonpos.2 (Real.cos_nonneg_of_mem_Icc hs), rfl⟩
    have hside (t : ℝ) (ζ : closedBall (0 : ℂ) 1) (e : (ζ : ℂ) = Complex.exp (t * Complex.I))
        {a b : ℝ} (ha : -(Real.pi / 2) ≤ a) (hb : b ≤ Real.pi / 2)
        (ht : t ∈ Icc (-Real.pi - b) (-Real.pi - a)) :
        u ζ ∈ rectangleBoundary l m Ta Tb Tc Td x y z v ζ ∧ (ζ : ℂ).re ≤ 0 ∧
          Real.sin a ≤ (ζ : ℂ).im ∧ (ζ : ℂ).im ≤ Real.sin b := by
      obtain ⟨hB, hre, him⟩ := hc t ζ e
      have h1 : a ≤ -Real.pi - t := by linarith [ht.2]
      have h2 : -Real.pi - t ≤ b := by linarith [ht.1]
      have h3 := hleft (-Real.pi - t) ⟨ha.trans h1, h2.trans hb⟩
      rw [sub_sub_cancel] at h3
      rw [hre, him, h3.2]
      exact ⟨hB, h3.1, Real.sin_le_sin_of_le_of_le_pi_div_two ha (h2.trans hb) h1,
        Real.sin_le_sin_of_le_of_le_pi_div_two (ha.trans h1) hb h2⟩
    refine ⟨fun ζ e => ?_, fun i ζ e => ?_, fun j t ht ζ e => ?_⟩
    · obtain ⟨hB, hre, him⟩ := hc (Real.pi / 2) ζ e
      exact hB.2.2.2.1 (Complex.ext (by simp [hre]) (by simp [him]))
    · fin_cases i
      · obtain ⟨hB, hre, him⟩ := hc (-(Real.pi / 2)) ζ e
        exact hB.1 (Complex.ext (by simp [hre]) (by simp [him]))
      · obtain ⟨hB, hre, h3, h4⟩ := hside _ ζ e hl'.le (hlm'.trans hm').le ⟨le_rfl, le_rfl⟩
        exact hB.2.1 hre (le_antisymm (h4.trans_eq hsl) (hsl.symm.trans_le h3))
      · obtain ⟨hB, hre, h3, h4⟩ := hside _ ζ e (hl'.trans hlm').le hm'.le ⟨le_rfl, le_rfl⟩
        exact hB.2.2.1 hre (le_antisymm (h4.trans_eq hsm) (hsm.symm.trans_le h3))
    · fin_cases j
      · obtain ⟨hB, hre, him⟩ := hc t ζ e
        exact hB.2.2.2.2.1 (hre.symm ▸ Real.cos_nonneg_of_mem_Icc ht)
      · obtain ⟨hB, hre, -, h4⟩ := hside t ζ e le_rfl (hlm'.trans hm').le
          ⟨ht.1, ht.2.trans_eq (by change -(Real.pi / 2) = _; ring)⟩
        exact hB.2.2.2.2.2.1 hre (h4.trans_eq hsl)
      · obtain ⟨hB, hre, h3, h4⟩ := hside t ζ e hl'.le hm'.le ht
        exact hB.2.2.2.2.2.2.1 hre (hsl.symm.trans_le h3) (h4.trans_eq hsm)
      · obtain ⟨hB, hre, h3, -⟩ := hside t ζ e (hl'.trans hlm').le le_rfl
          ⟨(by ring : -Real.pi - Real.pi / 2 = -(3 * Real.pi / 2)).trans_le ht.1, ht.2⟩
        exact hB.2.2.2.2.2.2.2 hre (hsm.symm.trans_le h3)
  · rintro ⟨h0, h1, h2⟩ ζ hζ
    have hi := abs_le.1 ((Complex.abs_im_le_norm (ζ : ℂ)).trans_eq hζ)
    refine ⟨fun e => h1 0 ζ ?_, fun hr e => h1 1 ζ ?_, fun hr e => h1 2 ζ ?_, fun e => h0 ζ ?_,
      fun hr => h2 0 (Real.arcsin (ζ : ℂ).im) ?_ ζ (eq_exp_of_re_nonneg hζ hr),
      fun hr h => h2 1 (-Real.pi - Real.arcsin (ζ : ℂ).im) ?_ ζ (eq_exp_of_re_nonpos hζ hr),
      fun hr h h' => h2 2 (-Real.pi - Real.arcsin (ζ : ℂ).im) ?_ ζ (eq_exp_of_re_nonpos hζ hr),
      fun hr h => h2 3 (-Real.pi - Real.arcsin (ζ : ℂ).im) ?_ ζ (eq_exp_of_re_nonpos hζ hr)⟩
    · have h := eq_exp_of_re_nonneg hζ (by simp [e])
      rwa [show (ζ : ℂ).im = -1 by simp [e], Real.arcsin_neg_one] at h
    · exact e ▸ eq_exp_of_re_nonpos hζ hr
    · exact e ▸ eq_exp_of_re_nonpos hζ hr
    · exact e.trans (Complex.ext (by simp [rectanglePolygon]) (by simp [rectanglePolygon]))
    · exact Real.arcsin_mem_Icc _
    · have := Real.neg_pi_div_two_le_arcsin (ζ : ℂ).im
      exact ⟨sub_le_sub_left (Real.monotone_arcsin h) _,
        (by linarith : -Real.pi - Real.arcsin (ζ : ℂ).im ≤ -(Real.pi / 2))⟩
    · exact ⟨sub_le_sub_left (Real.monotone_arcsin h') _,
        sub_le_sub_left (Real.monotone_arcsin h) _⟩
    · have := Real.arcsin_le_pi_div_two (ζ : ℂ).im
      exact ⟨(by linarith : -(3 * Real.pi / 2) ≤ -Real.pi - Real.arcsin (ζ : ℂ).im),
        sub_le_sub_left (Real.monotone_arcsin h) _⟩

/-- The homotopy classes of rectangles of the proofs are the official homotopy classes of Whitney
polygons with four sides, the left vertices being at the heights `-1/2` and `1/2`.  The class of a
map goes to the class of the same map. -/
def rectangleClassEquiv (Ta Tb Tc Td : Set X) (x y z v : X) :
    RectangleClass Ta Tb Tc Td x y z v ≃
      PolygonClass (rectanglePolygon (l := -1 / 2) (m := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num)) ![Ta, Tb, Tc, Td] ![x, y, z] v :=
  Quot.congr (Equiv.subtypeEquivRight fun u => boundaryIn_rectangleBoundary_iff _ _ _ u)
    fun u u' => iff_of_eq (congrArg (ContinuousMap.HomotopicWith u.1 u'.1)
      (funext fun w => propext (boundaryIn_rectangleBoundary_iff _ _ _ w)))

end Published2.Links.WhitneyPolygon
