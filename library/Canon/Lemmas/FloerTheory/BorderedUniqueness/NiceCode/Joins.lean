/-
Plane curves that turn from one ray to another near the origin.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.BorderedFloer.Gluing.Arcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.AngleMap
import Canon.Lemmas.Tangle.StrandLinking

/-!
# Joins of two rays

A regular simple curve that comes in along one ray, turns inside the disc of radius `1/4` and
goes out along another one, staying off the disc of radius `1/16`.

## Main definitions

* `FloerTheory.BorderedUniqueness.NiceCode.joinPath`: the curve, by its signed radius.
-/

open Set Filter Topology MonotoneInterpolation
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

/-- The distance of the join from the origin at the signed radius `u`. -/
def joinRadius (u : ℝ) : ℝ :=
  switch (1 / 8) (1 / 4) u * u + switch (1 / 8) (1 / 4) (-u) * -u +
    (1 - switch (1 / 8) (1 / 4) u - switch (1 / 8) (1 / 4) (-u)) * (1 / 8)

/-- The direction of the join at the signed radius `u`. -/
def joinAngle (a b u : ℝ) : ℝ := a + switch (-(1 / 4)) (1 / 4) u * (b - a)

/-- The join of the rays of angles `a` and `b`. -/
def joinPath (a b u : ℝ) : ℂ := polar (joinRadius u) (joinAngle a b u)

theorem contDiff_joinRadius : ContDiff ℝ ∞ joinRadius := by
  have h := contDiff_switch (1 / 8) (1 / 4)
  have hn : ContDiff ℝ ∞ fun u : ℝ => switch (1 / 8) (1 / 4) (-u) := h.comp contDiff_neg
  exact ((h.mul contDiff_id).add (hn.mul contDiff_neg)).add
    (((contDiff_const.sub h).sub hn).mul contDiff_const)

theorem contDiff_joinAngle (a b : ℝ) : ContDiff ℝ ∞ (joinAngle a b) :=
  contDiff_const.add ((contDiff_switch _ _).mul contDiff_const)

/-- Beyond a quarter the radius is the size of the parameter. -/
theorem joinRadius_of_le_abs {u : ℝ} (hu : 1 / 4 ≤ |u|) : joinRadius u = |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hu ⊢
    simp only [joinRadius, switch_of_ge (show (1 / 8 : ℝ) < 1 / 4 by norm_num) hu,
      switch_of_le (show (1 / 8 : ℝ) < 1 / 4 by norm_num) (show -u ≤ 1 / 8 by linarith)]
    ring
  · rw [abs_of_nonpos h] at hu ⊢
    simp only [joinRadius, switch_of_ge (show (1 / 8 : ℝ) < 1 / 4 by norm_num) hu,
      switch_of_le (show (1 / 8 : ℝ) < 1 / 4 by norm_num) (show u ≤ 1 / 8 by linarith)]
    ring

/-- The radius is at least an eighth and, short of a quarter, at most a quarter. -/
theorem joinRadius_bounds (u : ℝ) :
    1 / 8 ≤ joinRadius u ∧ (|u| ≤ 1 / 4 → joinRadius u ≤ 1 / 4) := by
  wlog h : 0 ≤ u generalizing u with H
  · have he : joinRadius (-u) = joinRadius u := by simp only [joinRadius, neg_neg]; ring
    obtain ⟨h1, h2⟩ := H (-u) (by linarith [not_le.1 h])
    rw [abs_neg] at h2
    rw [← he]
    exact ⟨h1, h2⟩
  have hs : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  have hL : switch (1 / 8) (1 / 4) (-u) = 0 := switch_of_le hs (by linarith)
  have h0 := switch_nonneg (1 / 8) (1 / 4) u
  have h1 := switch_le_one (1 / 8) (1 / 4) u
  rw [abs_of_nonneg h]
  simp only [joinRadius, hL, zero_mul, add_zero, sub_zero]
  rcases le_total u (1 / 8) with h8 | h8
  · rw [switch_of_le hs h8]
    norm_num
  · exact ⟨by nlinarith, fun h4 => by nlinarith⟩

theorem joinRadius_pos (u : ℝ) : 0 < joinRadius u := by linarith [(joinRadius_bounds u).1]

/-- On the left the join is the first ray. -/
theorem joinPath_of_le (a b : ℝ) {u : ℝ} (hu : u ≤ -(1 / 4)) :
    joinPath a b u = polar (-u) a := by
  rw [joinPath, joinAngle, switch_of_le (by norm_num) hu, zero_mul, add_zero,
    joinRadius_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith)]

/-- On the right it is the second ray. -/
theorem joinPath_of_ge (a b : ℝ) {u : ℝ} (hu : 1 / 4 ≤ u) : joinPath a b u = polar u b := by
  rw [joinPath, joinAngle, switch_of_ge (by norm_num) hu, one_mul, add_sub_cancel,
    joinRadius_of_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith)]

theorem norm_joinPath (a b u : ℝ) : ‖joinPath a b u‖ = joinRadius u :=
  norm_polar (joinRadius_pos u).le _

/-- Inside a radius the join stays inside it. -/
theorem norm_joinPath_lt (a b : ℝ) {u ρ : ℝ} (hρ : 1 / 4 < ρ) (hu : |u| < ρ) :
    ‖joinPath a b u‖ < ρ := by
  rw [norm_joinPath]
  rcases le_total |u| (1 / 4) with h | h
  · exact ((joinRadius_bounds u).2 h).trans_lt hρ
  · rwa [joinRadius_of_le_abs h]

/-- The direction lies between the two. -/
theorem joinAngle_mem (a b u : ℝ) : joinAngle a b u ∈ uIcc a b := by
  have h0 := switch_nonneg (-(1 / 4)) (1 / 4) u
  have h1 := switch_le_one (-(1 / 4)) (1 / 4) u
  simp only [joinAngle, mem_uIcc]
  rcases le_total a b with h | h
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩

/-- Directions in the turn before the basepoint determine the angle. -/
theorem uIcc_subset_turn {a b : ℝ} (ha : a ∈ Ioo (-(2 * π)) 0) (hb : b ∈ Ioo (-(2 * π)) 0) :
    uIcc a b ⊆ Ioo (-(2 * π)) 0 :=
  Set.OrdConnected.uIcc_subset ordConnected_Ioo ha hb

/-- Two points at positive radius with angles in the turn before the basepoint. -/
theorem eq_of_polar_eq {r r' φ φ' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hφ : φ ∈ Ioo (-(2 * π)) 0) (hφ' : φ' ∈ Ioo (-(2 * π)) 0)
    (h : polar r φ = polar r' φ') : r = r' ∧ φ = φ' := by
  obtain ⟨h1, k, hk⟩ := (polar_eq_iff hr hr').1 h
  obtain rfl : k = 0 := by
    have h2 : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := by
      constructor <;> nlinarith [hφ.1, hφ.2, hφ'.1, hφ'.2, Real.pi_pos]
    have h3 : (-1 : ℤ) < k := by exact_mod_cast h2.1
    have h4 : k < (1 : ℤ) := by exact_mod_cast h2.2
    omega
  exact ⟨h1, by simpa using hk⟩

/-- The join of two different directions is injective. -/
theorem joinPath_injective {a b : ℝ} (ha : a ∈ Ioo (-(2 * π)) 0) (hb : b ∈ Ioo (-(2 * π)) 0)
    (hab : a ≠ b) : Function.Injective (joinPath a b) := by
  intro u v h
  obtain ⟨hR, hA⟩ := eq_of_polar_eq (joinRadius_pos u) (joinRadius_pos v)
    (uIcc_subset_turn ha hb (joinAngle_mem a b u)) (uIcc_subset_turn ha hb (joinAngle_mem a b v)) h
  have hs : switch (-(1 / 4)) (1 / 4) u = switch (-(1 / 4)) (1 / 4) v :=
    mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel hA)
  by_contra hne
  wlog hlt : u < v generalizing u v with H
  · exact H h.symm hR.symm hA.symm hs.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  rcases le_or_gt v (-(1 / 4)) with hv | hv
  · rw [joinRadius_of_le_abs (by rw [abs_of_nonpos] <;> linarith),
      joinRadius_of_le_abs (by rw [abs_of_nonpos] <;> linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hR
    linarith
  rcases le_or_gt (1 / 4) u with hu | hu
  · rw [joinRadius_of_le_abs (by rw [abs_of_nonneg] <;> linarith),
      joinRadius_of_le_abs (by rw [abs_of_nonneg] <;> linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hR
    linarith
  have key : ∀ x : ℝ, switch (-(1 / 4)) (1 / 4) x = Real.smoothTransition (2 * x + 1 / 2) :=
    fun x => by rw [switch]; congr 1; ring
  have h1 := monotone_switch (show (-(1 / 4) : ℝ) < 1 / 4 by norm_num)
    (le_max_left u (-(1 / 4) : ℝ))
  have h2 := monotone_switch (show (-(1 / 4) : ℝ) < 1 / 4 by norm_num)
    (min_le_left v (1 / 4 : ℝ))
  have h3 : switch (-(1 / 4)) (1 / 4) (max u (-(1 / 4))) <
      switch (-(1 / 4)) (1 / 4) (min v (1 / 4)) := by
    rw [key, key]
    refine Real.smoothTransition_lt_of_lt ?_ ?_ ?_
    · linarith [le_max_right u (-(1 / 4) : ℝ)]
    · linarith [min_le_right v (1 / 4 : ℝ)]
    · have : max u (-(1 / 4)) < min v (1 / 4) :=
        max_lt (lt_min hlt hu) (lt_min hv (by norm_num))
      linarith
  linarith

/-- The join is regular. -/
theorem joinPath_regular {a b : ℝ} (hab : a ≠ b) (u : ℝ) :
    ContDiffAt ℝ ∞ (joinPath a b) u ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (joinPath a b) u ≠ 0 := by
  have hR := contDiff_joinRadius.contDiffAt (x := u)
  have hA := (contDiff_joinAngle a b).contDiffAt (x := u)
  by_cases hu : |u| < 1 / 4
  · -- in the middle the direction moves
    have hI : 2 * u + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [(abs_lt.1 hu).1, (abs_lt.1 hu).2]
    obtain ⟨d, hd, hdd⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition hI.1 hI.2
    have hA' : HasDerivAt (joinAngle a b) (d * 2 * (b - a)) u := by
      have h1 : HasDerivAt (fun x : ℝ => Real.smoothTransition (2 * x + 1 / 2)) (d * 2) u :=
        HasDerivAt.comp (h₂ := Real.smoothTransition) (h := fun x : ℝ => 2 * x + 1 / 2) u hdd
          ((by simpa using (hasDerivAt_id u).const_mul 2 :
            HasDerivAt (fun x : ℝ => 2 * x) 2 u).add_const (1 / 2))
      refine ((h1.mul_const (b - a)).const_add a).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_)
      simp only [joinAngle, switch]
      congr 3
      ring
    refine ⟨(Complex.ofRealCLM.contDiff.contDiffAt.comp u hR).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp u hA).mul contDiffAt_const).cexp, ?_⟩
    refine Surface.CircleImmersion.mfderiv_ne_zero_of_hasDerivAt
      (((hR.differentiableAt (by simp)).hasDerivAt.ofReal_comp).mul
        ((hA'.ofReal_comp.mul_const Complex.I).cexp)) fun h => ?_
    have h2 : ((deriv joinRadius u : ℝ) + (joinRadius u * (d * 2 * (b - a)) : ℝ) * Complex.I) *
        Complex.exp ((joinAngle a b u : ℂ) * Complex.I) = 0 := by
      push_cast at h ⊢
      linear_combination h
    have h3 := congrArg Complex.im ((mul_eq_zero.1 h2).resolve_right (Complex.exp_ne_zero _))
    simp [(joinRadius_pos u).ne', hd.ne', sub_ne_zero.2 hab.symm] at h3
  · refine BorderedFloer.Gluing.polar_regular hA hR fun hd => ?_
    have hu' := not_lt.1 hu
    have hD : HasDerivAt joinRadius 0 u := hd ▸ (hR.differentiableAt (by simp)).hasDerivAt
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h] at hu'
      have h1 : HasDerivWithinAt joinRadius 1 (Ici u) u :=
        (hasDerivWithinAt_id u _).congr (fun x hx => by
          have hx' : 1 / 4 ≤ x := hu'.trans hx
          rw [joinRadius_of_le_abs (by rw [abs_of_nonneg] <;> linarith),
            abs_of_nonneg (by linarith)]
          rfl) (by
          rw [joinRadius_of_le_abs (by rw [abs_of_nonneg] <;> linarith), abs_of_nonneg h]
          rfl)
      exact zero_ne_one ((uniqueDiffWithinAt_Ici u).eq_deriv _ hD.hasDerivWithinAt h1)
    · rw [abs_of_nonpos h] at hu'
      have h1 : HasDerivWithinAt joinRadius (-1) (Iic u) u :=
        ((hasDerivWithinAt_id u _).neg).congr (fun x hx => by
          have hx' : x ≤ -(1 / 4) := le_trans hx (by linarith)
          rw [joinRadius_of_le_abs (by rw [abs_of_nonpos] <;> linarith),
            abs_of_nonpos (by linarith)]
          rfl) (by
          rw [joinRadius_of_le_abs (by rw [abs_of_nonpos] <;> linarith), abs_of_nonpos h]
          rfl)
      have h0 := (uniqueDiffWithinAt_Iic u).eq_deriv _ hD.hasDerivWithinAt h1
      norm_num at h0

end FloerTheory.BorderedUniqueness.NiceCode
