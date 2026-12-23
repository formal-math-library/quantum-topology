import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.GaussDiagram.Formula.KinkCurve
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# A kink on a long line

The long knots used as examples: the curve with one kink, its two branches at different heights,
is a long knot; its projection, and whether it is regular; a lifted copy of the kink.
-/

open scoped ContDiff

namespace Knot.LongKnot.Kink

/-- Outside `[-1, 1]` the kinked curve is the line. -/
theorem curve_eq_line (a e c : ℝ) {t : ℝ} (h : 1 ≤ |t|) : curve a e c t = line t :=
  curve_eq_axis a e c h

/-- The line with one kink, of side `e` and height `c`, as a long knot; `a = 0` makes the kink
vanish. -/
noncomputable def knot (a e c : ℝ) (he : e ≠ 0) (h : a = 0 ∨ c ≠ 0) : LongKnot where
  toFun := curve a e c
  contDiff' := contDiff_curve contDiff_const contDiff_const contDiff_const contDiff_id
  deriv_ne_zero' t := by
    rw [(hasDerivAt_curve a e c t).deriv]
    exact velocity_ne_zero he (h.imp (fun ha => by simp [ha]) id) t
  injective' := curve_injective he h
  eq_line' := ⟨1, fun _ ht => curve_eq_line a e c ht⟩

/-- The projection of the kinked curve. -/
theorem proj_knot (a e c : ℝ) (he : e ≠ 0) (h : a = 0 ∨ c ≠ 0) (t : ℝ) :
    (knot a e c he h).proj t = !₂[t * (1 - a * bump t), a * e * bump t] := by
  ext i
  fin_cases i <;> simp [proj, knot, curve, Diagram.vertProj]

/-- The velocity of the projection of the kinked curve. -/
theorem deriv_proj_knot (a e c : ℝ) (he : e ≠ 0) (h : a = 0 ∨ c ≠ 0) (t : ℝ) :
    deriv (knot a e c he h).proj t =
      !₂[1 - a * bump t - t * (a * deriv bump t), a * e * deriv bump t] := by
  have hb : HasDerivAt bump (deriv bump t) t :=
    ((contDiff_bump.differentiable (by simp)) t).hasDerivAt
  have hd : HasDerivAt (fun x => ![x * (1 - a * bump x), a * e * bump x])
      ![1 - a * bump t - t * (a * deriv bump t), a * e * deriv bump t] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((hasDerivAt_id t).mul ((hb.const_mul a).const_sub 1)).congr_deriv (by simp; ring)
    · exact hb.const_mul (a * e)
  have h2 := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t hd
  rw [funext (proj_knot a e c he h)]
  exact h2.deriv

/-- The kinked curves have regular projections, unless the loop has a cusp at its top. -/
theorem isRegular_knot (a e c : ℝ) (he : e ≠ 0) (h : a = 0 ∨ c ≠ 0) (ha : a * bump 0 ≠ 1) :
    (knot a e c he h).IsRegular := by
  have hx : ∀ s t, (knot a e c he h).proj s = (knot a e c he h).proj t →
      s = t ∨ (s = -t ∧ |s| < 1 ∧ a * bump s = 1) := fun s t hp => by
    refine eq_or_crossing (c := c) he ?_ ?_
    · simpa [proj, Diagram.vertProj, knot] using congrArg (fun p => p 0) hp
    · simpa [proj, Diagram.vertProj, knot] using congrArg (fun p => p 1) hp
  refine ⟨fun t hd => ?_, fun s t hst hp => ?_, fun s t u hp hp' => ?_⟩
  · rw [deriv_proj_knot] at hd
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hd
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hd
    simp [he] at h0 h1
    rcases h1 with rfl | h1
    · simp at h0
    · rw [h1] at h0
      rcases lt_or_ge |t| 1 with hlt | hge
      · obtain rfl := eq_zero_of_deriv_bump_eq_zero hlt h1
        exact ha (by linarith)
      · simp [bump_eq_zero hge] at h0
  · obtain ⟨rfl, hs, hb⟩ := (hx s t hp).resolve_left hst
    have ht : t ≠ 0 := fun h0 => hst (by simp [h0])
    rw [abs_neg] at hs
    rw [bump_neg] at hb
    have ha0 : a ≠ 0 := fun h0 => by simp [h0] at hb
    have hd : deriv bump (-t) = -deriv bump t := by
      rw [deriv_bump hs, deriv_bump (by rwa [abs_neg]), bump_neg]
      ring
    have hd0 : deriv bump t ≠ 0 := fun h0 => ht (eq_zero_of_deriv_bump_eq_zero hs h0)
    rw [deriv_proj_knot, deriv_proj_knot, LinearIndependent.pair_iff, hd, bump_neg]
    intro p q hpq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hpq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hpq
    simp at h0 h1
    have e1 : (q - p) * (a * e * deriv bump t) = 0 := by linear_combination h1
    have e2 : (p + q) * (t * (a * deriv bump t)) = 0 := by
      linear_combination -h0 - (p + q) * hb
    have := (mul_eq_zero.1 e1).resolve_right (mul_ne_zero (mul_ne_zero ha0 he) hd0)
    have := (mul_eq_zero.1 e2).resolve_right (mul_ne_zero ht (mul_ne_zero ha0 hd0))
    exact ⟨by linarith, by linarith⟩
  · rcases hx s t hp with h1 | ⟨h1, -⟩
    · exact Or.inl h1
    · rcases hx t u hp' with h2 | ⟨h2, -⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by rw [h1, h2, neg_neg]))

/-- The kink lifted off the plane: both passages of the crossing are above the plane, the second
one the higher. -/
noncomputable def lifted : LongKnot where
  toFun t := !₂[t * (1 - bump t), bump t, (t + 2) * bump t]
  contDiff' := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i
    · exact contDiff_id.mul (contDiff_const.sub contDiff_bump)
    · exact contDiff_bump
    · exact (contDiff_id.add contDiff_const).mul contDiff_bump
  deriv_ne_zero' t := by
    have hb : HasDerivAt bump (deriv bump t) t :=
      ((contDiff_bump.differentiable (by simp)) t).hasDerivAt
    have h : HasDerivAt (fun x => ![x * (1 - bump x), bump x, (x + 2) * bump x])
        ![1 - bump t - t * deriv bump t, deriv bump t, bump t + (t + 2) * deriv bump t] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact ((hasDerivAt_id t).mul (hb.const_sub 1)).congr_deriv (by simp; ring)
      · exact hb
      · exact (((hasDerivAt_id t).add_const 2).mul hb).congr_deriv (by simp)
    have h' : HasDerivAt (fun x => !₂[x * (1 - bump x), bump x, (x + 2) * bump x])
        !₂[1 - bump t - t * deriv bump t, deriv bump t, bump t + (t + 2) * deriv bump t] t :=
      (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h
    rw [h'.deriv]
    intro e
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    simp at e0 e1
    refine velocity_ne_zero (a := 1) (c := 0) one_ne_zero
      (Or.inl (by simpa using one_lt_bump_zero.ne')) t ?_
    ext i
    fin_cases i <;> simp [velocity, e1] at e0 ⊢
    linarith
  injective' s t e := by
    rcases eq_or_crossing (a := 1) (c := 0) one_ne_zero
        (by simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e)
        (by simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e) with
      h | ⟨h, -, hb⟩
    · exact h
    · have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
      simp [h, bump_neg] at e2 hb ⊢
      rcases e2 with e2 | e2
      · linarith
      · rw [e2] at hb; exact absurd hb zero_ne_one
  eq_line' := ⟨1, fun t ht => by simp [line, bump_eq_zero ht]⟩

/-- Seen from above, the lifted kink is the kink. -/
theorem proj_lifted :
    lifted.proj = (knot 1 1 1 one_ne_zero (Or.inr one_ne_zero)).proj := by
  funext t
  rw [proj_knot]
  ext i
  fin_cases i <;> simp [proj, lifted, Diagram.vertProj]

end Knot.LongKnot.Kink
