/-
An unknotted closed curve over the projection of the trefoil, and its code.
-/
import Canon.Diagram.Presents
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.OneBridge
import Canon.Lemmas.Knot.StandardCurves

/-!
# A descending diagram on the projection of the trefoil

The closed curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin t)` has the same vertical
projection as the trefoil curve, with its three double points between the parameters `t` and
`t + π` at the zeros of `cos 3t`.  Its height `-sin t` rises on the arc `(π/2, 3π/2)` and falls
on the complementary arc, so the curve is a knot with one maximum and one minimum: it is isotopic
to the unknot.  At each double point the branch with `sin t < 0` passes over; along the curve the
three upper passages come first and the three lower passages follow, and the code of this diagram
is the code of the trefoil with one crossing changed.

* `Knot.descendingTrefoil`: the knot.
* `Knot.descendingTrefoil_isotopic_unknot`: it is trivial.
* `Diagram.Example.descendingPlane`: its vertical projection, a plane diagram.
* `Diagram.Example.descendingCode`, `Diagram.Example.descendingOrientation`: the code with the
  arcs of the standard trefoil diagram in which the strand through the darts `1`, `3` passes over
  at the crossing `0` and under at the crossings `1`, `2`, directed out of every crossing along
  the darts `2` and `3`.
* `Diagram.Example.isDiagramOfSphere_descendingCode_unknot`: this code is a diagram of the unknot
  of the 3-sphere.
-/

open Set Real

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open TrefoilProjection

/-- The curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin t)`: the projection of the
trefoil curve, with the height `-sin t`. -/
def descendingTrefoilCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x t, y t, -sin t]

/-- Where `cos 3t` vanishes, `sin t` does not. -/
theorem sin_ne_zero_of_cos_three_mul_eq_zero {t : ℝ} (h : cos (3 * t) = 0) : sin t ≠ 0 := by
  intro hs
  have h1 := sin_sq_add_cos_sq t
  rw [cos_three_mul] at h
  rw [hs] at h1
  have h2 : cos t ^ 2 = 1 := by linarith
  have h3 : cos t = 0 := by
    have : cos t * (4 * cos t ^ 2 - 3) = 0 := by linarith
    rw [h2] at this
    linarith
  rw [h3] at h2
  norm_num at h2

/-- The curve is smooth. -/
theorem contDiff_descendingTrefoilCurve : ContDiff ℝ ∞ descendingTrefoilCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun t : ℝ => (2 + cos (3 * t)) * cos (2 * t)
    exact (contDiff_const.add (contDiff_cos.comp (contDiff_const.mul contDiff_id))).mul
      (contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · show ContDiff ℝ ∞ fun t : ℝ => (2 + cos (3 * t)) * sin (2 * t)
    exact (contDiff_const.add (contDiff_cos.comp (contDiff_const.mul contDiff_id))).mul
      (contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · show ContDiff ℝ ∞ fun t : ℝ => -sin t
    exact contDiff_sin.neg

/-- The curve has period `2π`. -/
theorem periodic_descendingTrefoilCurve :
    Function.Periodic descendingTrefoilCurve (2 * π) := by
  intro t
  simp only [descendingTrefoilCurve, x_periodic t, y_periodic t, sin_add_two_pi]

/-- The velocity of the curve. -/
theorem hasDerivAt_descendingTrefoilCurve (t : ℝ) :
    HasDerivAt descendingTrefoilCurve (!₂[dx t, dy t, -cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_x t
  · exact hasDerivAt_y t
  · exact (hasDerivAt_sin t).neg

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_descendingTrefoilCurve_ne_zero (t : ℝ) : deriv descendingTrefoilCurve t ≠ 0 := by
  rw [(hasDerivAt_descendingTrefoilCurve t).deriv]
  intro h0
  exact velocity_ne_zero t
    ⟨congrFun (congrArg WithLp.ofLp h0) 0, congrFun (congrArg WithLp.ofLp h0) 1⟩

/-- The curve is injective modulo its period: at the two parameters of a double point of the
projection the heights are opposite and do not vanish. -/
theorem descendingTrefoilCurve_injective {s t : ℝ}
    (h : descendingTrefoilCurve s = descendingTrefoilCurve t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hx : x s = x t := congrFun (congrArg WithLp.ofLp h) 0
  have hy : y s = y t := congrFun (congrArg WithLp.ofLp h) 1
  have hz : -sin s = -sin t := congrFun (congrArg WithLp.ofLp h) 2
  rcases (same_projection_iff s t).1 ⟨hx, hy⟩ with h1 | ⟨h0, k, hk⟩
  · exact h1
  · exfalso
    have hs : s = t + π + k * (2 * π) := by linarith
    rw [hs, sin_add_int_mul_two_pi, sin_add_pi] at hz
    exact sin_ne_zero_of_cos_three_mul_eq_zero h0 (by linarith)

/-- The knot `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin t)`, which lies over the
projection of the trefoil and has one maximum and one minimum of the height. -/
def descendingTrefoil : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => descendingTrefoilCurve) (fun _ => contDiff_descendingTrefoilCurve)
    (fun _ => periodic_descendingTrefoilCurve) (fun _ => deriv_descendingTrefoilCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, descendingTrefoilCurve_injective h⟩)

/-- The knot over the projection of the trefoil with the height `-sin t` is trivial: its height
rises on the arc `(π/2, 3π/2)` and falls on the complementary arc. -/
theorem descendingTrefoil_isotopic_unknot : descendingTrefoil.IsotopicB unknot := by
  have hπ := pi_pos
  have hd : ∀ t, deriv (fun s => descendingTrefoil 0 s 2) t = -cos t := fun t =>
    ((hasDerivAt_sin t).neg).deriv
  refine OneBridge.isotopic_unknot_of_arcs descendingTrefoil (a := π / 2) (b := 3 * π / 2)
    (by linarith) (by linarith) (fun t ht => ?_) (fun t ht => ?_)
  · rw [hd]
    have h1 : 0 < cos (t - π) :=
      cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [cos_sub_pi] at h1
    linarith
  · rw [hd]
    have h1 : 0 < cos (t - 2 * π) :=
      cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [cos_sub_two_pi] at h1
    linarith

end Knot

namespace Diagram

namespace Example

open TrefoilProjection

/-- The plane diagram of the knot `Knot.descendingTrefoil`: the projection of the trefoil curve,
with the branch through the parameter of negative sine passing over at each of the three
crossings. -/
def descendingPlane : PlaneDiagram 1 where
  toFun _ := trefoilPlaneCurve
  contDiff' _ := contDiff_trefoilPlaneCurve
  periodic' _ := periodic_trefoilPlaneCurve
  deriv_ne_zero' _ := deriv_trefoilPlaneCurve_ne_zero
  transversal' := trefoilPlane.transversal'
  no_triple' := trefoilPlane.no_triple'
  IsOver _ t := cos (3 * t) = 0 ∧ sin t < 0
  isOver_periodic' _ t := by
    have h3 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
    rw [h3, cos_add_nat_mul_two_pi, sin_add_two_pi]
  isOver_crossing' i s h := by
    have hk : s + π - s = π + (0 : ℤ) * (2 * π) := by push_cast; ring
    refine ⟨i, s + π, ?_, ?_⟩
    · exact (trefoilPlaneCurve_eq_iff.2
        ((same_projection_iff (s + π) s).2 (Or.inr ⟨h.1, 0, hk⟩))).symm
    · rintro ⟨-, m, hm⟩
      exact not_exists_int_of_sub_eq_pi_add hk ⟨-m, by push_cast; linarith⟩
  isOver_xor' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨h0, ⟨k, hk⟩, -, -⟩ := trefoilPlaneCurve_double_point h hne'
    have hs : s = t + π + k * (2 * π) := by linarith
    have hsin : sin s = -sin t := by rw [hs, sin_add_int_mul_two_pi, sin_add_pi]
    have h0s : cos (3 * s) = 0 := by
      have h3 : 3 * s = 3 * t + π + (3 * k + 1 : ℤ) * (2 * π) := by push_cast; linarith
      rw [h3, cos_add_int_mul_two_pi, cos_add_pi, h0, neg_zero]
    have hne0 := Knot.sin_ne_zero_of_cos_three_mul_eq_zero h0
    constructor
    · rintro ⟨-, h1⟩ ⟨-, h2⟩
      linarith
    · intro h1
      refine ⟨h0s, ?_⟩
      by_contra h2
      exact h1 ⟨h0, lt_of_le_of_ne (by linarith) hne0⟩

/-- The plane diagram is the vertical projection of the knot `Knot.descendingTrefoil`. -/
theorem descendingPlane_isProjectionOf : descendingPlane.IsProjectionOf Knot.descendingTrefoil := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · ext a
    fin_cases a <;> rfl
  · have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨h0, ⟨k, hk⟩, -, -⟩ := trefoilPlaneCurve_double_point h hne'
    have hs : s = t + π + k * (2 * π) := by linarith
    have hsin : sin s = -sin t := by rw [hs, sin_add_int_mul_two_pi, sin_add_pi]
    have h0s : cos (3 * s) = 0 := by
      have h3 : 3 * s = 3 * t + π + (3 * k + 1 : ℤ) * (2 * π) := by push_cast; linarith
      rw [h3, cos_add_int_mul_two_pi, cos_add_pi, h0, neg_zero]
    show (cos (3 * s) = 0 ∧ sin s < 0) ↔ -sin t < -sin s
    constructor
    · rintro ⟨-, h1⟩
      linarith
    · intro h1
      exact ⟨h0s, by linarith⟩

/-- The code with three crossings and the arcs of the standard diagram of the trefoil, in which
the strand through the darts `1` and `3` passes over at the crossing `0` and under at the
crossings `1` and `2`: the standard diagram of the trefoil with one crossing changed. -/
def descendingCode : PD :=
  ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd ![true, false, false],
    PD.overOfOdd_rot _, 0⟩

/-- The orientation of the code in which the curve runs out of every crossing along the darts `2`
and `3`, and arrives along the darts `0` and `1`. -/
def descendingOrientation : descendingCode.Orientation where
  out d := decide (d.2 = 2 ∨ d.2 = 3)
  out_edge := trefoilOut_edge
  out_opp := trefoilOut_opp
  loopDir i := i.elim0

/-- The sines of the crossing parameters at which the darts `1` of the three crossings sit. -/
theorem sin_trefoilParam_slot :
    sin (trefoilParam 4) = -1 ∧ sin (trefoilParam 0) = 1 / 2 ∧ sin (trefoilParam 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : trefoilParam 4 = π / 2 + π := by simp only [trefoilParam]; push_cast; ring
    rw [h, sin_add_pi, sin_pi_div_two]
  · have h : trefoilParam 0 = π / 6 := by simp only [trefoilParam]; push_cast; ring
    rw [h, sin_pi_div_six]
  · have h : trefoilParam 2 = π - π / 6 := by simp only [trefoilParam]; push_cast; ring
    rw [h, sin_pi_sub, sin_pi_div_six]

/-- The code is the code of the plane diagram of the knot `Knot.descendingTrefoil`: the dart `d`
sits at the parameter `π / 6 + trefoilSlot d * (π / 3)`. -/
theorem presents_descendingCode :
    descendingCode.Presents descendingOrientation descendingPlane :=
  ⟨fun _ => 0, fun d => trefoilParam (trefoilSlot d),
    fun d => ⟨rfl, congrArg trefoilParam (trefoilSlot_opp d)⟩,
    fun c => trefoilPlane_trefoilParam_eq 0 0 (trefoilSlot_zero_one c).1,
    fun c => by
      obtain ⟨h4, h0, h2⟩ := sin_trefoilParam_slot
      fin_cases c
      · refine ⟨fun _ => ⟨cos_three_mul_trefoilParam 4, ?_⟩, fun _ => rfl⟩
        show sin (trefoilParam 4) < 0
        rw [h4]
        norm_num
      · refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
        have h1 : sin (trefoilParam 0) < 0 := h.2
        rw [h0] at h1
        norm_num at h1
      · refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
        have h1 : sin (trefoilParam 2) < 0 := h.2
        rw [h2] at h1
        norm_num at h1,
    fun c => ⟨fun _ => lt_of_lt_of_eq (by norm_num)
      (planeDet_deriv_trefoilPlane 0 0 (trefoilSlot_zero_one c).2 (trefoilSlot_zero_one c).1).symm,
      fun _ => rfl⟩,
    bijOn_trefoilPlane 0,
    fun d hd => ⟨π / 3, by positivity, sameParam_trefoilParam (trefoilSlot_edge d hd),
      trefoilPlane_not_mem_crossings 0 _⟩,
    card_trefoilPlane_free.symm⟩

/-- The code is a diagram of the knot `Knot.descendingTrefoil`. -/
theorem isDiagramOf_descendingCode :
    descendingCode.IsDiagramOf descendingOrientation Knot.descendingTrefoil :=
  presents_descendingCode.isDiagramOf descendingPlane_isProjectionOf

/-- The standard diagram of the trefoil with one crossing changed is a diagram of the unknot. -/
theorem isDiagramOf_descendingCode_unknot :
    descendingCode.IsDiagramOf descendingOrientation Knot.unknot :=
  isDiagramOf_descendingCode.of_isotopic Knot.descendingTrefoil_isotopic_unknot

/-- The standard diagram of the trefoil with one crossing changed is a diagram of the unknot of
the 3-sphere. -/
theorem isDiagramOfSphere_descendingCode_unknot :
    descendingCode.IsDiagramOfSphere descendingOrientation Knot.unknot.toSphere :=
  isDiagramOf_descendingCode_unknot.toSphere

end Example

end Diagram
