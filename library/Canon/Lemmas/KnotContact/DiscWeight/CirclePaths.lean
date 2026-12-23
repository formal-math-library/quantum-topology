/-
Paths on the unit conormal lift of the round circle.
-/
import Canon.Lemmas.KnotContact.CircleLinking
import Canon.Lemmas.KnotContact.DiscWeight.UnknotBoundary
import Canon.Lemmas.KnotContact.UnknotTurn

/-!
# Paths on the lift of the round circle

The lift of the round circle has the parameter on the circle and the angle from the vertical as
coordinates.  They change by one amount along a path, and every chord has paths from its ends to one
base point with known changes.

## Main results

* `KnotContact.circlePoint_sub_eq`: all coordinates change by the same amount along a path.
* `KnotContact.exists_path_circlePoint`: paths with given coordinates of their ends.
* `KnotContact.exists_circlePath`: paths from the ends of a chord to the base point.
-/

open Real
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The point of the lift of the round circle with the parameter `v 0` and the angle `v 1`. -/
def circlePoint (v : Fin 2 → ℝ) : Phase :=
  (Knot.unknot 0 (v 0), !₂[sin (v 1) * cos (v 0), sin (v 1) * sin (v 0), cos (v 1)])

theorem circlePoint_mem (v : Fin 2 → ℝ) : circlePoint v ∈ unitConormal Knot.unknot := by
  refine ⟨v 0, rfl, norm_vec_eq_one ?_, ?_⟩
  · linear_combination sin (v 1) ^ 2 * sin_sq_add_cos_sq (v 0) + sin_sq_add_cos_sq (v 1)
  · rw [circlePoint, show deriv (Knot.unknot 0) (v 0) = !₂[-sin (v 0), cos (v 0), 0] from
      (Knot.hasDerivAt_unknotCurve _).deriv, inner_vec]
    ring

theorem continuous_circlePoint : Continuous circlePoint := by
  have h : Continuous fun v : Fin 2 → ℝ =>
      (!₂[sin (v 1) * cos (v 0), sin (v 1) * sin (v 0), cos (v 1)] : Space) := by fun_prop
  exact ((Knot.unknot.contDiff 0).continuous.comp (continuous_apply 0)).prodMk h

/-- Coordinates of one point differ by whole turns. -/
theorem exists_int_of_circlePoint_eq {v w : Fin 2 → ℝ} (h : circlePoint v = circlePoint w)
    (l : Fin 2) : ∃ k : ℤ, v l - w l = 2 * π * k := by
  have c0 : cos (v 0) = cos (w 0) := congrArg (fun x : Phase => x.1 0) h
  have s0 : sin (v 0) = sin (w 0) := congrArg (fun x : Phase => x.1 1) h
  have c1 : cos (v 1) = cos (w 1) := congrArg (fun x : Phase => x.2 2) h
  have a1 : sin (v 1) * cos (v 0) = sin (w 1) * cos (w 0) := congrArg (fun x : Phase => x.2 0) h
  have b1 : sin (v 1) * sin (v 0) = sin (w 1) * sin (w 0) := congrArg (fun x : Phase => x.2 1) h
  have s1 : sin (v 1) = sin (w 1) := by
    rw [c0] at a1
    rw [s0] at b1
    linear_combination cos (w 0) * a1 + sin (w 0) * b1 -
      (sin (v 1) - sin (w 1)) * sin_sq_add_cos_sq (w 0)
  fin_cases l
  · exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj c0 s0)
  · exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj c1 s1)

/-- All coordinates of a path change by the same amount. -/
theorem circlePoint_sub_eq {a a' : C(I, Fin 2 → ℝ)}
    (h : ∀ t, circlePoint (a t) = circlePoint (a' t)) : a 1 - a 0 = a' 1 - a' 0 := by
  funext l
  set g : I → ℝ := fun t => a t l - a' t l
  have hg : Continuous g := ((continuous_apply l).comp a.continuous).sub
    ((continuous_apply l).comp a'.continuous)
  have hr : (Set.range g).Countable := (Set.countable_range fun k : ℤ => 2 * π * k).mono (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨k, hk⟩ := exists_int_of_circlePoint_eq (h t) l
    exact ⟨k, hk.symm⟩)
  have key : g 1 = g 0 :=
    hr.isTotallyDisconnected _ subset_rfl (isPreconnected_range hg) ⟨1, rfl⟩ ⟨0, rfl⟩
  simp only [g, Pi.sub_apply] at key ⊢
  linarith

/-- A path with given coordinates of its ends. -/
theorem exists_path_circlePoint {x y : unitConormal Knot.unknot} {v w : Fin 2 → ℝ}
    (hv : circlePoint v = x) (hw : circlePoint w = y) : ∃ (γ : Path x y) (a : C(I, Fin 2 → ℝ)),
      (∀ t, circlePoint (a t) = γ t) ∧ a 1 - a 0 = w - v := by
  let line : C(I, Fin 2 → ℝ) := ⟨fun t => (1 - (t : ℝ)) • v + (t : ℝ) • w, by fun_prop⟩
  exact ⟨⟨⟨fun t => ⟨_, circlePoint_mem (line t)⟩,
    (continuous_circlePoint.comp line.continuous).subtype_mk _⟩,
    Subtype.ext (by simpa [line] using hv), Subtype.ext (by simpa [line] using hw)⟩, line,
    fun t => rfl, by simp [line]⟩

/-- A chord goes from one point of the circle to the opposite one, turning about the circle by half
a turn. -/
theorem exists_circlePoint_eq (c : ReebChord Knot.unknot) : ∃ a : ℝ,
    circlePoint ![a, -(π / 2)] = c.start ∧ circlePoint ![a + π, π / 2] = c.finish := by
  obtain ⟨a, ha, hl⟩ := UnknotTurn.exists_diameter c
  refine ⟨a, ?_, ?_⟩
  · rw [ha]
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp [circlePoint]
  · rw [ReebChord.finish, ha, hl]
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [circlePoint, show Knot.unknot 0 (a + π) = !₂[cos (a + π), sin (a + π), 0] from rfl,
        reebFlow] <;> ring

/-- A base point. -/
def circleBase : unitConormal Knot.unknot := ⟨circlePoint 0, circlePoint_mem 0⟩

/-- Every chord has paths from its ends to the base point that turn by a right angle about the
circle, in opposite senses, and of which the second goes half way further along the circle. -/
theorem exists_circlePath (c : ReebChord Knot.unknot) :
    ∃ (s : Path ⟨c.start, c.start_mem⟩ circleBase) (f : Path ⟨c.finish, c.finish_mem⟩ circleBase)
      (a : ℝ) (p q : C(I, Fin 2 → ℝ)), (∀ t, circlePoint (p t) = s t) ∧
        p 1 - p 0 = ![a, π / 2] ∧ (∀ t, circlePoint (q t) = f t) ∧
        q 1 - q 0 = ![a - π, -(π / 2)] := by
  obtain ⟨a, h1, h2⟩ := exists_circlePoint_eq c
  obtain ⟨s, p, hs, hp⟩ := exists_path_circlePoint (x := ⟨c.start, c.start_mem⟩) (y := circleBase)
    h1 rfl
  obtain ⟨f, q, hf, hq⟩ := exists_path_circlePoint (x := ⟨c.finish, c.finish_mem⟩)
    (y := circleBase) h2 rfl
  refine ⟨s, f, -a, p, q, hs, hp.trans ?_, hf, hq.trans ?_⟩ <;> ext l <;> fin_cases l <;> simp
  ring

end KnotContact
