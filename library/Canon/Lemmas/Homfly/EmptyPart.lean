/-
The coefficient of the curves without points in the framed Homfly relations.
-/
import Canon.Homfly.BallSkein
import Canon.Lemmas.Homfly.AxisStrands

/-!
# The part of the framed skein without points

Each picture of the two framed Homfly relations has points, so the total coefficient of the
admissible curves without points is zero on every relation.

## Main results

* `Homfly.emptyIndicator`: the function `1` on the classes without points and `0` on the others.
* `Homfly.linearCombination_emptyIndicator_skeinRelators`: it kills the framed Homfly relations.
-/

noncomputable section

namespace Homfly

open Set AxisStrands

variable {R : Type*} [CommRing R] {Adm : FramedCurves → Prop}

open Classical in
/-- `1` on the isotopy class of curves without points and `0` on the other classes. -/
def emptyIndicator (R : Type*) [CommRing R] (Adm : FramedCurves → Prop) :
    Quot (FramedCurves.Isotopic Adm) → R :=
  Quot.lift (fun L => if L.1.points = ∅ then (1 : R) else 0) (by
    rintro L L' ⟨m, n, a, af, c', cf, -, -, -, h0, h1⟩
    simp only [← h0, ← h1, points_eq_empty_iff])

/-- The indicator is `1` on a class without points. -/
theorem emptyIndicator_of_eq_empty (L : {L // Adm L}) (h : L.1.points = ∅) :
    emptyIndicator R Adm (Quot.mk _ L) = 1 := by
  simp [emptyIndicator, h]

/-- The indicator is `0` on a class with points. -/
theorem emptyIndicator_of_ne_empty (L : {L // Adm L}) (h : L.1.points ≠ ∅) :
    emptyIndicator R Adm (Quot.mk _ L) = 0 := by
  simp [emptyIndicator, h]

/-- The coefficient of the curves without points is zero on every framed Homfly relation. -/
theorem linearCombination_emptyIndicator_skeinRelators {U : Set (EuclideanSpace ℝ (Fin 3))}
    {x v : Rˣ} {z : R} {w : Quot (FramedCurves.Isotopic Adm) →₀ R}
    (hw : w ∈ skeinRelators U Adm x v z) :
    Finsupp.linearCombination R (emptyIndicator R Adm) w = 0 := by
  rcases hw with ⟨φ, Tp, Tm, Tz, -, hp, hm, hz, -, -, rfl⟩ | ⟨φ, T, T', -, h, h', -, rfl⟩
  · have hov : Knot.overArc 3 ∈ Skein.standardBall := fun k => by
      fin_cases k <;> simp [Knot.overArc, Skein.hill_of_one_le]
    have hun : Knot.mirrorMap (Knot.overArc 3) ∈ Skein.standardBall := fun k => by
      fin_cases k <;> simp [Knot.overArc, Knot.mirrorMap_apply, Skein.hill_of_one_le]
    have hsm : smoothingArc 1 0 ∈ Skein.standardBall := fun k => by
      have h1 := Skein.smoothAbs_pos 0
      have h2 := Skein.smoothAbs_le 0
      rw [abs_zero] at h2
      fin_cases k <;> simp [smoothingArc, abs_div, abs_of_pos h1] <;> linarith
    have e1 := points_ne_empty_of_shows hp
      ⟨_, Or.inl ⟨3, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hov⟩
    have e2 := points_ne_empty_of_shows hm
      ⟨_, Or.inl ⟨3, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hun⟩
    have e3 := points_ne_empty_of_shows hz
      ⟨_, Or.inl ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hsm⟩
    simp [emptyIndicator_of_ne_empty, e1, e2, e3]
  · have hl : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Skein.standardBall := fun k => by
      fin_cases k <;> simp
    have e1 := points_ne_empty_of_shows h
      ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hl⟩
    have e2 := points_ne_empty_of_shows h'
      ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hl⟩
    simp [emptyIndicator_of_ne_empty, e1, e2]

end Homfly

end
