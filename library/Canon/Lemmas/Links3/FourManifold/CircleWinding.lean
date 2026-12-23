/-
Round circles in a space that is mapped to the plane, and the classes that they represent.
-/
import Canon.Lemmas.Surface.PointPush.PantsWinding
import Canon.Lemmas.Surface.SimpleLoopTwoPoints

/-!
# Round circles and the classes that they represent

Let a space `Y` be mapped to the plane without the point `a`.  One element of the fundamental group
of `Y` cannot be represented both by a closed curve over a round circle with `a` inside and by one
over a round circle with `a` outside, nor by two closed curves over circles around `a` that run in
opposite directions.

The thickened parallel planes of `ℂ²` are the model for which this is used.

## Main results

* `Published3.CircleWinding.norm_lt_of_representsLoop`
* `Published3.CircleWinding.not_representsLoop_inv`
-/

open FundamentalGroup

namespace Published3.CircleWinding

/-- The thickened parallel planes `ℂ × (h i)` of `ℂ²`. -/
def planes {ι : Type*} (h : ι → ℂ) (i : ι) (q : ℂ × ℂ) : ℂ × ℂ := (q.1, h i + q.2)

variable {Y : Type*} [TopologicalSpace Y] (q : C(Y, ℂ)) {a : ℂ} {p : Y} {g : FundamentalGroup Y p}
  {c c' : C(Circle, Y)} {m m' ρ ρ' : ℂ}

/-- If two closed curves over round circles are represented by one element, and the point `a` is
inside the first circle, then it is not outside the second. -/
theorem norm_lt_of_representsLoop (ha : ∀ y, q y ≠ a) (h : RepresentsLoop g c)
    (h' : RepresentsLoop g c') (hc : ∀ z, q (c z) = m + ρ * z) (hc' : ∀ z, q (c' z) = m' + ρ' * z)
    (h1 : ‖a - m‖ < ‖ρ‖) : ¬ ‖ρ'‖ < ‖a - m'‖ := by
  intro h2
  have e := h.degree_comp_eq h' (Surface.Disc.directionFrom a q ha)
  have e1 := (Surface.PointPush.degree_directionFrom_circle (q.comp c) hc fun _ => ha _).1 h1
  have e2 := (Surface.PointPush.degree_directionFrom_circle (q.comp c') hc' fun _ => ha _).2 h2
  exact one_ne_zero (e1.symm.trans (e.trans e2))

/-- Two closed curves over circles around `a` that run in opposite directions are not represented
by one element. -/
theorem not_representsLoop_inv (ha : ∀ y, q y ≠ a) (h : RepresentsLoop g c)
    (hc : ∀ z, q (c z) = m + ρ * z) (hc' : ∀ z, q (c' z) = m' + ρ' * (z⁻¹ : Circle))
    (h1 : ‖a - m‖ < ‖ρ‖) (h2 : ‖a - m'‖ < ‖ρ'‖) : ¬ RepresentsLoop g c' := by
  intro h'
  let inv : C(Circle, Circle) := ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩
  have e := h.degree_comp_eq h' (Surface.Disc.directionFrom a q ha)
  have e1 := (Surface.PointPush.degree_directionFrom_circle (q.comp c) hc fun _ => ha _).1 h1
  have e2 := (Surface.PointPush.degree_directionFrom_circle (q.comp (c'.comp inv))
    (fun z => by simp [inv, hc']) fun _ => ha _).1 h2
  have e3 : Circle.degree ((Surface.Disc.directionFrom a q ha).comp (c'.comp inv)) =
      Circle.degree ((Surface.Disc.directionFrom a q ha).comp c') * -1 := by
    rw [← ContinuousMap.comp_assoc, Circle.degree_comp, Circle.degree_zpow]
  have e4 := e3.symm.trans e2
  have e5 := e.symm.trans e1
  rw [e5] at e4
  norm_num at e4

end Published3.CircleWinding
