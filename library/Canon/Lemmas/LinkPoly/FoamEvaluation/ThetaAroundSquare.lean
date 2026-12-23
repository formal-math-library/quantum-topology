/-
Two theta webs at a square, as examples of webs.
-/
import Canon.LinkPoly.FoamEvaluation.Web
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two theta webs at a square

A thick edge leaves the corner `(0, 0)` of the unit square downwards and parts into two thin
edges, which come back to that corner.  One of them comes from the left.  The other one comes by
the corner `(1, 0)`, from where it runs along the lower side of the square, or round the three
other sides.

* `GlFoam.Witness.thetaBelow`, `GlFoam.Witness.thetaAround`: the two webs.  Each has three
  segments at the corner `(0, 0)`, and together they have four there.
-/

namespace GlFoam.Witness

/-- The corners of the unit square, anticlockwise, and two points below it. -/
def thetaPoint : Fin 6 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1), (0, -2), (-1, -1)]

/-- The number of the point at which a segment starts. -/
def thetaSource : Fin 8 → Fin 6 := ![0, 4, 5, 4, 1, 1, 2, 3]

/-- The number of the point at which a segment ends. -/
def thetaTarget : Fin 8 → Fin 6 := ![4, 5, 0, 1, 0, 2, 3, 0]

theorem thetaPoint_injective : Function.Injective thetaPoint := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [thetaPoint, Prod.ext_iff] <;> norm_num

/-- Two of the eight segments have nothing but a common end point in common. -/
theorem theta_meet (i j : Fin 8) (h : i ≠ j) :
    segment ℝ (thetaPoint (thetaSource i)) (thetaPoint (thetaTarget i)) ∩
        segment ℝ (thetaPoint (thetaSource j)) (thetaPoint (thetaTarget j)) ⊆
      ({thetaPoint (thetaSource i), thetaPoint (thetaTarget i)} : Set (ℝ × ℝ)) ∩
        {thetaPoint (thetaSource j), thetaPoint (thetaTarget j)} := by
  rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl h
      | (simp [thetaPoint, thetaSource, thetaTarget, Prod.ext_iff] at hx hy ⊢
         constructor <;>
           first
             | (left; constructor <;> linarith)
             | (right; constructor <;> linarith))

/-- The web of some of the eight segments, the first of thickness two and the others of thickness
one. -/
def thetaWeb {n : ℕ} (f : Fin n → Fin 8) (hf : Function.Injective f)
    (hd : ∀ v, (∃ e, thetaSource (f e) = v ∨ thetaTarget (f e) = v) →
      (Finset.univ.filter fun e => thetaSource (f e) = v ∨ thetaTarget (f e) = v).card ∈
        ({2, 3} : Finset ℕ))
    (hflow : ∀ v, ∑ e ∈ Finset.univ.filter (fun e => thetaTarget (f e) = v),
        (if f e = 0 then 2 else 1) =
      ∑ e ∈ Finset.univ.filter (fun e => thetaSource (f e) = v), if f e = 0 then 2 else 1) :
    PlaneWeb where
  numEdges := n
  tail e := thetaPoint (thetaSource (f e))
  head e := thetaPoint (thetaTarget (f e))
  thickness e := if f e = 0 then 2 else 1
  thickness_pos e := by split_ifs <;> norm_num
  tail_ne_head e h :=
    (by decide : ∀ i, thetaSource i ≠ thetaTarget i) _ (thetaPoint_injective h)
  meet e e' h := theta_meet _ _ (hf.ne h)
  degree p hp := by
    obtain ⟨v, rfl, hv⟩ : ∃ v, thetaPoint v = p ∧
        ∃ e, thetaSource (f e) = v ∨ thetaTarget (f e) = v := by
      rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
      exacts [⟨_, rfl, e, Or.inl rfl⟩, ⟨_, rfl, e, Or.inr rfl⟩]
    simpa only [thetaPoint_injective.eq_iff] using hd v hv
  flow p := by
    by_cases hp : ∃ v, thetaPoint v = p
    · obtain ⟨v, rfl⟩ := hp
      simpa only [thetaPoint_injective.eq_iff] using hflow v
    · rw [Finset.filter_eq_empty_iff.2 fun e _ h => hp ⟨_, h⟩,
        Finset.filter_eq_empty_iff.2 fun e _ h => hp ⟨_, h⟩]

/-- The theta web with a thin edge along the lower side of the square. -/
def thetaBelow : PlaneWeb :=
  thetaWeb ![0, 1, 2, 3, 4] (by decide) (by decide) (by decide)

/-- The theta web with a thin edge round the three other sides of the square. -/
def thetaAround : PlaneWeb :=
  thetaWeb ![0, 1, 2, 3, 5, 6, 7] (by decide) (by decide) (by decide)

end GlFoam.Witness
