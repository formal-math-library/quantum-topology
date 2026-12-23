/-
Sums round the hexagons of a family of plaquette curves.
-/
import Canon.LatticeConjectures.PlaquetteCurves
import Canon.Lemmas.CombinatorialMap.Trivalent
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Sums round the hexagons

A weight on the points of the curves that changes its sign along every chord sums to zero round
each hexagon, and so it does between the two ends of a chord, as chords do not cross.

## Main results

* `LatticeConjectures.hexagonSum`: the sum of a function over the points of a hexagon.
* `LatticeConjectures.hexagonSum_eq_zero`: a weight odd along chords sums to zero.
* `LatticeConjectures.hexagonSum_between_eq_zero`: so it does between the ends of a chord.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {G : Type*} [AddCommGroup G]

/-- The sum over the points of the hexagon at the vertex of `r` in the sheet `top`. -/
def hexagonSum (q : Γ.SidePoint L.mid L.corner → G) (r : D) (top : Bool) : G :=
  ∑ d ∈ ({r, Γ.rot r, Γ.rot (Γ.rot r)} : Finset D), ∑ c, ∑ i, q ⟨d, c, top, i⟩

/-- A sum over a hexagon, side by side. -/
theorem hexagonSum_eq (q : Γ.SidePoint L.mid L.corner → G) (r : D) (top : Bool) :
    hexagonSum L q r top =
      (∑ c, ∑ i, q ⟨r, c, top, i⟩) + ((∑ c, ∑ i, q ⟨Γ.rot r, c, top, i⟩) +
        ∑ c, ∑ i, q ⟨Γ.rot (Γ.rot r), c, top, i⟩) := by
  have hΓ := L.trivalent
  rw [hexagonSum, Finset.sum_insert (by
      simp [(hΓ.rot_ne r).symm, (hΓ.rot_rot_ne r).symm]),
    Finset.sum_insert (by simp [(hΓ.rot_rot_ne_rot r).symm]), Finset.sum_singleton]

/-- A sum over a hexagon is a sum over all points at its vertex in its sheet. -/
theorem hexagonSum_eq_sum_filter [DecidableEq V] (q : Γ.SidePoint L.mid L.corner → G) (r : D)
    (top : Bool) :
    hexagonSum L q r top =
      ∑ x ∈ Finset.univ.filter (fun x => Γ.vert x.1 = Γ.vert r ∧ x.2.2.1 = top), q x := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sigma, hexagonSum]
  have hset : ({r, Γ.rot r, Γ.rot (Γ.rot r)} : Finset D) =
      Finset.univ.filter fun d => Γ.vert d = Γ.vert r := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact Γ.vert_rot_apply r
      · rw [Γ.vert_rot_apply, Γ.vert_rot_apply]
    · exact L.trivalent.eq_or_eq_or_eq_of_vert_eq
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_sigma]
  by_cases hd : Γ.vert d = Γ.vert r
  · rw [if_pos hd]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_sigma, Fintype.sum_bool]
    cases top <;> simp [hd]
  · simp [hd]

/-- A function that is odd along chords sums to zero over each hexagon. -/
theorem hexagonSum_eq_zero {q : Γ.SidePoint L.mid L.corner → G}
    (hq : ∀ x, q (L.chord x) = -q x) (r : D) (top : Bool) : hexagonSum L q r top = 0 := by
  classical
  rw [hexagonSum_eq_sum_filter]
  refine Finset.sum_involution (fun x _ => L.chord x) (fun x _ => by rw [hq, add_neg_cancel])
    (fun x _ _ => L.chord_ne x) (fun x hx => ?_) fun x _ => L.chord_chord x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [L.chord_vert, L.chord_sheet]
  exact hx

/-- A function that is odd along chords sums to zero between the two ends of a chord. -/
theorem hexagonSum_between_eq_zero {q : Γ.SidePoint L.mid L.corner → G}
    (hq : ∀ x, q (L.chord x) = -q x) (x : Γ.SidePoint L.mid L.corner) :
    hexagonSum L (fun w => if w ≠ x ∧ arcPosition x w < arcPosition x (L.chord x) then q w else 0)
      x.1 x.2.2.1 = 0 := by
  classical
  rw [hexagonSum_eq_sum_filter, ← Finset.sum_filter, Finset.filter_filter]
  have hmem : ∀ w, (Γ.vert w.1 = Γ.vert x.1 ∧ w.2.2.1 = x.2.2.1) ∧
        w ≠ x ∧ arcPosition x w < arcPosition x (L.chord x) →
      (Γ.vert (L.chord w).1 = Γ.vert x.1 ∧ (L.chord w).2.2.1 = x.2.2.1) ∧
        L.chord w ≠ x ∧ arcPosition x (L.chord w) < arcPosition x (L.chord x) := by
    rintro w ⟨⟨hv, ht⟩, hne, hlt⟩
    refine ⟨⟨by rw [L.chord_vert, hv], by rw [L.chord_sheet, ht]⟩, fun e => ?_,
      L.noncrossing x w hv ht hne hlt⟩
    have hw : w = L.chord x := by rw [← e, L.chord_chord]
    rw [hw] at hlt
    exact lt_irrefl _ hlt
  refine Finset.sum_involution (fun w _ => L.chord w) (fun w _ => by rw [hq, add_neg_cancel])
    (fun w _ _ => L.chord_ne w) (fun w hw => ?_) fun w _ => L.chord_chord w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact hmem w hw

end LatticeConjectures
