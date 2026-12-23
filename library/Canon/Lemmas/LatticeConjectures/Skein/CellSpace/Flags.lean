import Canon.LatticeConjectures.PlaquetteCurves.CellulatedSpace
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight
import Mathlib.Data.Fin.Rev

/-!
# The changes of the flags of plaquette curves

A flag of plaquette curves is a point on the middle of an edge with one of its two sides. These
are the darts of the changes of a flag and the walk of a change of the edge across corners; that
the four changes are involutions without fixed points is shown beside their definition.

## Main results

* `LatticeConjectures.PlaquetteCurves.otherEdge_eq_iterate_cornerStep`: the change of the edge is
  where the steps across corners reach a middle.
-/

namespace LatticeConjectures.PlaquetteCurves

open CombinatorialMapB Function

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- Two points on middles of edges are equal when dart, sheet and number agree. -/
theorem middlePoint_ext {d d' : D} {top top' : Bool}
    {i : Fin (Γ.sidePoints L.mid L.corner d false top)}
    {i' : Fin (Γ.sidePoints L.mid L.corner d' false top')} (hd : d = d') (ht : top = top')
    (hi : (i : ℕ) = i') :
    (⟨d, false, top, i⟩ : Γ.SidePoint L.mid L.corner) = ⟨d', false, top', i'⟩ := by
  subst hd ht
  rw [Fin.ext hi]

/-- The change of the vertex crosses the middle of the edge and exchanges the sides. -/
theorem otherEnd_eq :
    ∀ f : L.Flag, L.otherEnd f = (⟨joinPoint f.1.1, (joinPoint_side _).trans f.1.2⟩, !f.2)
  | (⟨⟨_, false, _, _⟩, _⟩, _) => rfl
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The dart at the other end. -/
theorem dart_otherEnd : ∀ f : L.Flag, (L.otherEnd f).1.1.1 = Γ.flip f.1.1.1
  | (⟨⟨_, false, _, _⟩, _⟩, _) => rfl
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The dart of the change of the two-cell. -/
theorem otherCell_dart : ∀ f : L.Flag, (L.otherCell f).1.1.1 = f.1.1.1
  | (⟨⟨d, false, top, i⟩, _⟩, true) => by simp only [otherCell]; split_ifs <;> rfl
  | (⟨⟨d, false, top, i⟩, _⟩, false) => by simp only [otherCell]; split_ifs <;> rfl
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- One step along a curve away from a corner: across the corner and along the next chord, after
which the side has changed places; at the middle of an edge there is no step. -/
def cornerStep (y : Γ.SidePoint L.mid L.corner × Bool) : Γ.SidePoint L.mid L.corner × Bool :=
  if y.1.2.1 then (L.chord (joinPoint y.1), !y.2) else y

/-- The iterates of a step across a corner follow the curve. -/
theorem iterate_cornerStep (x : Γ.SidePoint L.mid L.corner) (s : Bool) {k : ℕ}
    (hk : ∀ j, j < k → (L.next^[j + 1] x).2.1 = true) :
    ∀ j, j ≤ k → L.cornerStep^[j] (L.chord x, !s) = (L.chord (L.next^[j] x), not^[j + 1] s)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [iterate_succ_apply', iterate_cornerStep x s hk j (by omega)]
    have hc : (L.chord (L.next^[j] x)).2.1 = true := by
      have h := hk j (by omega)
      rwa [iterate_succ_apply', next, joinPoint_side] at h
    simp only [cornerStep, hc, if_true, iterate_succ_apply' not (j + 1)]
    rw [iterate_succ_apply' L.next]
    rfl

/-- The number of steps to the next middle is less than the number of points. -/
theorem lt_card_sidePoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) {k : ℕ}
    (hk : ∀ j, j < k → (L.next^[j + 1] x).2.1 = true) :
    k < Nat.card (Γ.SidePoint L.mid L.corner) := by
  have hinj : Injective fun j : Fin (k + 1) => L.next^[(j : ℕ)] x := by
    intro a b h
    by_contra hne
    wlog hab : (a : ℕ) < b generalizing a b
    · exact this h.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hab) fun e => hne (Fin.ext e).symm)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hab
    simp only [hc, add_assoc, iterate_add_apply] at h
    have h' : x = L.next^[c + 1] x := L.isCurveFamily.next_injective.iterate _ h
    have := hk c (by omega)
    rw [← h', hx] at this
    exact absurd this (by simp)
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at this
  omega

/-- The change of the edge is where any number of steps across corners reach a middle. -/
theorem otherEdge_eq_iterate_cornerStep (f : L.Flag) {n : ℕ}
    (hn : (L.cornerStep^[n] (L.chord f.1.1, !f.2)).1.2.1 = false) :
    L.otherEdge f = (⟨(L.cornerStep^[n] (L.chord f.1.1, !f.2)).1, hn⟩,
      (L.cornerStep^[n] (L.chord f.1.1, !f.2)).2) := by
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  rcases le_or_gt k n with hkn | hkn
  · have hfix : L.cornerStep (L.chord (L.next^[k] f.1.1), not^[k + 1] f.2) =
        (L.chord (L.next^[k] f.1.1), not^[k + 1] f.2) := by
      have hside : (L.chord (L.next^[k] f.1.1)).2.1 = false := by
        rwa [iterate_succ_apply', next, joinPoint_side] at hend
      simp [cornerStep, hside]
    have hy : L.cornerStep^[n] (L.chord f.1.1, !f.2) =
        (L.chord (L.next^[k] f.1.1), not^[k + 1] f.2) := by
      rw [← Nat.sub_add_cancel hkn, iterate_add_apply, L.iterate_cornerStep _ _ hk k le_rfl]
      exact iterate_fixed hfix _
    rw [L.otherEdge_eq f hk hend]
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hy).symm) (congrArg Prod.snd hy).symm
  · rw [L.iterate_cornerStep _ _ hk n hkn.le] at hn
    have h := hk n hkn
    rw [iterate_succ_apply', next, joinPoint_side, hn] at h
    exact absurd h Bool.false_ne_true

/-- As many steps across corners as there are points reach a middle. -/
theorem cornerStep_card_side (f : L.Flag) :
    (L.cornerStep^[Nat.card (Γ.SidePoint L.mid L.corner)] (L.chord f.1.1, !f.2)).1.2.1 = false := by
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  have hside : (L.chord (L.next^[k] f.1.1)).2.1 = false := by
    rwa [iterate_succ_apply', next, joinPoint_side] at hend
  rw [← Nat.sub_add_cancel (L.lt_card_sidePoint f.1.2 hk).le, iterate_add_apply,
    L.iterate_cornerStep _ _ hk k le_rfl, iterate_fixed (by simp [cornerStep, hside]) _]
  exact hside

end LatticeConjectures.PlaquetteCurves
