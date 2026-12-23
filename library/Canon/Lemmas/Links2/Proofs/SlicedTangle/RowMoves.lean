/-
Further moves of tangle diagrams that are given by rows of elementary pieces.
-/
import Canon.Lemmas.BMW.TangleMoves
import Canon.Published2.SlicedTangle

/-!
# Moves that follow from the official ones

The official isotopy of tangle diagrams without directions has few moves: a crossing turns only at a
maximum, and a curl is taken away only on the right of a strand. The other moves of Turaev follow.

## Main definition

* `Published2.Links.RowIsotopy.Same`: two words of rows are isotopic diagrams.

## Main results

* `Same.slideMax`, `Same.slideMin`: a strand passes a maximum or a minimum.
* `Same.curlLeft`: a curl on the left of a strand is taken away.
-/

namespace Published2.Links.RowIsotopy

open Diagram Diagram.Sliced

/-- The words `w` and `w'` are isotopic diagrams with `b` ends below and `t` above. -/
def Same (b t : ℕ) (w w' : List (List Elementary)) : Prop :=
  ∃ (h : IsSliced w b t) (h' : IsSliced w' b t), SlicedTangle.IsIsotopic ⟨w, h⟩ ⟨w', h'⟩

namespace Same

variable {w w' w'' L R : List (List Elementary)} {b t b' t' : ℕ}

theorem symm : Same b t w w' → Same b t w' w := fun ⟨h, h', e⟩ => ⟨h', h, .symm _ _ e⟩

theorem trans : Same b t w w' → Same b t w' w'' → Same b t w w'' :=
  fun ⟨h, _, e⟩ ⟨_, h'', e'⟩ => ⟨h, h'', .trans _ _ _ e e'⟩

/-- An isotopy may be made inside a diagram, between other rows and between vertical strands. -/
theorem inside (h : Same b t L R) (u v : List (List Elementary)) (l r : ℕ)
    (hw : w = u ++ L.map (pad l r) ++ v := by decide +revert)
    (hw' : w' = u ++ R.map (pad l r) ++ v := by decide +revert)
    (hu : IsSliced u (l + t + r) t' := by decide +revert)
    (hv : IsSliced v b' (l + b + r) := by decide +revert) : Same b' t' w w' := by
  obtain ⟨hL, hR, e⟩ := h
  have hs {W : List (List Elementary)} (hW : IsSliced W b t) :
      IsSliced (u ++ W.map (pad l r) ++ v) b' t' :=
    isSliced_stack (isSliced_stack hu (isSliced_padded hW l r)) hv
  subst hw hw'
  refine ⟨hs hL, hs hR, ?_⟩
  suffices H : ∀ D D' : {w // IsSliced w b t}, SlicedTangle.IsIsotopic D D' →
      SlicedTangle.IsIsotopic ⟨_, hs D.2⟩ ⟨_, hs D'.2⟩ from H _ _ e
  intro D D' e
  induction e with
  | refl D => exact .refl _
  | symm D D' _ ih => exact .symm _ _ ih
  | trans D D' D'' _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel D D' h =>
    refine .rel _ _ (h.imp ?_ ?_)
    · rintro ⟨u', v', L', R', l', r', hm, hD, hD'⟩
      exact ⟨u ++ u'.map (pad l r), v'.map (pad l r) ++ v, L', R', l + l', r' + r, hm,
        by simp [hD, pad_pad], by simp [hD', pad_pad]⟩
    · rintro ⟨u', v', l', r', X, hX, hD, hD'⟩
      exact ⟨u ++ u'.map (pad l r), v'.map (pad l r) ++ v, l + l', r' + r, X, hX,
        by simp [hD, pad_pad], by simp [hD', pad_pad]⟩

/-- Regular isotopies are isotopies. -/
theorem of_regular : RegularEq b t w w' → Same b t w w' := fun ⟨h, h', e⟩ =>
  ⟨h, h', Relation.EqvGen.mono (fun _ _ => Or.inl) _ _ e⟩

theorem map_pad_zero (W : List (List Elementary)) : W.map (pad 0 0) = W := by
  simp [show pad 0 0 = id from funext pad_zero_zero]

/-- One of the official local moves. -/
theorem of_move (h : (L, R) ∈ regularMoves := by decide)
    (hL : IsSliced L b t := by decide) (hR : IsSliced R b t := by decide) : Same b t L R :=
  ⟨hL, hR, .rel _ _ (Or.inl
    ⟨[], [], L, R, 0, 0, Or.inl h, by simp [map_pad_zero], by simp [map_pad_zero]⟩)⟩

/-- A row of vertical strands is no row. -/
theorem strands (k : ℕ) : Same k k [.replicate k .id] [] := of_regular (regularEq_strands k)

/-- Pieces side by side may be drawn one above the other in either order. -/
theorem exchange (s s' : List Elementary) :
    Same (simpleEnds (s ++ s') false) (simpleEnds (s ++ s') true)
      [s ++ .replicate (simpleEnds s' true) .id, .replicate (simpleEnds s false) .id ++ s']
      [.replicate (simpleEnds s true) .id ++ s', s ++ .replicate (simpleEnds s' false) .id] := by
  have h := (regularEq_split 0 0 s s').symm.trans (regularEq_split' 0 0 s s')
  simp only [pad_zero_zero, Nat.zero_add, Nat.add_zero] at h
  exact of_regular h

/-- A maximum with a minimum on the right of its left leg is straightened. -/
theorem zigzag : Same 1 1 [[.id, .max], [.min, .id]] [] := trans of_move (strands 1)

/-- A maximum with a minimum on the left of its right leg is straightened. -/
theorem zigzag' : Same 1 1 [[.max, .id], [.id, .min]] [] := trans of_move (strands 1)

end Same

/-- The crossing in which the strand from the lower left passes over, or under. -/
def cross (o : Bool) : Elementary := if o then .crossPos else .crossNeg

namespace Same

theorem second : ∀ o : Bool, Same 2 2 [[cross o], [cross (!o)]] []
  | true => trans of_move (strands 2)
  | false => trans of_move (strands 2)

/-- A crossing passes from one side of a maximum to the other. -/
theorem turn : ∀ o : Bool, Same 3 1 [[.id, .max], [cross (!o), .id]] [[.max, .id], [.id, cross o]]
  | true => of_move
  | false => of_move

/-- A crossing is the other crossing, turned by a right angle. -/
theorem quarter (o : Bool) :
    Same 2 2 [[cross o]] [[.id, .id, .max], [.id, cross (!o), .id], [.min, .id, .id]] := by
  refine symm (trans (w' := [[.id, .max, .id], [.id, .id, cross o], [.min, .id, .id]])
    ((turn o).inside [] [[.min, .id, .id]] 1 0) ?_)
  refine trans (w' := [[.id, .max, .id], [.min, .id, .id], [cross o]])
    ((exchange [.min] [cross o]).symm.inside [[.id, .max, .id]] [] 0 0) ?_
  exact zigzag.inside [] [[cross o]] 0 1

/-- A crossing passes from one side of a minimum to the other. -/
theorem turnMin (o : Bool) :
    Same 1 3 [[cross o, .id], [.id, .min]] [[.id, cross (!o)], [.min, .id]] := by
  refine trans (w' := [[.id, .id, .max, .id], [.id, cross (!o), .id, .id], [.min, .id, .id, .id],
    [.id, .min]]) ((quarter o).inside [] [[.id, .min]] 0 1) ?_
  refine trans (w' := [[.id, .id, .max, .id], [.id, cross (!o), .id, .id], [.id, .id, .id, .min],
    [.min, .id]]) ((exchange [.min] [.id, .min]).inside
      [[.id, .id, .max, .id], [.id, cross (!o), .id, .id]] [] 0 0) ?_
  refine trans (w' := [[.id, .id, .max, .id], [.id, .id, .id, .min], [.id, cross (!o)],
    [.min, .id]]) ((exchange [.id, cross (!o)] [.min]).inside
      [[.id, .id, .max, .id]] [[.min, .id]] 0 0) ?_
  exact zigzag'.inside [] [[.id, cross (!o)], [.min, .id]] 2 0

/-- A strand passes a maximum. -/
theorem slideMax (o : Bool) :
    Same 3 1 [[.max, .id], [.id, cross o], [cross o, .id]] [[.id, .max]] :=
  trans (w' := [[.id, .max], [cross (!o), .id], [cross o, .id]])
    ((turn o).symm.inside [] [[cross o, .id]] 0 0) ((second (!o)).inside [[.id, .max]] [] 0 1)

/-- A strand passes a minimum. -/
theorem slideMin (o : Bool) :
    Same 1 3 [[.id, cross o], [cross o, .id], [.id, .min]] [[.min, .id]] :=
  trans (w' := [[.id, cross o], [.id, cross (!o)], [.min, .id]])
    ((turnMin o).inside [[.id, cross o]] [] 0 0) ((second o).inside [] [[.min, .id]] 1 0)

/-- A curl on the right of a strand is taken away. -/
theorem curl (o : Bool) : Same 1 1 [[.id, .max], [cross o, .id], [.id, .min]] [] := by
  refine trans (w' := [[.id]]) ⟨by decide +revert, by decide, .rel _ _ (Or.inr
    ⟨[], [], 0, 0, cross o, by decide +revert, by decide +revert, by decide⟩)⟩ (strands 1)

/-- A curl at a minimum is taken away. -/
theorem curlMin (o : Bool) : Same 0 2 [[cross o], [.min]] [[.min]] := by
  refine trans (w' := [[.id, .max, .id], [.min, .id, .id], [cross o], [.min]])
    (zigzag.symm.inside [] [[cross o], [.min]] 0 1) ?_
  refine trans (w' := [[.id, .max, .id], [.id, .id, cross o], [.min, .id, .id], [.min]])
    ((exchange [.min] [cross o]).inside [[.id, .max, .id]] [[.min]] 0 0) ?_
  refine trans (w' := [[.id, .max, .id], [.id, .id, cross o], [.id, .id, .min], [.min]])
    ((exchange [.min] [.min]).inside [[.id, .max, .id], [.id, .id, cross o]] [] 0 0) ?_
  refine trans (w' := [[.id, .id, .max], [.id, cross (!o), .id], [.id, .id, .min], [.min]])
    ((turn o).symm.inside [] [[.id, .id, .min], [.min]] 1 0) ?_
  exact (curl (!o)).inside [] [[.min]] 1 0

/-- A curl on the left of a strand is taken away. -/
theorem curlLeft (o : Bool) : Same 1 1 [[.max, .id], [.id, cross o], [.min, .id]] [] := by
  refine trans (w' := [[.id, .max], [cross (!o), .id], [.min, .id]])
    ((turn o).symm.inside [] [[.min, .id]] 0 0) ?_
  exact trans (w' := [[.id, .max], [.min, .id]])
    ((curlMin (!o)).inside [[.id, .max]] [] 0 1) zigzag

end Same

end Published2.Links.RowIsotopy
