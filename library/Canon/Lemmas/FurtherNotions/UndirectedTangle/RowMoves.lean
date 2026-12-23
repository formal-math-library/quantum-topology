/-
Moves of the diagrams in rows of framed tangles without directions.
-/
import Canon.Lemmas.BMW.TangleMoves
import Canon.Lemmas.Links3.Tangle.WhitneyTrick
import Canon.Published3.Tangle.UnorientedFramedTangle

/-!
# Diagrams in rows of one framed tangle

In the framed Turaev moves of diagrams in rows a crossing turns only at a maximum, and curls cancel
only on the right of a strand.  The moves at a minimum follow, and a curl on the left of a strand is
the curl with the same crossing on its right.

## Main definitions

* `FurtherNotions.UndirectedTangle.SameFramed`: two words of rows are diagrams of one framed tangle.

## Main results

* `FurtherNotions.UndirectedTangle.SameFramed.inside`: moves inside a diagram.
* `FurtherNotions.UndirectedTangle.SameFramed.turnMin`: a crossing turns at a minimum.
* `FurtherNotions.UndirectedTangle.SameFramed.curl`: a curl changes its side.
-/

open Diagram Diagram.Sliced
open Published3.UnorientedSlicedTangle (framedSetoid IsFramedMove)

namespace FurtherNotions.UndirectedTangle

/-- The words `w` and `w'` of rows are diagrams of one framed tangle with `b` ends at the bottom and
`t` at the top. -/
def SameFramed (b t : ℕ) (w w' : List (List Elementary)) : Prop :=
  ∃ (h : IsSliced w b t) (h' : IsSliced w' b t), (framedSetoid b t).r ⟨w, h⟩ ⟨w', h'⟩

/-- The crossing in which the strand from the bottom left is in front, or the other one. -/
def cross (p : Bool) : Elementary := bif p then .crossPos else .crossNeg

namespace SameFramed

variable {w w' w'' L R : List (List Elementary)} {b t b' t' : ℕ}

theorem refl (h : IsSliced w b t) : SameFramed b t w w := ⟨h, h, .refl _⟩

theorem symm : SameFramed b t w w' → SameFramed b t w' w := fun ⟨h, h', e⟩ => ⟨h', h, .symm _ _ e⟩

theorem trans : SameFramed b t w w' → SameFramed b t w' w'' → SameFramed b t w w'' :=
  fun ⟨h, _, e⟩ ⟨_, h'', e'⟩ => ⟨h, h'', .trans _ _ _ e e'⟩

/-- Two diagrams of one framed tangle may be exchanged inside a diagram, between other rows and
between vertical strands. -/
theorem inside (h : SameFramed b t L R) (u v : List (List Elementary)) (l r : ℕ)
    (hw : w = u ++ L.map (pad l r) ++ v := by decide +revert)
    (hw' : w' = u ++ R.map (pad l r) ++ v := by decide +revert)
    (hu : IsSliced u (l + t + r) t' := by decide +revert)
    (hv : IsSliced v b' (l + b + r) := by decide +revert) : SameFramed b' t' w w' := by
  obtain ⟨hL, hR, e⟩ := h
  have hs (D : {w // IsSliced w b t}) : IsSliced (u ++ D.1.map (pad l r) ++ v) b' t' :=
    isSliced_stack (isSliced_stack hu (isSliced_padded D.2 l r)) hv
  subst hw hw'
  refine ⟨hs ⟨L, hL⟩, hs ⟨R, hR⟩, ?_⟩
  suffices H : ∀ D E, (framedSetoid b t).r D E → (framedSetoid b' t').r ⟨_, hs D⟩ ⟨_, hs E⟩ from
    H _ _ e
  intro D E e
  induction e with
  | rel D E h =>
    obtain ⟨u', v', M, N, l', r', hm, hD, hE⟩ := h
    exact .rel _ _ ⟨u ++ u'.map (pad l r), v'.map (pad l r) ++ v, M, N, l + l', r' + r, hm,
      by simp [hD, pad_pad], by simp [hE, pad_pad]⟩
  | refl D => exact .refl _
  | symm D E _ ih => exact .symm _ _ ih
  | trans D E F _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem map_pad_zero (w : List (List Elementary)) : w.map (pad 0 0) = w := by
  simp [show pad 0 0 = id from funext pad_zero_zero]

/-- Diagrams of one framed tangle may be exchanged in a stack. -/
theorem stack {m : ℕ} (h : SameFramed b m w w') (h' : SameFramed m t L R) :
    SameFramed b t (L ++ w) (R ++ w') :=
  trans (w' := R ++ w)
    (h'.inside [] w 0 0 (by simp [map_pad_zero]) (by simp [map_pad_zero]) (by simp [IsSliced])
      (by simpa using h.1))
    (h.inside R [] 0 0 (by simp [map_pad_zero]) (by simp [map_pad_zero]) (by simpa using h'.2.1)
      (by simp [IsSliced]))

/-- Regular isotopies keep the framed tangle. -/
theorem of_regular : RegularEq b t w w' → SameFramed b t w w' := fun ⟨h, h', e⟩ =>
  ⟨h, h', Relation.EqvGen.mono (fun _ _ ⟨u, v, M, N, l, r, hm, e⟩ =>
    ⟨u, v, M, N, l, r, .inr hm, e⟩) _ _ e⟩

/-- The framed moves keep the framed tangle. -/
theorem of_move (h : IsFramedMove L R := by exact .inr (.inl (by decide)))
    (hL : IsSliced L b t := by decide) (hR : IsSliced R b t := by decide) : SameFramed b t L R :=
  ⟨hL, hR, .rel _ _ ⟨[], [], L, R, 0, 0, h, by simp [map_pad_zero], by simp [map_pad_zero]⟩⟩

/-- A row of vertical strands is no row. -/
theorem strands (k : ℕ) : SameFramed k k [.replicate k .id] [] :=
  of_regular (regularEq_strands k)

/-- Pieces side by side may be drawn at different heights, the left ones on top. -/
theorem split (s s' : List Elementary) :
    SameFramed (simpleEnds (s ++ s') false) (simpleEnds (s ++ s') true) [s ++ s']
      [s ++ .replicate (simpleEnds s' true) .id, .replicate (simpleEnds s false) .id ++ s'] := by
  simpa [pad_zero_zero] using of_regular (regularEq_split 0 0 s s')

/-- Pieces side by side may be drawn one on top of the other in either order. -/
theorem exchange (s s' : List Elementary) :
    SameFramed (simpleEnds (s ++ s') false) (simpleEnds (s ++ s') true)
      [s ++ .replicate (simpleEnds s' true) .id, .replicate (simpleEnds s false) .id ++ s']
      [.replicate (simpleEnds s true) .id ++ s', s ++ .replicate (simpleEnds s' false) .id] :=
  (split s s').symm.trans (by simpa [pad_zero_zero] using of_regular (regularEq_split' 0 0 s s'))

/-- A maximum and a minimum on the right of its left leg make a vertical strand. -/
theorem zig : SameFramed 1 1 [[.id, .max], [.min, .id]] [] := trans of_move (strands 1)

/-- A maximum and a minimum on the left of its right leg make a vertical strand. -/
theorem zag : SameFramed 1 1 [[.max, .id], [.id, .min]] [] := trans of_move (strands 1)

/-- Opposite crossings cancel. -/
theorem inv (p : Bool) : SameFramed 2 2 [[cross !p], [cross p]] [] :=
  match p with
  | true => trans of_move (strands 2)
  | false => trans of_move (strands 2)

/-- The third Reidemeister move. -/
theorem third : SameFramed 3 3 [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]]
    [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] :=
  of_move

/-- A crossing at the left leg of a maximum is the opposite crossing at its right leg. -/
theorem turnMax (p : Bool) :
    SameFramed 3 1 [[.id, .max], [cross p, .id]] [[.max, .id], [.id, cross !p]] :=
  match p with
  | true => of_move
  | false => of_move

/-- A crossing at the right leg of a minimum is the opposite crossing at its left leg. -/
theorem turnMin (p : Bool) :
    SameFramed 1 3 [[cross p, .id], [.id, .min]] [[.id, cross !p], [.min, .id]] :=
  trans (w' := [[.id, .max, .id, .id], [.min, .id, .id, .id], [cross p, .id], [.id, .min]])
    (zig.symm.inside [] [[cross p, .id], [.id, .min]] 0 2) <|
  trans (w' := [[.id, .max, .id, .id], [.id, .id, cross p, .id], [.min, .id, .id, .id],
      [.id, .min]])
    ((exchange [.min] [cross p, .id]).inside [[.id, .max, .id, .id]] [[.id, .min]] 0 0) <|
  trans (w' := [[.id, .id, .max, .id], [.id, cross !p, .id, .id], [.min, .id, .id, .id],
      [.id, .min]])
    (by simpa using
      (turnMax !p).symm.inside [] [[.min, .id, .id, .id], [.id, .min]] 1 1) <|
  trans (w' := [[.id, .id, .max, .id], [.id, cross !p, .id, .id], [.id, .id, .id, .min],
      [.min, .id]])
    ((exchange [.min] [.id, .min]).inside [[.id, .id, .max, .id], [.id, cross !p, .id, .id]]
      [] 0 0) <|
  trans (w' := [[.id, .id, .max, .id], [.id, .id, .id, .min], [.id, cross !p], [.min, .id]])
    ((exchange [.id, cross !p] [.min]).inside [[.id, .id, .max, .id]] [[.min, .id]] 0 0)
    (zag.inside [] [[.id, cross !p], [.min, .id]] 2 0)

/-- A strand that crosses the legs of a maximum from the left may stay on the left. -/
theorem slideMax (p : Bool) :
    SameFramed 3 1 [[.max, .id], [.id, cross p], [cross p, .id]] [[.id, .max]] :=
  trans (w' := [[.id, .max], [cross !p, .id], [cross p, .id]])
    (by simpa using (turnMax !p).symm.inside [] [[cross p, .id]] 0 0)
    ((inv p).inside [[.id, .max]] [] 0 1)

/-- A strand that crosses the legs of a maximum from the right may stay on the right. -/
theorem slideMax' (p : Bool) :
    SameFramed 3 1 [[.id, .max], [cross p, .id], [.id, cross p]] [[.max, .id]] :=
  trans (w' := [[.max, .id], [.id, cross !p], [.id, cross p]])
    ((turnMax p).inside [] [[.id, cross p]] 0 0) ((inv p).inside [[.max, .id]] [] 1 0)

/-- A strand that crosses the legs of a minimum from the left may start on the right. -/
theorem slideMin (p : Bool) :
    SameFramed 1 3 [[.id, cross p], [cross p, .id], [.id, .min]] [[.min, .id]] :=
  trans (w' := [[.id, cross p], [.id, cross !p], [.min, .id]])
    ((turnMin p).inside [[.id, cross p]] [] 0 0)
    (by simpa using (inv !p).inside [] [[.min, .id]] 1 0)

/-- A strand that crosses the legs of a minimum from the right may start on the left. -/
theorem slideMin' (p : Bool) :
    SameFramed 1 3 [[cross p, .id], [.id, cross p], [.min, .id]] [[.id, .min]] :=
  trans (w' := [[cross p, .id], [cross !p, .id], [.id, .min]])
    (by simpa using (turnMin !p).symm.inside [[cross p, .id]] [] 0 0)
    (by simpa using (inv !p).inside [] [[.id, .min]] 0 1)

/-- Opposite curls on the right of a strand cancel. -/
theorem curls (p : Bool) : SameFramed 1 1 [[.id, .max], [cross !p, .id], [.id, .min], [.id, .max],
    [cross p, .id], [.id, .min]] [] :=
  match p with
  | true => trans (of_move (.inl ⟨rfl, .inr rfl⟩)) (strands 1)
  | false => trans (of_move (.inl ⟨rfl, .inl rfl⟩)) (strands 1)

/-- Opposite curls on the two sides of a strand cancel. -/
theorem whitney (p : Bool) : SameFramed 1 1 [[.id, .max], [cross !p, .id], [.id, .min], [.max, .id],
    [.id, cross p], [.min, .id]] [] :=
  of_regular ⟨by decide +revert, rfl, by
    cases p
    exacts [Quotient.exact Published3.WhitneyTrick.mk_curl_crossPos,
      Quotient.exact Published3.WhitneyTrick.mk_curl_crossNeg]⟩

/-- A curl on the left of a strand is the curl on its right with the same crossing. -/
theorem curl (p : Bool) : SameFramed 1 1 [[.max, .id], [.id, cross p], [.min, .id]]
    [[.id, .max], [cross p, .id], [.id, .min]] :=
  trans (w' := [[.id, .max], [cross p, .id], [.id, .min], [.id, .max], [cross !p, .id],
      [.id, .min], [.max, .id], [.id, cross p], [.min, .id]])
    (by simpa using (curls !p).symm.inside [] [[.max, .id], [.id, cross p], [.min, .id]] 0 0)
    ((whitney p).inside [[.id, .max], [cross p, .id], [.id, .min]] [] 0 0)

end SameFramed

end FurtherNotions.UndirectedTangle
