/-
The framed tangles of diagrams in rows are the framed tangles in a box.
-/
import Canon.Lemmas.BMW.TangleEval.Invariance
import Canon.Lemmas.BorderedKnot.Invariance.Topology.WordSteps
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Drawn

/-!
# Framed tangles by diagrams and in a box

The library presents framed tangles without directions also by diagrams in rows, up to the framed
Turaev moves.  These are the framed tangles without directions in a box, with the same composites.

## Main definitions

* `FurtherNotions.UndirectedTangle.framedEquiv`: the framed tangles agree.

## Main results

* `FurtherNotions.UndirectedTangle.ofRows_eq_of_isFramedStep`: a framed Turaev move keeps the tangle.
* `FurtherNotions.UndirectedTangle.sameFramed_of_ofRows_eq`: diagrams of one tangle differ by moves.
* `FurtherNotions.UndirectedTangle.framedEquiv_comp`: the composites agree.
-/

open Autonomous.WordCat (Slab Gen IsPath Basic Step homMk_sound isPath_append_iff)
open CategoryTheory (MonoidalQuotient)
open Diagram Diagram.Sliced
open FurtherTheory.CylinderValues (slabPicture)
open Published3 (UnorientedFramedTangle)
open Published3.UnorientedSlicedTangle (IsFramedMove IsFramedStep framedSetoid)
open TangleB.FramedHom (stacking)
open TangleB.RibbonCat (sig ofWord proj isPath_src_unique isPath_tgt_unique exists_isPath_of_map)
open scoped CategoryTheory.MonoidalCategory

noncomputable section

namespace FurtherNotions.UndirectedTangle

variable {a b k m n : ℕ} {u v u' v' : List Bool} {W W' : List (Slab sig)}
  {w w' w'' L R : List (List Elementary)}

/-! ### Diagrams that differ by moves -/

/-- The words `w` and `w'` of rows draw one framed tangle with `m` ends at the bottom and `n` at the
top. -/
def SameDrawn (m n : ℕ) (w w' : List (List Elementary)) : Prop :=
  ∃ (h : IsSliced w m n) (h' : IsSliced w' m n), ofRows w h = ofRows w' h'

namespace SameDrawn

theorem symm : SameDrawn m n w w' → SameDrawn m n w' w := fun ⟨h, h', e⟩ => ⟨h', h, e.symm⟩

theorem trans : SameDrawn m n w w' → SameDrawn m n w' w'' → SameDrawn m n w w'' :=
  fun ⟨h, _, e⟩ ⟨_, h'', e'⟩ => ⟨h, h'', e.trans e'⟩

/-- Diagrams of one framed tangle may be exchanged inside a diagram. -/
theorem inside (h : SameDrawn a b L R) {u v : List (List Elementary)} {l r : ℕ}
    (hu : IsSliced u (l + b + r) n) (hv : IsSliced v m (l + a + r)) :
    SameDrawn m n (u ++ L.map (pad l r) ++ v) (u ++ R.map (pad l r) ++ v) := by
  obtain ⟨hL, hR, e⟩ := h
  rw [Nat.add_assoc] at hu hv
  have key {M : List (List Elementary)} (hM : IsSliced M a b) : ∃ h,
      ofRows (u ++ M.map (pad l r) ++ v) h = comp (ofRows v hv)
        (comp (tensor (strands l) (tensor (ofRows M hM) (strands r))) (ofRows u hu)) := by
    have h := isSliced_padded hM l r
    rw [Nat.add_assoc, Nat.add_assoc] at h
    exact ⟨isSliced_stack (isSliced_stack hu h) hv,
      by rw [tensor_ofRows hM l r h, comp_ofRows, comp_ofRows]⟩
  obtain ⟨h₁, e₁⟩ := key hL
  obtain ⟨h₂, e₂⟩ := key hR
  exact ⟨h₁, h₂, by rw [e₁, e₂, e]⟩

/-- Diagrams with the same pieces one after the other draw one framed tangle. -/
theorem of_pictures (h : IsSliced w m n) (h' : IsSliced w' m n) (e : pictures w = pictures w') :
    SameDrawn m n w w' := by
  obtain ⟨u, v, W, hW, e', hu, hv⟩ := exists_slabs h
  exact ⟨h, h', (ofRows_eq h e' hW hu hv).trans (ofRows_eq h' (e'.trans e) hW hu hv).symm⟩

/-- Words of slabs with one morphism of the presented ribbon category draw one framed tangle. -/
theorem of_ofWord {hW : IsPath u W v} {hW' : IsPath u W' v} (e : ofWord W hW = ofWord W' hW')
    (hu : u.length = m := by rfl) (hv : v.length = n := by rfl)
    (h : W.map slabPicture = pictures w := by rfl) (h' : W'.map slabPicture = pictures w' := by rfl)
    (hw : IsSliced w m n := by decide) (hw' : IsSliced w' m n := by decide) :
    SameDrawn m n w w' :=
  ⟨hw, hw', by
    rw [ofRows_eq hw h hW hu hv, ofRows_eq hw' h' hW' hu hv, ← stacking.real_ofWord,
      ← stacking.real_ofWord, e]⟩

/-- Opposite crossings cancel. -/
theorem inv (p : Bool) : SameDrawn 2 2 [[cross !p], [cross p]] [] :=
  have e := MonoidalQuotient.functor_map_eq (TangleB.RibbonCat.Rel.inv p true true)
  of_ofWord (W := [⟨[], .box (p, true, true), []⟩, ⟨[], .box (!p, true, true), []⟩]) (W' := [])
    (hW := ⟨rfl, rfl, rfl⟩) (hW' := rfl) e (h := by cases p <;> rfl) (hw := by cases p <;> decide)

/-- The third Reidemeister move. -/
theorem third : SameDrawn 3 3 [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]]
    [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] :=
  have e := MonoidalQuotient.functor_map_eq (TangleB.RibbonCat.Rel.yangBaxter true true true)
  of_ofWord (W := [⟨[], .box (true, true, true), [true]⟩, ⟨[true], .box (true, true, true), []⟩,
      ⟨[], .box (true, true, true), [true]⟩])
    (W' := [⟨[true], .box (true, true, true), []⟩, ⟨[], .box (true, true, true), [true]⟩,
      ⟨[true], .box (true, true, true), []⟩]) (hW := ⟨rfl, rfl, rfl, rfl⟩)
    (hW' := ⟨rfl, rfl, rfl, rfl⟩) e

/-- A maximum and a minimum on the right of its left leg make a vertical strand. -/
theorem zig : SameDrawn 1 1 [[.id, .max], [.min, .id]] [] :=
  have e := congrArg proj.map (homMk_sound (Step.mk [] [] (Basic.zig (S := sig) [] [] true)))
  of_ofWord (W := [⟨[], .cup true, [true]⟩, ⟨[true], .cap true, []⟩]) (W' := [])
    (hW := ⟨rfl, rfl, rfl⟩) (hW' := rfl) e

/-- A maximum and a minimum on the left of its right leg make a vertical strand. -/
theorem zag : SameDrawn 1 1 [[.max, .id], [.id, .min]] [] :=
  have e := congrArg proj.map (homMk_sound (Step.mk [] [] (Basic.zag (S := sig) [] [] true)))
  of_ofWord (W := [⟨[false], .cup true, []⟩, ⟨[], .cap true, [false]⟩]) (W' := [])
    (hW := ⟨rfl, rfl, rfl⟩) (hW' := rfl) e

/-- The crossing `crossPos` at the left leg of a maximum is the opposite one at its right leg. -/
theorem turn : SameDrawn 3 1 [[.id, .max], [.crossPos, .id]] [[.max, .id], [.id, .crossNeg]] :=
  have e := MonoidalQuotient.functor_map_eq (TangleB.RibbonCat.Rel.capLeft true true)
  have h : SameDrawn 3 1 [[.id, .max], [.crossPos, .id], [.id, .crossPos]] [[.max, .id]] :=
    of_ofWord (W := [⟨[false], .box (true, true, true), []⟩, ⟨[], .box (true, false, true), [true]⟩,
      ⟨[true], .cap true, []⟩]) (W' := [⟨[], .cap true, [true]⟩]) (hW := ⟨rfl, rfl, rfl, rfl⟩)
      (hW' := ⟨rfl, rfl⟩) e
  (((inv false).inside (u := [[.id, .max], [.crossPos, .id]]) (v := []) (l := 1) (r := 0)
    (by decide) rfl).symm.trans (h.inside (u := []) (v := [[.id, .crossNeg]]) (l := 0) (r := 0)
      rfl (by decide)) :)

/-- The crossing `crossNeg` at the left leg of a maximum is the opposite one at its right leg. -/
theorem turn' : SameDrawn 3 1 [[.id, .max], [.crossNeg, .id]] [[.max, .id], [.id, .crossPos]] :=
  have e := MonoidalQuotient.functor_map_eq (TangleB.RibbonCat.Rel.capRight true true)
  have h : SameDrawn 3 1 [[.max, .id], [.id, .crossPos], [.crossPos, .id]] [[.id, .max]] :=
    of_ofWord (W := [⟨[], .box (true, true, false), [true]⟩, ⟨[false], .box (true, true, true), []⟩,
      ⟨[], .cap true, [true]⟩]) (W' := [⟨[true], .cap true, []⟩]) (hW := ⟨rfl, rfl, rfl, rfl⟩)
      (hW' := ⟨rfl, rfl⟩) e
  ((h.inside (u := []) (v := [[.crossNeg, .id]]) (l := 0) (r := 0) rfl (by decide)).symm.trans
    ((inv false).inside (u := [[.max, .id], [.id, .crossPos]]) (v := []) (l := 0) (r := 1)
      (by decide) rfl) :)

/-- Opposite curls on the right of a strand cancel. -/
theorem curls (p : Bool) : SameDrawn 1 1 [[.id, .max], [cross !p, .id], [.id, .min], [.id, .max],
    [cross p, .id], [.id, .min]] [] :=
  of_ofWord (W := BorderedKnot.curlRightSlabs p true ++ BorderedKnot.curlRightSlabs (!p) true)
    (W' := []) (u := [true]) (v := [true]) (hW := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (hW' := rfl)
    (by cases p; exacts [MonoidalQuotient.functor_map_eq (.curlR_neg_pos true),
      MonoidalQuotient.functor_map_eq (.curlR_pos_neg true)])
    (h := by cases p <;> rfl) (hw := by cases p <;> decide)

/-- Pieces side by side may be drawn one on top of the other, the right ones on top. -/
theorem split' (s s' : List Elementary) :
    SameDrawn (simpleEnds (s ++ s') false) (simpleEnds (s ++ s') true) [s ++ s']
      [.replicate (simpleEnds s true) .id ++ s', s ++ .replicate (simpleEnds s' false) .id] := by
  obtain ⟨u, v, W, hW, e, hu, hv⟩ := exists_slabs (w := [s]) (isSliced_row rfl rfl)
  obtain ⟨u', v', W', hW', e', hu', hv'⟩ := exists_slabs (w := [s']) (isSliced_row rfl rfl)
  have hl : ∀ L : List Bool, (W'.map (Slab.addLeft L)).map slabPicture =
      (rowPictures s').map (wider L.length 0) := fun L => by
    rw [← show W'.map slabPicture = rowPictures s' by simpa [pictures] using e']
    simp [Slab.addLeft, slabPicture, wider]
  have hr : ∀ R : List Bool, (W.map (Slab.addRight R)).map slabPicture =
      (rowPictures s).map (wider 0 R.length) := fun R => by
    rw [← show W.map slabPicture = rowPictures s by simpa [pictures] using e]
    simp [Slab.addRight, slabPicture, wider]
  have h₁ := (hW'.addLeft u).append (hW.addRight v')
  have h₂ := (hW.addRight u').append (hW'.addLeft v)
  refine of_ofWord (hW := h₁) (hW' := h₂)
    (CategoryTheory.MonoidalCategory.whisker_exchange (ofWord W hW) (ofWord W' hW'))
    (by simp [simpleEnds_append_row, hu, hu']) (by simp [simpleEnds_append_row, hv, hv']) ?_ ?_
    (isSliced_row rfl rfl) (isSliced_two ?_ ?_ ?_)
  · simp only [List.map_append, hl, hr, hu, hv']
    simp [pictures, rowPictures_append]
  · simp only [List.map_append, hl, hr, hu', hv]
    simp [pictures, rowPictures_append, rowPictures_replicate, simpleEnds_replicate_id]
  all_goals simp [simpleEnds_append_row, simpleEnds_replicate_id]

/-- The two sides of a framed move that replaces some rows draw one framed tangle. -/
theorem of_isFramedMove (h : IsFramedMove L R) (hR : R ≠ []) : ∃ a b, SameDrawn a b L R := by
  have strands : ∀ k, SameDrawn k k [] [.replicate k .id] := fun k =>
    of_pictures rfl (isSliced_row (simpleEnds_replicate_id k _) (simpleEnds_replicate_id k _))
      (by simp [pictures, rowPictures_replicate])
  obtain ⟨rfl, rfl | rfl⟩ | h | ⟨s, s', rfl, rfl | rfl⟩ := h
  · exact ⟨1, 1, (curls false).trans (strands 1)⟩
  · exact ⟨1, 1, (curls true).trans (strands 1)⟩
  · simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    exacts [absurd rfl hR, ⟨2, 2, (inv false).trans (strands 2)⟩,
      ⟨2, 2, (inv true).trans (strands 2)⟩, ⟨3, 3, third⟩, ⟨1, 1, zag.trans (strands 1)⟩,
      ⟨1, 1, zig.trans (strands 1)⟩, ⟨3, 1, turn⟩, ⟨3, 1, turn'⟩]
  · refine ⟨_, _, of_pictures (isSliced_row rfl rfl) (isSliced_two ?_ ?_ ?_) ?_⟩
    · simp [simpleEnds_append_row, simpleEnds_replicate_id]
    · simp [simpleEnds_append_row, simpleEnds_replicate_id]
    · simp [simpleEnds_append_row, simpleEnds_replicate_id]
    · simp [pictures, rowPictures_append, rowPictures_replicate, simpleEnds_replicate_id]
  · exact ⟨_, _, split' s s'⟩

end SameDrawn

/-- **Diagrams that differ by a framed Turaev move** draw one framed tangle. -/
theorem ofRows_eq_of_isFramedStep (h : IsFramedStep w w') (hw : IsSliced w m n)
    (hw' : IsSliced w' m n) : ofRows w hw = ofRows w' hw' := by
  obtain ⟨u, v, L, M, l, r, hm, rfl, rfl⟩ := h
  by_cases hM : M = []
  · subst hM
    obtain rfl : L = [[]] := by
      obtain ⟨h, -⟩ | h | ⟨s, s', -, h | h⟩ := hm
      · cases h
      · simpa [regularMoves] using h
      · cases h
      · cases h
    exact (SameDrawn.of_pictures hw hw' (by
      simp [pictures, rowPictures_pad, rowPictures])).2.2
  · obtain ⟨a, b, h⟩ := SameDrawn.of_isFramedMove hm hM
    obtain ⟨i, h₁, hv⟩ := TangleEval.isSliced_append.1 hw'
    obtain ⟨j, hu, h₂⟩ := TangleEval.isSliced_append.1 h₁
    obtain ⟨rfl, rfl⟩ := TangleEval.isSliced_unique (by simpa using hM) h₂
      (isSliced_padded h.2.1 l r)
    exact (h.inside hu hv).2.2

/-! ### Diagrams of one tangle -/

/-- The pieces of a row may be drawn one after the other. -/
theorem sameFramed_row (s : List Elementary) :
    SameFramed (simpleEnds s false) (simpleEnds s true) [s] (pictureRows (rowPictures s)) := by
  induction s with
  | nil => exact .strands 0
  | cons e s ih =>
    have h := (SameFramed.split [e] s).trans (ih.inside [[e] ++ .replicate (simpleEnds s true) .id]
      [] (e.ends false) 0 (w' := ([e] ++ .replicate (simpleEnds s true) .id) ::
        pictureRows ((rowPictures s).map (wider (e.ends false) 0)))
      (by simp [pad, simpleEnds]) (by simp [pictureRows_wider])
      (isSliced_row (by simp [simpleEnds, Elementary.ends]) (by simp [simpleEnds, Elementary.ends]))
      (by simp [IsSliced, simpleEnds]))
    rw [show rowPictures (e :: s) = _ ++ _ from rfl, pictureRows_append]
    cases e with
    | id =>
      refine h.trans ((SameFramed.strands (simpleEnds s true + 1)).inside [] _ 0 0 ?_ rfl ?_ ?_)
      · simp [pad, List.replicate_succ]
      · simp [IsSliced, simpleEnds, Elementary.ends, Nat.add_comm]
      · convert h.2.1.2 using 1
        simp [simpleEnds, Elementary.ends, Nat.add_comm]
    | _ => exact h

/-- The pieces of a diagram in rows may be drawn one after the other. -/
theorem sameFramed_pictureRows (h : IsSliced w m n) :
    SameFramed m n w (pictureRows (pictures w)) := by
  induction w generalizing n with
  | nil => exact .refl h
  | cons s w ih =>
    obtain ⟨rfl, h⟩ := h
    have e : pictures (s :: w) = pictures w ++ rowPictures s := by simp [pictures]
    rw [e, pictureRows_append]
    exact (ih h).stack (sameFramed_row s)

/-- The two sides of a relation between words of slabs have rows of one framed tangle. -/
theorem sameFramed_of_slabRel (h : BorderedKnot.SlabRel W W') (hW : IsPath u W v) :
    SameFramed u.length v.length (pictureRows (W.map slabPicture))
      (pictureRows (W'.map slabPicture)) := by
  cases h with
  | inv p s t => obtain ⟨rfl, -, rfl⟩ := hW; exact .inv p
  | yangBaxter s t u => obtain ⟨rfl, -, -, rfl⟩ := hW; exact .third
  | cupRight s t => obtain ⟨rfl, -, -, rfl⟩ := hW; exact .slideMin true
  | cupLeft s t => obtain ⟨rfl, -, -, rfl⟩ := hW; exact .slideMin' true
  | capRight s t => obtain ⟨rfl, -, -, rfl⟩ := hW; exact .slideMax true
  | capLeft s t => obtain ⟨rfl, -, -, rfl⟩ := hW; exact .slideMax' true
  | curl p s => obtain ⟨rfl, -, -, rfl⟩ := hW; exact .curl p
  | curls p s => obtain ⟨rfl, -, -, -, -, -, rfl⟩ := hW; exact .curls p

/-- The two sides of a basic relation between words of slabs have rows of one framed tangle. -/
theorem sameFramed_of_basic (h : Basic W W') (hW : IsPath u W v) :
    SameFramed u.length v.length (pictureRows (W.map slabPicture))
      (pictureRows (W'.map slabPicture)) := by
  have hr : ∀ n, .id :: .replicate n .id = List.replicate n Elementary.id ++ [.id] := fun n => by
    rw [← List.replicate_succ, List.replicate_succ']
  cases h with
  | interchange l m r g g' =>
    obtain ⟨rfl, -, rfl⟩ := hW
    have key : ∀ g : Gen sig, ∃ e : Elementary, e.ends false = g.dom.length ∧
        e.ends true = g.cod.length ∧ ∀ l r : List Bool,
          pictureRow (slabPicture ⟨l, g, r⟩) = pad l.length r.length [e] := fun g => by
      rcases g with ⟨p, s, t⟩ | s | s
      exacts [⟨cross p, by cases p <;> rfl, by cases p <;> rfl, fun _ _ => rfl⟩,
        ⟨.min, rfl, rfl, fun _ _ => rfl⟩, ⟨.max, rfl, rfl, fun _ _ => rfl⟩]
    obtain ⟨e, h₁, h₂, h⟩ := key g
    obtain ⟨e', h₁', h₂', h'⟩ := key g'
    have H := SameFramed.of_regular (regularEq_exchange l.length m.length r.length e e').symm
    simpa [pictureRows, h, h', h₁, h₂, h₁', h₂', Slab.src, Slab.tgt, Nat.add_assoc] using H
  | zig l r s =>
    obtain ⟨rfl, -, rfl⟩ := hW
    exact SameFramed.zig.inside [] [] l.length r.length
      (by simp [pictureRows, pictureRow, slabPicture, pad, List.replicate_succ', hr])
      rfl (by simp [IsSliced, Slab.tgt, Gen.cod]; omega)
      (by simp [IsSliced, Slab.src, Gen.dom]; omega)
  | zag l r s =>
    obtain ⟨rfl, -, rfl⟩ := hW
    exact SameFramed.zag.inside [] [] l.length r.length
      (by simp [pictureRows, pictureRow, slabPicture, pad, List.replicate_succ', hr])
      rfl (by simp [IsSliced, Slab.tgt, Gen.cod]; omega)
      (by simp [IsSliced, Slab.src, Gen.dom]; omega)

/-- The rows of words of slabs that differ by a step. -/
theorem sameFramed_of_wordStep (h : BorderedKnot.WordStep u v W W') : SameFramed u.length v.length
    (pictureRows (W.map slabPicture)) (pictureRows (W'.map slabPicture)) := by
  obtain ⟨hA, hB, p, x, x', q, L, R, hx, rfl, rfl⟩ := h
  obtain ⟨a, hp, hA⟩ := isPath_append_iff.1 hA
  obtain ⟨b, hy, hq⟩ := isPath_append_iff.1 hA
  obtain ⟨a', hp', hB⟩ := isPath_append_iff.1 hB
  obtain ⟨b', hy', hq'⟩ := isPath_append_iff.1 hB
  obtain rfl := isPath_tgt_unique hp hp'
  obtain rfl := isPath_src_unique hq hq'
  obtain ⟨s, y, rfl⟩ : ∃ s y, x = s :: y := by
    obtain hx | hx := hx <;> cases hx <;> exact ⟨_, _, rfl⟩
  obtain rfl : a = L ++ (s.src ++ R) := by simpa using hy.1
  obtain ⟨t, rfl, ht⟩ := exists_isPath_of_map hy
  have h := hx.elim (sameFramed_of_basic · ht) (sameFramed_of_slabRel · ht)
  refine h.inside (pictureRows (q.map slabPicture)) (pictureRows (p.map slabPicture)) L.length
    R.length ?_ ?_ ?_ ?_
  · simp only [List.map_append, pictureRows_append, map_slabPicture_map, pictureRows_wider]
  · simp only [List.map_append, pictureRows_append, map_slabPicture_map, pictureRows_wider]
  · simpa [Nat.add_assoc] using isSliced_pictureRows hq
  · simpa [Nat.add_assoc] using isSliced_pictureRows hp

/-- Words of slabs with one morphism of the presented ribbon category have rows of one framed
tangle. -/
theorem sameFramed_of_ofWord_eq {hW : IsPath u W v} {hW' : IsPath u W' v}
    (e : ofWord W hW = ofWord W' hW') : SameFramed u.length v.length
      (pictureRows (W.map slabPicture)) (pictureRows (W'.map slabPicture)) := by
  have key : ∀ A B, BorderedKnot.WordSteps u v A B → (IsPath u A v ↔ IsPath u B v) ∧
      (IsPath u A v → SameFramed u.length v.length (pictureRows (A.map slabPicture))
        (pictureRows (B.map slabPicture))) := fun A B h => by
    induction h with
    | rel A B h => exact ⟨iff_of_true h.1 h.2.1, fun _ => sameFramed_of_wordStep h⟩
    | refl A => exact ⟨.rfl, fun h => .refl (isSliced_pictureRows h)⟩
    | symm A B _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
    | trans A B C _ _ ih ih' => exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h))⟩
  exact (key W W' (BorderedKnot.wordSteps_of_ofWord_eq hW hW' e)).2 hW

/-- **Diagrams of one framed tangle** differ by framed Turaev moves. -/
theorem sameFramed_of_ofRows_eq {h : IsSliced w m n} {h' : IsSliced w' m n}
    (e : ofRows w h = ofRows w' h') : SameFramed m n w w' := by
  obtain ⟨u, v, W, hW, hw, hu, hv⟩ := exists_slabs h
  obtain ⟨u', v', W', hW', hw', rfl, rfl⟩ := exists_slabs h'
  rw [ofRows_eq h hw hW hu hv, ofRows_eq h' hw' hW' rfl rfl] at e
  have hf := ofClass_eq_iff.1 e
  obtain ⟨a, c, T, hb, hT, ⟨rfl, rfl⟩, hM⟩ := TangleB.exists_isMorseWord_of_isPath W hW
  obtain ⟨σ, ρ, hr⟩ := hf.exists_isClassOf_reverse
    (stacking.isClassOf_wordClass_of_isBlackboard hb hT hM)
  obtain ⟨V, hV, eV⟩ := hM.exists_reverse σ ρ
  have hb' : (T.reverse σ ρ).IsBlackboard :=
    ⟨fun i t ht => hb.1 i _ (TangleB.revParam_mem_Icc _ ht), fun j t => hb.2 j _⟩
  have hc := stacking.isClassOf_wordClass_of_isBlackboard hb' (hT.reverse σ ρ) hV
  obtain ⟨rfl, rfl⟩ := hr.1
  have hs := sameFramed_of_ofWord_eq
    (stacking.ofWord_eq_of_wordClass_eq V W' hV.isPath hW' (hc.eq hr))
  rw [map_slabPicture_eq hV.isPath hW (hM.length_botWord_reverse σ ρ) (eV true), hw, hw'] at hs
  exact (sameFramed_pictureRows h).trans (hs.trans (sameFramed_pictureRows h').symm)

/-- **The framed tangles of diagrams in rows are the framed tangles in a box.** -/
def framedEquiv (m n : ℕ) : UnorientedFramedTangle m n ≃ UndirectedTangle m n :=
  .ofBijective (Quotient.lift (fun D => ofRows D.1 D.2) fun D E h => by
      induction h with
      | rel D E h => exact ofRows_eq_of_isFramedStep h D.2 E.2
      | refl D => rfl
      | symm D E _ ih => exact ih.symm
      | trans D E F _ _ ih ih' => exact ih.trans ih')
    ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ h =>
        Quotient.sound (sameFramed_of_ofRows_eq h).2.2,
      fun x => let ⟨w, h, e⟩ := exists_ofRows x; ⟨Quotient.mk _ ⟨w, h⟩, e⟩⟩

/-- Composites of diagrams are composites of framed tangles in a box. -/
theorem framedEquiv_comp (x : UnorientedFramedTangle k m) (y : UnorientedFramedTangle m n) :
    framedEquiv k n (x.comp y) = comp (framedEquiv k m x) (framedEquiv m n y) :=
  Quotient.inductionOn₂ x y fun D E => (comp_ofRows D.2 E.2).symm

end FurtherNotions.UndirectedTangle
