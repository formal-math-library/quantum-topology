/-
Pictures in planar webs.
-/
import Canon.Lemmas.WebCategory.Slices

/-!
# Pictures in planar webs

* `FurtherTheory.G2Spider.contains_of_isotopic`: isotopic webs are pictures in each other.
* `FurtherTheory.G2Spider.contains_trans`: a picture in a picture in a web is a picture in the web.
-/

namespace FurtherTheory.G2Spider

open Skein Skein.PlanarWebSignature

variable {S : PlanarWebSignature} [DecidableEq S.Colour]

omit [DecidableEq S.Colour] in
/-- The slices of a picture between further strands. -/
theorem slicesOf_whiskLayers (l r : List S.Colour) (d : List S.Layer) :
    slicesOf (whiskLayers l r d) = shift l.length (slicesOf d) := by
  simp [slicesOf, whiskLayers, shift, Function.comp_def]

omit [DecidableEq S.Colour] in
/-- The slices of a concatenation. -/
theorem slicesOf_append (a b : List S.Layer) : slicesOf (a ++ b) = slicesOf a ++ slicesOf b :=
  List.map_append

/-- Isotopic webs have isotopic slices. -/
theorem sliceIso_of_isotopic {s t : List S.Colour} {d d' : S.Web s t} (h : Isotopic d d') :
    SliceIso s (slicesOf d.1) (slicesOf d'.1) := by
  induction h with
  | rel d d' h =>
    obtain ⟨l, r, s', t', x, y, below, above, hm, -, -, hb, -, e, e'⟩ := h
    rw [e, e', slicesOf_append, slicesOf_append, slicesOf_append, slicesOf_append,
      slicesOf_whiskLayers, slicesOf_whiskLayers]
    exact .move _ _ (runs_slicesOf hb) (.mk l r hm)
  | refl d => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A picture in a picture in a web is a picture in the web. -/
theorem contains_trans {s t s' t' s'' t'' : List S.Colour} {d : S.Web s t} {w : S.Web s' t'}
    {u : S.Web s'' t''} (h : Contains d w) (h' : Contains w u) : Contains d u := by
  obtain ⟨l, r, below, above, d', hb, -, e, hd⟩ := h
  obtain ⟨l', r', below', above', w', hb', -, e', hw⟩ := h'
  have hi := sliceIso_of_isotopic hd
  have hj := (((sliceIso_of_isotopic hw).shift l r).append_left (runs_slicesOf hb)).append_right
    (slicesOf above)
  rw [e, slicesOf_append, slicesOf_append, slicesOf_whiskLayers] at hi
  rw [e', slicesOf_append, slicesOf_append, slicesOf_whiskLayers] at hj
  refine contains_of_sliceIso (l := l ++ l') (r := r' ++ r)
    (pre := slicesOf below ++ shift l.length (slicesOf below'))
    (post := shift l.length (slicesOf above') ++ slicesOf above) ?_ ?_
  · rw [runs_append, runs_slicesOf hb, Option.bind_some, runs_shift (runs_slicesOf hb') l r]
    simp
  · simpa [shift_append, shift_shift] using hi.trans hj

/-- Webs with isotopic slices contain each other. -/
theorem contains_of_slices {s t : List S.Colour} {d w : S.Web s t}
    (h : SliceIso s (slicesOf d.1) (slicesOf w.1)) : Contains d w :=
  contains_of_sliceIso (l := []) (r := []) (pre := []) (post := []) (by simp) (by simpa using h)

/-- Isotopic webs contain each other. -/
theorem contains_of_isotopic {s t : List S.Colour} {d w : S.Web s t} (h : Isotopic d w) :
    Contains d w :=
  contains_of_slices (sliceIso_of_isotopic h)

end FurtherTheory.G2Spider
