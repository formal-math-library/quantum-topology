/-
Two curls with opposite crossings on the two sides of a strand cancel by regular isotopy.
-/
import Canon.FoamCategories.LinkDiagram
import Mathlib.Data.List.Chain

/-!
# Opposite curls

The Whitney trick for layered diagrams: a curl on one side of a strand followed by the curl with
the opposite crossing on the other side is removed by planar isotopy and by the second and the
third Reidemeister moves.  With the framed first move this shows that two curls of opposite sign
cancel on either side, so that framed isotopy sees only the blackboard framing of curls.

* `FoamCat.framedIsotopic_of_chain`: a chain of regular moves gives a framed isotopy.
* `FoamCat.isChain_oppositeCurls`: the eighteen moves of the trick on a circle.
-/

namespace FoamCat

open Diagram.Layered Diagram.Layered.Piece

variable {n : ℕ}

/-- A chain of diagrams in which each differs from the next by one move of regular isotopy,
forwards or backwards, gives a framed isotopy from the first diagram to the last. -/
theorem framedIsotopic_of_chain : ∀ (cs : List (List (LinkLayer n))),
    cs.IsChain (fun ls ls' => Step Strand.reverse PEmpty.elim PEmpty.elim ls ls' ∨
      Step Strand.reverse PEmpty.elim PEmpty.elim ls' ls) →
    (∀ ls ∈ cs, IsTanglePath [] ls []) →
    ∀ D D' : LinkDiagram n, cs.head? = some D.1 → cs.getLast? = some D'.1 → FramedIsotopic D D'
  | [], _, _, _, _, h, _ => by simp at h
  | [a], _, _, D, D', h, h' => by
    have : D = D' := Subtype.ext (by simp at h h'; exact h.symm.trans h')
    exact this ▸ Relation.EqvGen.refl _
  | a :: b :: cs, hc, hp, D, D', h, h' => by
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
    simp at h
    subst h
    exact Relation.EqvGen.trans _ (⟨b, hp b (by simp)⟩ : LinkDiagram n) _
      (hab.elim (fun s => Relation.EqvGen.rel _ _ (Or.inl s))
        fun s => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl s)))
      (framedIsotopic_of_chain (b :: cs) hc' (fun l hl => hp l (by simp [hl])) ⟨b, hp b (by simp)⟩
        D' rfl (by simpa using h'))

/-- One move at the place `i` of a sequence of layers, where it replaces `k` layers. -/
theorem step_at {ls ls' M M' : List (LinkLayer n)} (i k : ℕ) (p q : List (Strand n))
    (hm : Move Strand.reverse PEmpty.elim PEmpty.elim M M')
    (h : ls = ls.take i ++ M.map (Layer.whisker p q) ++ ls.drop (i + k))
    (h' : ls' = ls.take i ++ M'.map (Layer.whisker p q) ++ ls.drop (i + k)) :
    Step Strand.reverse PEmpty.elim PEmpty.elim ls ls' :=
  ⟨ls.take i, ls.drop (i + k), M, M', p, q, hm, h, h'⟩

/-- **The Whitney trick.**  The circle of the strand `x` with two curls of opposite crossings,
one on each side, becomes the circle without curls by the moves listed here. -/
theorem isChain_oppositeCurls (x : Strand n) (o : Bool) :
    List.IsChain (fun ls ls' : List (LinkLayer n) =>
        Step Strand.reverse PEmpty.elim PEmpty.elim ls ls' ∨
        Step Strand.reverse PEmpty.elim PEmpty.elim ls' ls)
      [[([], cup x, []), ([], cup x.reverse, [x, x.reverse]),
        ([x.reverse], cross x x o, [x.reverse]), ([], cap x, [x, x.reverse]),
        ([x], cup x, [x.reverse]), ([], cross x x (!o), [x.reverse, x.reverse]),
        ([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])],
       [([], cup x, []), ([], cup x.reverse, [x, x.reverse]),
        ([x.reverse], cross x x o, [x.reverse]), ([x.reverse, x, x], cup x, [x.reverse]),
        ([], cap x, [x, x, x.reverse, x.reverse]), ([], cross x x (!o), [x.reverse, x.reverse]),
        ([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])],
       [([], cup x, []), ([], cup x.reverse, [x, x.reverse]),
        ([x.reverse, x, x], cup x, [x.reverse]),
        ([x.reverse], cross x x o, [x, x.reverse, x.reverse]),
        ([], cap x, [x, x, x.reverse, x.reverse]), ([], cross x x (!o), [x.reverse, x.reverse]),
        ([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]),
        ([], cup x.reverse, [x, x, x.reverse, x.reverse]),
        ([x.reverse], cross x x o, [x, x.reverse, x.reverse]),
        ([], cap x, [x, x, x.reverse, x.reverse]), ([], cross x x (!o), [x.reverse, x.reverse]),
        ([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]),
        ([], cup x.reverse, [x, x, x.reverse, x.reverse]),
        ([x.reverse], cross x x o, [x, x.reverse, x.reverse]),
        ([x.reverse, x], cross x x (!o), [x.reverse, x.reverse]),
        ([], cap x, [x, x, x.reverse, x.reverse]), ([x], cap x.reverse, [x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]),
        ([], cup x.reverse, [x, x, x.reverse, x.reverse]),
        ([x.reverse], cross x x o, [x, x.reverse, x.reverse]),
        ([x.reverse, x], cross x x (!o), [x.reverse, x.reverse]),
        ([x.reverse, x, x], cap x.reverse, [x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]),
        ([], cup x.reverse, [x, x, x.reverse, x.reverse]),
        ([x.reverse], cross x x o, [x, x.reverse, x.reverse]),
        ([x.reverse, x, x], cross x x.reverse o, [x.reverse]),
        ([x.reverse, x], cap x.reverse, [x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]),
        ([], cup x.reverse, [x, x, x.reverse, x.reverse]),
        ([x.reverse, x, x], cross x x.reverse o, [x.reverse]),
        ([x.reverse], cross x x o, [x.reverse, x, x.reverse]),
        ([x.reverse, x], cap x.reverse, [x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]), ([x], cross x x.reverse o, [x.reverse]),
        ([], cup x.reverse, [x, x.reverse, x, x.reverse]),
        ([x.reverse], cross x x o, [x.reverse, x, x.reverse]),
        ([x.reverse, x], cap x.reverse, [x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]), ([x], cross x x.reverse o, [x.reverse]),
        ([], cup x.reverse, [x, x.reverse, x, x.reverse]),
        ([x.reverse, x], cross x x.reverse (!o), [x, x.reverse]),
        ([x.reverse], cap x.reverse, [x, x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]), ([x], cross x x.reverse o, [x.reverse]),
        ([], cross x x.reverse (!o), [x, x.reverse]),
        ([], cup x.reverse, [x.reverse, x, x, x.reverse]),
        ([x.reverse], cap x.reverse, [x, x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]), ([x], cross x x.reverse o, [x.reverse]),
        ([], cross x x.reverse (!o), [x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([x], cup x, [x.reverse]), ([], cross x x (!o), [x.reverse, x.reverse]),
        ([], cross x x o, [x.reverse, x.reverse]), ([x], cross x x.reverse o, [x.reverse]),
        ([], cross x x.reverse (!o), [x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([], cup x, [x, x.reverse]), ([x], cross x.reverse x o, [x.reverse]),
        ([], cross x x o, [x.reverse, x.reverse]), ([x], cross x x.reverse o, [x.reverse]),
        ([], cross x x.reverse (!o), [x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([], cup x, [x, x.reverse]), ([], cross x x.reverse o, [x, x.reverse]),
        ([x.reverse], cross x x o, [x.reverse]), ([], cross x.reverse x o, [x, x.reverse]),
        ([], cross x x.reverse (!o), [x, x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([], cup x, [x, x.reverse]), ([], cross x x.reverse o, [x, x.reverse]),
        ([x.reverse], cross x x o, [x.reverse]), ([], cap x, [x, x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([], cup x, [x, x.reverse]), ([], cross x x.reverse o, [x, x.reverse]),
        ([], cross x.reverse x (!o), [x, x.reverse]), ([x], cap x, [x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([], cup x, [x, x.reverse]), ([x], cap x, [x.reverse]),
        ([], cap x.reverse, [])],
       [([], cup x, []), ([], cap x.reverse, [])]] := by
  refine List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_,
    List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_,
    List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_,
    List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_,
    List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_,
    List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_,
    List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · refine Or.inl (step_at 3 2 [] [x.reverse] (Or.inl ⟨cap x, cup x, [x], rfl, rfl⟩) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross, Piece.dom, Piece.cod]
  · refine Or.inl (step_at 2 2 [x.reverse] [x.reverse]
      (Or.inl ⟨cross x x o, cup x, [], rfl, rfl⟩) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross, Piece.dom, Piece.cod]
  · refine Or.inl (step_at 1 2 [] [x.reverse]
      (Or.inl ⟨cup x.reverse, cup x, [x], rfl, rfl⟩) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross, Piece.dom, Piece.cod]
  · refine Or.inl (step_at 4 2 [] [x.reverse, x.reverse]
      (Or.inl ⟨cap x, cross x x (!o), [], rfl, rfl⟩) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross, Piece.dom, Piece.cod]
  · refine Or.inl (step_at 5 2 [] [x.reverse]
      (Or.inl ⟨cap x, cap x.reverse, [x], rfl, rfl⟩) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross, Piece.dom, Piece.cod]
  · refine Or.inr (step_at 4 2 [x.reverse, x] [x.reverse]
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x.reverse, o, rfl, rfl⟩)))) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inl (step_at 3 2 [x.reverse] [x.reverse]
      (Or.inl ⟨cross x x o, cross x x.reverse o, [], rfl, rfl⟩) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross, Piece.dom, Piece.cod]
  · refine Or.inl (step_at 2 2 [] [x.reverse]
      (Or.inl ⟨cup x.reverse, cross x x.reverse o, [x], rfl, rfl⟩) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross, Piece.dom, Piece.cod]
  · refine Or.inr (step_at 4 2 [x.reverse] [x, x.reverse]
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x.reverse, (!o), rfl, rfl⟩)))) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inl (step_at 3 2 [] [x, x.reverse]
      (Or.inl ⟨cup x.reverse, cross x x.reverse (!o), [], rfl, rfl⟩) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross, Piece.dom, Piece.cod]
  · refine Or.inl (step_at 4 2 [] [x, x, x.reverse] (Or.inr (Or.inl ⟨x.reverse, rfl, rfl⟩))
      ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inr (step_at 2 2 [] [x.reverse, x.reverse]
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x, (!o), rfl, rfl⟩)))))) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inl (step_at 1 2 [] [x.reverse]
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x, (!o), rfl, rfl⟩))))) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inr (step_at 2 3 [] [x.reverse]
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x.reverse, x, o, rfl, rfl⟩)))))))
      ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inl (step_at 4 2 [] [x, x.reverse]
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.reverse, x, o, rfl, rfl⟩)))))) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inl (step_at 3 2 [] [x.reverse]
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x, o, rfl, rfl⟩)))) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inl (step_at 2 2 [] [x, x.reverse]
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x.reverse, o, rfl, rfl⟩)))))) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap, cross]
  · refine Or.inl (step_at 1 2 [] [x.reverse] (Or.inr (Or.inl ⟨x, rfl, rfl⟩)) ?_ ?_) <;>
      simp [Layer.whisker, cup, cap]

/-- **Opposite curls cancel** on the two sides of a strand. -/
theorem framedIsotopic_oppositeCurls (x : Strand n) (o : Bool) (D D' : LinkDiagram n)
    (hD : D.1 =
      [([], cup x, []), ([], cup x.reverse, [x, x.reverse]),
        ([x.reverse], cross x x o, [x.reverse]), ([], cap x, [x, x.reverse]),
        ([x], cup x, [x.reverse]), ([], cross x x (!o), [x.reverse, x.reverse]),
        ([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])])
    (hD' : D'.1 = [([], cup x, []), ([], cap x.reverse, [])]) : FramedIsotopic D D' :=
  framedIsotopic_of_chain _ (isChain_oppositeCurls x o)
    (by
      simp [IsTanglePath, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross])
    D D' (by simp [hD]) (by simp [hD'])

end FoamCat
