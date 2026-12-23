/-
The framed links in space that a coloured link diagram draws.
-/
import Canon.FoamCategories.LinkDiagram
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Tangle.FramedClass
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Tangle.Ribbon.CuspRelations
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.WordExamples

/-!
# The framed links of space that a coloured link diagram draws

A diagram of a coloured link is a sequence of crossings, cups and caps, and the category of framed
tangles has the classes of the same pieces.  So a diagram has a class of framed tangles without
ends, and the framed links along its members are those that the diagram draws.  Diagrams that are
related by framed moves have the same class.

The diagrams are read from right to left and list their strands from the top to the bottom, framed
tangles are read upwards and from left to right.  The turn of space that takes the one picture to
the other shows the diagram from behind, so a strand in front of another one comes to lie behind it.

## Main definitions

* `FoamCat.LinkDiagram.framedClass`: the class of framed tangles of a diagram.
* `FoamCat.LinkDiagram.Draws`: the framed links, as unions of bands in space, that a diagram draws.

## Main results

* `FoamCat.LinkDiagram.framedClass_eq`: framed isotopic diagrams have the same class.
* `FoamCat.LinkDiagram.exists_draws`: every diagram draws a framed link.
* `FoamCat.LinkDiagram.Draws.isotopicB`: framed isotopic diagrams draw isotopic framed links.
-/

open Autonomous.WordCat Diagram.Layered TangleB TangleB.RibbonCat

open scoped Manifold

noncomputable section

namespace FoamCat.LinkDiagram

variable {n : ℕ}

/-- The sign of a strand as an end of a framed tangle: `true` for a strand that runs backwards. -/
def strandSign (x : Strand n) : Bool :=
  !x.forward

/-- The crossing, cup or cap of framed tangles of a piece of a diagram, seen from behind. -/
def pieceGen : Piece (Strand n) PEmpty.{1} → Gen sig
  | .inl e => e.elim
  | .inr (.inl x) => .cap (strandSign x)
  | .inr (.inr (.inl x)) => .cup (strandSign x)
  | .inr (.inr (.inr (x, y, o))) => .box (!o, strandSign x, strandSign y)

/-- The slab of framed tangles of a layer of a diagram. -/
def layerSlab (l : LinkLayer n) : Slab sig :=
  ⟨l.1.map strandSign, pieceGen l.2.1, l.2.2.map strandSign⟩

theorem dom_pieceGen (g : Piece (Strand n) PEmpty.{1}) :
    (pieceGen g).dom = (g.dom Strand.reverse PEmpty.elim).map strandSign := by
  rcases g with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  all_goals rfl

theorem cod_pieceGen (g : Piece (Strand n) PEmpty.{1}) :
    (pieceGen g).cod = (g.cod Strand.reverse PEmpty.elim).map strandSign := by
  rcases g with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  all_goals rfl

/-- The slabs of a diagram lead from the signs of its first word to those of its last word. -/
theorem isPath_map_layerSlab : ∀ {u v : List (Strand n)} {ls : List (LinkLayer n)},
    IsTanglePath u ls v →
      Autonomous.WordCat.IsPath (u.map strandSign) (ls.map layerSlab) (v.map strandSign)
  | _, _, [], h => congrArg _ h
  | _, _, l :: _, ⟨h, h'⟩ => by
    refine ⟨?_, ?_⟩
    · simp [h, Layer.dom, layerSlab, Slab.src, dom_pieceGen]
    · have e : (layerSlab l).tgt = (l.cod Strand.reverse PEmpty.elim).map strandSign := by
        simp [Layer.cod, layerSlab, Slab.tgt, cod_pieceGen]
      rw [e]
      exact isPath_map_layerSlab h'

/-- The straight strands beside a layer become straight strands beside its slab. -/
theorem map_layerSlab_whisker (p q : List (Strand n)) (M : List (LinkLayer n)) :
    (M.map (Layer.whisker p q)).map layerSlab =
      (M.map layerSlab).map (Slab.addLeft (p.map strandSign) ∘
        Slab.addRight (q.map strandSign)) := by
  simp [layerSlab, Layer.whisker, Slab.addLeft, Slab.addRight, Function.comp_def]

/-- The moves of regular isotopy keep the morphism of the presented ribbon category. -/
theorem ofWord_eq_of_move {M M' : List (LinkLayer n)}
    (hm : Move Strand.reverse PEmpty.elim PEmpty.elim M M') {v w : List Bool}
    (h : Autonomous.WordCat.IsPath v (M.map layerSlab) w)
    (h' : Autonomous.WordCat.IsPath v (M'.map layerSlab) w) : ofWord _ h = ofWord _ h' := by
  rcases hm with ⟨g, k, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨-, e, -⟩
  · have e : ([([], g, m ++ k.dom Strand.reverse PEmpty.elim),
        (g.cod Strand.reverse PEmpty.elim ++ m, k, [])] : List (LinkLayer n)).map layerSlab =
        [⟨[], pieceGen g, m.map strandSign ++ ((pieceGen k).dom ++ [])⟩,
          ⟨[] ++ ((pieceGen g).cod ++ m.map strandSign), pieceGen k, []⟩] := by
      simp [layerSlab, dom_pieceGen, cod_pieceGen]
    have e' : ([(g.dom Strand.reverse PEmpty.elim ++ m, k, []),
        ([], g, m ++ k.cod Strand.reverse PEmpty.elim)] : List (LinkLayer n)).map layerSlab =
        [⟨[] ++ ((pieceGen g).dom ++ m.map strandSign), pieceGen k, []⟩,
          ⟨[], pieceGen g, m.map strandSign ++ ((pieceGen k).cod ++ [])⟩] := by
      simp [layerSlab, dom_pieceGen, cod_pieceGen]
    exact (ofWord_congr e h (e ▸ h)).trans ((ofWord_interchange [] (m.map strandSign) []
      (pieceGen g) (pieceGen k) (e ▸ h) (e' ▸ h')).trans (ofWord_congr e' h' (e' ▸ h')).symm)
  · exact ofWord_zig (strandSign x) h h'
  · exact ofWord_zag (strandSign x) h h'
  · cases o
    · exact (ofWord_cross_cap false (strandSign x) (strandSign z) h' h).symm
    · exact (ofWord_cross_cap true (strandSign x) (strandSign z) h' h).symm
  · cases o
    · exact ofWord_cup_cross true (strandSign x) (strandSign z) h h'
    · exact ofWord_cup_cross false (strandSign x) (strandSign z) h h'
  · exact ofWord_cross_cross (!o) (strandSign x) (strandSign y) h h'
  · exact ofWord_braid (!o) (!o) (!o) (strandSign x) (strandSign y) (strandSign z)
      (by cases o <;> simp) h h'
  · exact e.elim

/-- The first move for framed links keeps the morphism of the presented ribbon category: the curls
on the two sides of a strand agree. -/
theorem ofWord_eq_of_curlMove {M M' : List (LinkLayer n)} (hm : CurlMove M M') {v w : List Bool}
    (h : Autonomous.WordCat.IsPath v (M.map layerSlab) w)
    (h' : Autonomous.WordCat.IsPath v (M'.map layerSlab) w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨x, o, rfl, rfl⟩ := hm
  obtain rfl : v = [strandSign x] := h.1
  obtain rfl : [strandSign x] = w := h'.2.2.2
  have key (s : Bool) (h : Autonomous.WordCat.IsPath (S := sig) [s]
      [⟨[s], .cup s, []⟩, ⟨[], .box (!o, s, s), [!s]⟩, ⟨[s], .cap (!s), []⟩] [s])
      (h' : Autonomous.WordCat.IsPath (S := sig) [s]
      [⟨[], .cup (!s), [s]⟩, ⟨[!s], .box (!o, s, s), []⟩, ⟨[], .cap s, [s]⟩] [s]) :
      ofWord _ h = ofWord _ h' := by
    cases o <;> cases s
    · exact (curlL_pos false).symm
    · exact (curlL_pos true).symm
    · exact (curlL_neg false).symm
    · exact (curlL_neg true).symm
  exact key (strandSign x) h h'

/-- A framed move keeps the morphism of the presented ribbon category. -/
theorem ofWord_eq_of_framedStep {ls ls' : List (LinkLayer n)} (hs : FramedStep ls ls')
    {v w : List Bool} (h : Autonomous.WordCat.IsPath v (ls.map layerSlab) w)
    (h' : Autonomous.WordCat.IsPath v (ls'.map layerSlab) w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ : ∃ (B C M M' : List (LinkLayer n))
      (p q : List (Strand n)), (Move Strand.reverse PEmpty.elim PEmpty.elim M M' ∨ CurlMove M M') ∧
        ls = B ++ M.map (Layer.whisker p q) ++ C ∧ ls' = B ++ M'.map (Layer.whisker p q) ++ C := by
    rcases hs with ⟨B, C, M, M', p, q, hm, e⟩ | ⟨B, C, M, M', p, q, hm, e⟩
    · exact ⟨B, C, M, M', p, q, .inl hm, e⟩
    · exact ⟨B, C, M, M', p, q, .inr hm, e⟩
  have e (M : List (LinkLayer n)) : (B ++ M.map (Layer.whisker p q) ++ C).map layerSlab =
      B.map layerSlab ++ ((M.map layerSlab).map (Slab.addLeft (p.map strandSign) ∘
        Slab.addRight (q.map strandSign)) ++ C.map layerSlab) := by
    rw [List.map_append, List.map_append, map_layerSlab_whisker, List.append_assoc]
  refine (ofWord_congr (e M) h (e M ▸ h)).trans ((ofWord_eq_of_window _ _ fun _ _ k k' => ?_).trans
    (ofWord_congr (e M') h' (e M' ▸ h')).symm)
  exact hm.elim (fun hm => ofWord_eq_of_move hm k k') fun hm => ofWord_eq_of_curlMove hm k k'

/-- The class of framed tangles without ends of a diagram. -/
def framedClass (D : LinkDiagram n) : FramedHom [] [] :=
  FramedHom.stacking.wordClass (D.1.map layerSlab) (isPath_map_layerSlab D.2)

/-- **Framed isotopic diagrams have the same class of framed tangles.** -/
theorem framedClass_eq {D D' : LinkDiagram n} (h : FramedIsotopic D D') :
    framedClass D = framedClass D' := by
  induction h with
  | rel D D' h =>
    rw [framedClass, framedClass, ← FramedHom.stacking.real_ofWord,
      ← FramedHom.stacking.real_ofWord]
    exact congrArg _ (ofWord_eq_of_framedStep h _ _)
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- The diagram `D` **draws** the framed link `K` of space: `K` is the union of the bands of some
width along the closed curves of a framed tangle in the class of `D`. -/
def Draws (D : LinkDiagram n) (K : Skein.FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) : Prop :=
  ∃ (c : ℕ) (T : FramedTangleB 0 c) (w : ℝ)
    (h : Skein.IsBandFamily 𝓘(ℝ, ℝ × ℝ × ℝ) (T.circleFramedLink.bandOfWidth w)),
    (framedClass D).IsClassOf T ∧ 0 < w ∧ K = T.circleFramedLink.bandLink w h

/-- Every diagram draws a framed link. -/
theorem exists_draws (D : LinkDiagram n) : ∃ K, Draws D K := by
  obtain ⟨a, c, T, hT⟩ := (framedClass D).exists_isClassOf
  obtain rfl : a = 0 := by
    have h := T.toTangleB.length_topWord_add_length_botWord
    rw [hT.1.1, hT.1.2] at h
    simpa using h.symm
  obtain ⟨ε, hε, h⟩ := T.circleFramedLink.exists_pos_isBandFamily
  exact ⟨_, c, T, ε, h ε hε le_rfl, hT, hε, rfl⟩

/-- **Framed isotopic diagrams draw isotopic framed links.** -/
theorem Draws.isotopicB {D D' : LinkDiagram n}
    {K K' : Skein.FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (hK : Draws D K) (hK' : Draws D' K')
    (h : FramedIsotopic D D') : K.IsotopicB K' := by
  obtain ⟨c, T, w, hb, hT, hw, rfl⟩ := hK
  obtain ⟨c', T', w', hb', hT', hw', rfl⟩ := hK'
  rw [← framedClass_eq h] at hT'
  obtain ⟨-, rfl⟩ := hT.components hT'
  refine Quotient.exact (s := Skein.FramedLink.isotopySetoid 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) ?_
  rw [← T.circleFramedLink.skeinClass_eq hw hb, ← T'.circleFramedLink.skeinClass_eq hw' hb']
  exact (hT.freeEndIsotopic hT').equivalent_circleFramedLink.skeinClass_eq

end FoamCat.LinkDiagram
