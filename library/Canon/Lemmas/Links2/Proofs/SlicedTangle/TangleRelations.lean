import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.Lemmas.Links2.Proofs.Diagram.TuraevMoves

/-!
# The relations between tangle diagrams

Cautis and Kamnitzer list relations between caps, cups and crossings. For all directions of the
strands, they generate the isotopy of tangle diagrams.

## Main definitions

* `CautisKamnitzer.TangleRelation`: the relations of the list.

## Main results

* `CautisKamnitzer.TangleDiagram.isotopic_iff_tangleRelation`: they generate isotopy.
-/

namespace CautisKamnitzer

open Diagram.Layered Diagram.Layered.Piece Diagram.Layered.Layer
open Published2.Links.LayeredIsotopy

/-- The relations between caps `g`, cups `f` and crossings `t`, for all directions of the strands.
Layers are listed from the bottom up, so the relation `f ∘ t ∘ g = id` has the layers `[f, t, g]` on
its left side and none on its right side. -/
inductive TangleRelation : List TangleLayer → List TangleLayer → Prop
  /-- Reidemeister (0): `f i ∘ g (i + 1) = id`. -/
  | zero (x : Bool) : TangleRelation [([], cup x, [x]), ([x], cap x, [])] []
  /-- Reidemeister (0): `f (i + 1) ∘ g i = id`. -/
  | zero' (x : Bool) : TangleRelation [([!x], cup x, []), ([], cap x, [!x])] []
  /-- Reidemeister (I): `f i ∘ t (i + 1) ∘ g i = id`. -/
  | one (x over : Bool) : TangleRelation
      [([], cup (!x), [x]), ([!x], cross x x over, []), ([], cap x, [x])] []
  /-- Reidemeister (I): `f i ∘ t (i - 1) ∘ g i = id`. -/
  | one' (x over : Bool) : TangleRelation
      [([x], cup x, []), ([], cross x x over, [!x]), ([x], cap (!x), [])] []
  /-- Reidemeister (II): a crossing and the crossing back. -/
  | two (x y over : Bool) : TangleRelation
      [([], cross x y over, []), ([], cross y x (!over), [])] []
  /-- Reidemeister (III), for crossings of type 2 and those with other directions. -/
  | three (x y z : Bool) : TangleRelation
      [([], cross x y false, [z]), ([y], cross x z false, []), ([], cross y z false, [x])]
      [([x], cross y z false, []), ([], cross x z false, [y]), ([z], cross x y false, [])]
  /-- Two caps, cups or crossings side by side exchange their heights. -/
  | exchange (g h : Piece Bool PEmpty.{1}) (m : List Bool) : TangleRelation
      [([], g, m ++ h.dom opposite PEmpty.elim), (g.cod opposite PEmpty.elim ++ m, h, [])]
      [(g.dom opposite PEmpty.elim ++ m, h, []), ([], g, m ++ h.cod opposite PEmpty.elim)]
  /-- The pitchfork move: `t (i + 1) ∘ g i = t i ∘ g (i + 1)`. -/
  | pitchfork (x z over : Bool) : TangleRelation
      [([!x], cross z x over, []), ([], cap x, [z])]
      [([], cross (!x) z (!over), [x]), ([z], cap x, [])]

/-- The moves of isotopy: those of regular isotopy, and the removal of a curl. -/
def IsotopyRelation (M M' : List TangleLayer) : Prop :=
  Move opposite PEmpty.elim PEmpty.elim M M' ∨ IsCurl M ∧ M' = []

theorem isotopyMove_iff_replaces {A A' : List TangleLayer} :
    IsotopyMove A A' ↔ Replaces IsotopyRelation A A' := by
  constructor
  · rintro (⟨B, C, M, M', p, q, h, e, e'⟩ | ⟨B, C, M, p, q, h, e, e'⟩)
    exacts [⟨B, C, M, M', p, q, .inl h, e, e'⟩, ⟨B, C, M, [], p, q, .inr ⟨h, rfl⟩, e, by simpa⟩]
  · rintro ⟨B, C, M, M', p, q, h | ⟨h, rfl⟩, e, e'⟩
    exacts [.inl ⟨B, C, M, M', p, q, h, e, e'⟩, .inr ⟨B, C, M, p, q, h, e, by simpa using e'⟩]

theorem TangleDiagram.isotopic_iff_generated {u v : List Bool} {D D' : TangleDiagram u v} :
    D.Isotopic D' ↔
      Generated opposite PEmpty.elim PEmpty.elim IsotopyRelation u v D.1 D'.1 := by
  have h : (fun D D' : TangleDiagram u v ↦ IsotopyMove D.1 D'.1) =
      fun D D' ↦ Replaces IsotopyRelation D.1 D'.1 :=
    funext₂ fun _ _ ↦ propext isotopyMove_iff_replaces
  rw [Isotopic, h]
  exact ⟨fun h ↦ ⟨D.2, D'.2, h⟩, fun h ↦ h.2.2⟩

/-- Each relation of the list is a consequence of the moves of isotopy. -/
theorem TangleRelation.generated {M M' : List TangleLayer} (h : TangleRelation M M') :
    M ≠ [] ∧ ∃ s t, Generated opposite PEmpty.elim PEmpty.elim IsotopyRelation s t M M' := by
  cases h with
  | zero x =>
    refine ⟨by simp, [x], [x], .of_move (.inl (.inr (.inl ⟨x, rfl, rfl⟩))) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]
  | zero' x =>
    refine ⟨by simp, [!x], [!x], .of_move (.inl (.inr (.inr (.inl ⟨x, rfl, rfl⟩)))) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]
  | one x o =>
    refine ⟨by simp, [x], [x], .of_move (.inr ⟨⟨x, o, .inr rfl⟩, rfl⟩) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]
  | one' x o =>
    refine ⟨by simp, [x], [x], .of_move (.inr ⟨⟨x, o, .inl rfl⟩, rfl⟩) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]
  | two x y o =>
    refine ⟨by simp, [x, y], [x, y], .of_move (.inl (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨x, y, o, rfl, rfl⟩))))))) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]
  | three x y z =>
    refine ⟨by simp, [x, y, z], [z, y, x], .of_move (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨x, y, z, false, rfl, rfl⟩)))))))) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]
  | exchange g h m =>
    refine ⟨by simp, g.dom opposite PEmpty.elim ++ m ++ h.dom opposite PEmpty.elim,
      g.cod opposite PEmpty.elim ++ m ++ h.cod opposite PEmpty.elim,
      .of_move (.inl (.inl ⟨g, h, m, rfl, rfl⟩)) ?_ ?_⟩ <;> simp [IsPath, Layer.dom, Layer.cod]
  | pitchfork x z o =>
    refine ⟨by simp, [!x, z, x], [z], .of_move (.inl (.inr (.inr (.inr (.inl
      ⟨z, x, o, rfl, rfl⟩))))) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross]

/-- The third Reidemeister move for the other crossings. -/
theorem generated_three (x y z : Bool) :
    Generated opposite PEmpty.elim PEmpty.elim TangleRelation [x, y, z] [z, y, x]
      [([], cross x y true, [z]), ([y], cross x z true, []), ([], cross y z true, [x])]
      [([x], cross y z true, []), ([], cross x z true, [y]), ([z], cross x y true, [])] := by
  let L : List TangleLayer :=
    [([], cross x y true, [z]), ([y], cross x z true, []), ([], cross y z true, [x])]
  let L' : List TangleLayer :=
    [([], cross z y false, [x]), ([y], cross z x false, []), ([], cross y x false, [z])]
  let M : List TangleLayer :=
    [([x], cross y z true, []), ([], cross x z true, [y]), ([z], cross x y true, [])]
  let M' : List TangleLayer :=
    [([z], cross y x false, []), ([], cross z x false, [y]), ([x], cross z y false, [])]
  refine .trans (M' := L ++ [([z], cross y x false, []), ([z], cross x y true, [])])
    (.symm (.of_replaces ⟨L, [], _, _, [z], [], .two y x false, by simp [whisker], by simp [L]⟩
      ?_ ?_)) (.trans (M' := L ++ [([z], cross y x false, []), ([], cross z x false, [y]),
        ([], cross x z true, [y]), ([z], cross x y true, [])])
    (.symm (.of_replaces ⟨L ++ [([z], cross y x false, [])], [([z], cross x y true, [])], _, _, [],
      [y], .two z x false, by simp [whisker], by simp⟩ ?_ ?_)) (.trans (M' := L ++ M' ++ M)
    (.symm (.of_replaces ⟨L ++ [([z], cross y x false, []), ([], cross z x false, [y])],
      [([], cross x z true, [y]), ([z], cross x y true, [])], _, _, [x], [], .two z y false,
      by simp [whisker, M, M'], by simp⟩ ?_ ?_)) (.trans (M' := L ++ L' ++ M)
    (.symm (.of_replaces ⟨L, M, _, _, [], [], .three z y x, by simp [whisker, L'],
      by simp [whisker, M']⟩ ?_ ?_)) (.trans (M' := [([], cross x y true, [z]),
        ([y], cross x z true, []), ([y], cross z x false, []), ([], cross y x false, [z])] ++ M)
    (.of_replaces ⟨[([], cross x y true, [z]), ([y], cross x z true, [])],
      [([y], cross z x false, []), ([], cross y x false, [z])] ++ M, _, _, [], [x],
      .two y z true, by simp [whisker, L, L'], by simp⟩ ?_ ?_) (.trans
        (M' := [([], cross x y true, [z]), ([], cross y x false, [z])] ++ M)
    (.of_replaces ⟨[([], cross x y true, [z])], [([], cross y x false, [z])] ++ M, _, _, [y], [],
      .two x z true, by simp [whisker], by simp⟩ ?_ ?_)
    (.of_replaces ⟨[], M, _, _, [], [z], .two x y true, by simp [whisker], by simp [M]⟩
      ?_ ?_)))))) <;>
    simp [L, L', M, M', IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]

/-- The pitchfork move for a cup. -/
theorem generated_cup_pitchfork (x z o : Bool) :
    Generated opposite PEmpty.elim PEmpty.elim TangleRelation [z] [x, z, !x]
      [([z], cup x, []), ([], cross z x o, [!x])]
      [([], cup x, [z]), ([x], cross (!x) z (!o), [])] := by
  let c : TangleLayer := ([x], cross (!x) z (!o), [x, !x])
  refine .trans (M' := [([z], cup x, []), ([], cross z x o, [!x]), ([], cup x, [x, z, !x]),
      ([x], cap x, [z, !x])])
    (.symm (.of_replaces ⟨[([z], cup x, []), ([], cross z x o, [!x])], [], _, _, [], [z, !x],
      .zero x, by simp [whisker], by simp⟩ ?_ ?_)) (.trans
    (M' := [([z], cup x, []), ([], cup x, [z, x, !x]), ([x, !x], cross z x o, [!x]),
      ([x], cap x, [z, !x])])
    (.symm (.of_replaces ⟨[([z], cup x, [])], [([x], cap x, [z, !x])], _, _, [], [!x],
      .exchange (cup x) (cross z x o) [], by simp [whisker, Piece.dom, Piece.cod, cup, cross],
      by simp [whisker, Piece.dom, Piece.cod, cup, cross]⟩ ?_ ?_)) (.trans
    (M' := [([z], cup x, []), ([], cup x, [z, x, !x]), c, ([x, z], cap x, [!x])])
    (.of_replaces ⟨[([z], cup x, []), ([], cup x, [z, x, !x])], [], _, _, [x], [!x],
      .pitchfork x z o, by simp [whisker], by simp [whisker, c]⟩ ?_ ?_) (.trans
    (M' := [([], cup x, [z]), ([x, !x, z], cup x, []), c, ([x, z], cap x, [!x])])
    (.symm (.of_replaces ⟨[], [c, ([x, z], cap x, [!x])], _, _, [], [],
      .exchange (cup x) (cup x) [z], by simp [whisker, Piece.dom, Piece.cod, cup],
      by simp [whisker, Piece.dom, Piece.cod, cup]⟩ ?_ ?_)) (.trans
    (M' := [([], cup x, [z]), ([x], cross (!x) z (!o), []), ([x, z, !x], cup x, []),
      ([x, z], cap x, [!x])])
    (.symm (.of_replaces ⟨[([], cup x, [z])], [([x, z], cap x, [!x])], _, _, [x], [],
      .exchange (cross (!x) z (!o)) (cup x) [],
      by simp [whisker, Piece.dom, Piece.cod, cup, cross],
      by simp [whisker, Piece.dom, Piece.cod, cup, cross, c]⟩ ?_ ?_))
    (.of_replaces ⟨[([], cup x, [z]), ([x], cross (!x) z (!o), [])], [], _, _, [x, z], [],
      .zero' x, by simp [whisker], by simp⟩ ?_ ?_))))) <;>
    simp [c, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]

/-- Each move of isotopy is a consequence of the relations. -/
theorem IsotopyRelation.generated {M M' : List TangleLayer} (h : IsotopyRelation M M') :
    M ≠ [] ∧ ∃ s t, Generated opposite PEmpty.elim PEmpty.elim TangleRelation s t M M' := by
  rcases h with (⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨_, f, _⟩) |
    ⟨⟨x, o, rfl | rfl⟩, rfl⟩
  · refine ⟨by simp, _, _, .of_move (.exchange g h m)
      (s := g.dom opposite PEmpty.elim ++ m ++ h.dom opposite PEmpty.elim)
      (t := g.cod opposite PEmpty.elim ++ m ++ h.cod opposite PEmpty.elim) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod]
  · refine ⟨by simp, [x], [x], .of_move (.zero x) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]
  · refine ⟨by simp, [!x], [!x], .of_move (.zero' x) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]
  · refine ⟨by simp, [!x, z, x], [z], .of_move (.pitchfork x z o) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross]
  · exact ⟨by simp, _, _, generated_cup_pitchfork x z o⟩
  · refine ⟨by simp, [x, y], [x, y], .of_move (.two x y o) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]
  · refine ⟨by simp, [x, y, z], [z, y, x], ?_⟩
    cases o with
    | true => exact generated_three x y z
    | false =>
      refine .of_move (.three x y z) ?_ ?_ <;>
        simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]
  · exact f.elim
  · refine ⟨by simp, [x], [x], .of_move (.one' x o) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]
  · refine ⟨by simp, [x], [x], .of_move (.one x o) ?_ ?_⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]

/-- Isotopy of tangle diagrams is generated by the relations of the list, applied inside diagrams
with fixed ends. -/
theorem TangleDiagram.isotopic_iff_tangleRelation {u v : List Bool} {D D' : TangleDiagram u v} :
    TangleDiagram.Isotopic D D' ↔ Relation.EqvGen (fun D D' : TangleDiagram u v ↦
      ∃ (B C M M' : List TangleLayer) (p q : List Bool), TangleRelation M M' ∧
        D.1 = B ++ M.map (whisker p q) ++ C ∧ D'.1 = B ++ M'.map (whisker p q) ++ C) D D' := by
  refine isotopic_iff_generated.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (h.of_forall fun _ _ ↦ IsotopyRelation.generated).2.2
  · exact Generated.of_forall (fun _ _ ↦ TangleRelation.generated) ⟨D.2, D'.2, h⟩

end CautisKamnitzer
