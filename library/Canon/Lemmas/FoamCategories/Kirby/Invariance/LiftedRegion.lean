/-
Regions of moves of framed diagrams, lifted along renamings of the strands.
-/
import Canon.FoamCategories.Kirby.TangleWord

/-!
# Regions of moves

A step of framed isotopy replaces consecutive layers by others with the same words at the ends;
when one side would be empty a neighbouring layer is taken along.  A diagram whose names refine
those of one side of a step refines the other side by the same step.  So the parts of a component
that pass the region may be told apart on both sides at once.

## Main definitions

* `FoamCat.mapLayer`: a layer with its strands mapped.
* `FoamCat.renameLayer`: a layer with its components renamed.
* `FoamCat.IsMoveRegion`: the two sides of a step, neither empty.

## Main results

* `FoamCat.IsMoveRegion.exists_lift`: lifting along renamings.
* `FoamCat.exists_moveRegion_of_tangleStep`: the regions of a step.
-/

open Diagram.Layered

namespace FoamCat

variable {r r' : ℕ}

/-- The strand with its component renamed. -/
def renameStrand (ρ : Option (Fin r') → Option (Fin r)) (x : TangleStrand r') : TangleStrand r :=
  (ρ x.1, x.2)

/-- The piece with its strands mapped. -/
def mapPiece (f : TangleStrand r' → TangleStrand r) :
    Piece (TangleStrand r') PEmpty.{1} → Piece (TangleStrand r) PEmpty.{1}
  | .inl e => e.elim
  | .inr (.inl x) => .cap (f x)
  | .inr (.inr (.inl x)) => .cup (f x)
  | .inr (.inr (.inr (x, y, o))) => .cross (f x) (f y) o

/-- The layer with its strands mapped. -/
def mapLayer (f : TangleStrand r' → TangleStrand r) (l : TangleLayer r') : TangleLayer r :=
  (l.1.map f, mapPiece f l.2.1, l.2.2.map f)

section MapLayer

variable {f : TangleStrand r' → TangleStrand r}
  (hf : ∀ x, f (TangleStrand.reverse x) = TangleStrand.reverse (f x))

include hf

/-- A map of strands that respects reversal maps the word below a layer. -/
theorem dom_mapLayer (l : TangleLayer r') :
    (mapLayer f l).dom TangleStrand.reverse PEmpty.elim =
      (l.dom TangleStrand.reverse PEmpty.elim).map f := by
  obtain ⟨a, e | x | x | ⟨x, y, o⟩, b⟩ := l
  · exact e.elim
  all_goals simp [mapLayer, mapPiece, Layer.dom, Piece.dom, Piece.cap, Piece.cup, Piece.cross, hf]

/-- A map of strands that respects reversal maps the word above a layer. -/
theorem cod_mapLayer (l : TangleLayer r') :
    (mapLayer f l).cod TangleStrand.reverse PEmpty.elim =
      (l.cod TangleStrand.reverse PEmpty.elim).map f := by
  obtain ⟨a, e | x | x | ⟨x, y, o⟩, b⟩ := l
  · exact e.elim
  all_goals simp [mapLayer, mapPiece, Layer.cod, Piece.cod, Piece.cap, Piece.cup, Piece.cross, hf]

/-- A diagram with mapped strands is a diagram. -/
theorem isPath_mapLayer : ∀ {L : List (TangleLayer r')} {P Q : List (TangleStrand r')},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (P.map f) (L.map (mapLayer f)) (Q.map f)
  | [], _, _, h => congrArg _ h
  | l :: _, _, _, ⟨e, h⟩ => ⟨by rw [e, dom_mapLayer hf], by
      rw [cod_mapLayer hf]; exact isPath_mapLayer h⟩

end MapLayer

/-- The layer with its components renamed. -/
def renameLayer (ρ : Option (Fin r') → Option (Fin r)) (l : TangleLayer r') : TangleLayer r :=
  mapLayer (renameStrand ρ) l

variable (ρ : Option (Fin r') → Option (Fin r))

@[simp] theorem renameStrand_reverse (x : TangleStrand r') :
    renameStrand ρ (TangleStrand.reverse x) = TangleStrand.reverse (renameStrand ρ x) :=
  rfl

@[simp] theorem dom_renameLayer (l : TangleLayer r') :
    (renameLayer ρ l).dom TangleStrand.reverse PEmpty.elim =
      (l.dom TangleStrand.reverse PEmpty.elim).map (renameStrand ρ) :=
  dom_mapLayer (f := renameStrand ρ) (fun _ => rfl) l

@[simp] theorem cod_renameLayer (l : TangleLayer r') :
    (renameLayer ρ l).cod TangleStrand.reverse PEmpty.elim =
      (l.cod TangleStrand.reverse PEmpty.elim).map (renameStrand ρ) :=
  cod_mapLayer (f := renameStrand ρ) (fun _ => rfl) l

/-- A diagram with renamed components is a diagram. -/
theorem isPath_renameLayer {L : List (TangleLayer r')} {P Q : List (TangleStrand r')}
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q) :
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (P.map (renameStrand ρ))
      (L.map (renameLayer ρ)) (Q.map (renameStrand ρ)) :=
  isPath_mapLayer (f := renameStrand ρ) (fun _ => rfl) h

/-- Renaming by the identity changes nothing. -/
theorem renameLayer_id (l : TangleLayer r) : renameLayer id l = l := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals simp [renameLayer, mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross,
    show renameStrand (id : Option (Fin r) → _) = id from rfl]

/-- Two diagrams from one word in sequence. -/
theorem isPath_append_layers : ∀ {L L' : List (TangleLayer r)} {P S Q : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L S →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim S L' Q →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P (L ++ L') Q
  | [], _, _, _, _, rfl, h' => h'
  | _ :: _, _, _, _, _, ⟨e, h⟩, h' => ⟨e, isPath_append_layers h h'⟩

/-- A diagram is cut between two sequences of layers. -/
theorem isPath_cut_layers : ∀ {L L' : List (TangleLayer r)} {P Q : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P (L ++ L') Q →
      ∃ S, IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L S ∧
        IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim S L' Q
  | [], _, P, _, h => ⟨P, rfl, h⟩
  | _ :: _, _, _, _, ⟨e, h⟩ =>
    let ⟨S, h₁, h₂⟩ := isPath_cut_layers h
    ⟨S, ⟨e, h₁⟩, h₂⟩

/-- The two ends of a step between regions, neither side empty: a move or a curl move among
straight strands, or one of the moves to nothing together with one neighbouring layer. -/
def IsMoveRegion (P : List (TangleStrand r)) (R R' : List (TangleLayer r))
    (Q : List (TangleStrand r)) : Prop :=
  ∃ (E F M M' : List (TangleLayer r)) (p q : List (TangleStrand r)),
    (Move TangleStrand.reverse PEmpty.elim PEmpty.elim M M' ∨ TangleCurlMove M M') ∧
    R = E ++ M.map (Layer.whisker p q) ++ F ∧ R' = E ++ M'.map (Layer.whisker p q) ++ F ∧
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P R Q ∧
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P R' Q ∧
    (M' ≠ [] ∧ E = [] ∧ F = [] ∨ M' = [] ∧ (E ++ F).length = 1)

variable {ρ}

/-- A split of renamed strands is one of the strands. -/
theorem exists_split_rename {a : List (TangleStrand r')} {x y : List (TangleStrand r)}
    (h : a.map (renameStrand ρ) = x ++ y) :
    ∃ x' y', a = x' ++ y' ∧ x'.map (renameStrand ρ) = x ∧ y'.map (renameStrand ρ) = y :=
  List.map_eq_append_iff.1 h

/-- Two cuts of one word agree if their renamed parts do. -/
theorem eq_of_append_rename {a a' b b' : List (TangleStrand r')} (h : a ++ b = a' ++ b')
    (hl : a.map (renameStrand ρ) = a'.map (renameStrand ρ)) : a = a' ∧ b = b' :=
  List.append_inj h (by simpa using congrArg List.length hl)

/-- Strands with one reversal are one. -/
theorem reverse_inj {x y : TangleStrand r} (h : TangleStrand.reverse x = TangleStrand.reverse y) :
    x = y := by
  simpa [TangleStrand.reverse, Prod.ext_iff] using h

/-- A renamed piece is a cap only if the piece is one. -/
theorem mapPiece_cap {g : Piece (TangleStrand r') PEmpty.{1}} {x : TangleStrand r}
    (h : mapPiece (renameStrand ρ) g = .cap x) : ∃ y, g = .cap y ∧ renameStrand ρ y = x := by
  rcases g with f | y | y | ⟨y, z, o⟩
  · exact f.elim
  all_goals simp [mapPiece, Piece.cap, Piece.cup, Piece.cross] at h ⊢
  exact h

/-- A renamed piece is a cup only if the piece is one. -/
theorem mapPiece_cup {g : Piece (TangleStrand r') PEmpty.{1}} {x : TangleStrand r}
    (h : mapPiece (renameStrand ρ) g = .cup x) : ∃ y, g = .cup y ∧ renameStrand ρ y = x := by
  rcases g with f | y | y | ⟨y, z, o⟩
  · exact f.elim
  all_goals simp [mapPiece, Piece.cap, Piece.cup, Piece.cross] at h ⊢
  exact h

/-- A renamed piece is a crossing only if the piece is one of the same kind. -/
theorem mapPiece_cross {g : Piece (TangleStrand r') PEmpty.{1}} {x x' : TangleStrand r}
    {o : Bool} (h : mapPiece (renameStrand ρ) g = .cross x x' o) :
    ∃ y y', g = .cross y y' o ∧ renameStrand ρ y = x ∧ renameStrand ρ y' = x' := by
  rcases g with f | y | y | ⟨y, z, o⟩
  · exact f.elim
  all_goals simp [mapPiece, Piece.cap, Piece.cup, Piece.cross] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨y, z, rfl, rfl, rfl⟩

/-- Two pieces side by side, lifted. -/
theorem exists_lift_interchange {L : List (TangleLayer r')} {P Q : List (TangleStrand r')}
    {g h : Piece (TangleStrand r) PEmpty.{1}} {m p q : List (TangleStrand r)}
    (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    (e : L.map (renameLayer ρ) = ([([], g, m ++ h.dom TangleStrand.reverse PEmpty.elim),
      (g.cod TangleStrand.reverse PEmpty.elim ++ m, h, [])] : List (TangleLayer r)).map
        (Layer.whisker p q)) :
    ∃ (g' h' : Piece (TangleStrand r') PEmpty.{1}) (m' p' q' : List (TangleStrand r')),
      L = ([([], g', m' ++ h'.dom TangleStrand.reverse PEmpty.elim),
        (g'.cod TangleStrand.reverse PEmpty.elim ++ m', h', [])] : List (TangleLayer r')).map
          (Layer.whisker p' q') ∧
      mapPiece (renameStrand ρ) g' = g ∧ mapPiece (renameStrand ρ) h' = h ∧
      m'.map (renameStrand ρ) = m ∧
      p'.map (renameStrand ρ) = p ∧ q'.map (renameStrand ρ) = q := by
  simp only [List.map_cons, List.map_nil, Layer.whisker, List.map_eq_cons_iff,
    List.map_eq_nil_iff] at e
  obtain ⟨⟨a, g', b⟩, _, rfl, e₁, ⟨a₂, h', b₂⟩, _, rfl, e₂, rfl⟩ := e
  simp only [renameLayer, mapLayer, Prod.mk.injEq, List.append_nil, List.nil_append,
    ← List.append_assoc]
    at e₁ e₂
  obtain ⟨ha, rfl, hb⟩ := e₁
  obtain ⟨ha₂, rfl, hb₂⟩ := e₂
  obtain ⟨x, m', rfl, hx, hm⟩ := exists_split_rename ha₂
  obtain ⟨-, hw, -⟩ := hL
  simp only [Layer.cod, Layer.dom, List.append_assoc] at hw
  have hg : (g'.cod TangleStrand.reverse PEmpty.elim).map (renameStrand ρ) =
      (mapPiece (renameStrand ρ) g').cod TangleStrand.reverse PEmpty.elim := by
    rcases g' with f | y | y | ⟨y, z, o⟩
    · exact f.elim
    all_goals simp [mapPiece, Piece.cod, Piece.cap, Piece.cup, Piece.cross]
  rw [← List.append_assoc a] at hw
  obtain ⟨rfl, hb'⟩ := eq_of_append_rename (ρ := ρ) hw (by rw [List.map_append, ha, hg, hx])
  refine ⟨g', h', m', a, b₂, ?_, rfl, rfl, hm, ha, hb₂⟩
  simp [Layer.whisker, hb']

/-- **Lifting a move.** -/
theorem exists_lift_move {L : List (TangleLayer r')} {P Q : List (TangleStrand r')}
    {M M' : List (TangleLayer r)} {p q : List (TangleStrand r)}
    (hm : Move TangleStrand.reverse PEmpty.elim PEmpty.elim M M' ∨ TangleCurlMove M M')
    (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    (e : L.map (renameLayer ρ) = M.map (Layer.whisker p q)) :
    ∃ (N N' : List (TangleLayer r')) (p' q' : List (TangleStrand r')),
      (Move TangleStrand.reverse PEmpty.elim PEmpty.elim N N' ∨ TangleCurlMove N N') ∧
      L = N.map (Layer.whisker p' q') ∧
      (N'.map (Layer.whisker p' q')).map (renameLayer ρ) = M'.map (Layer.whisker p q) ∧
      N'.length = M'.length ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P (N'.map (Layer.whisker p' q')) Q := by
  rcases hm with (⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨-, f, -⟩) |
    ⟨x, o, rfl, rfl⟩
  · obtain ⟨g', h', m', p', q', rfl, rfl, rfl, rfl, rfl, rfl⟩ := exists_lift_interchange hL e
    obtain ⟨e₁, -, e₃⟩ := hL
    refine ⟨_, [(g'.dom TangleStrand.reverse PEmpty.elim ++ m', h', []),
      ([], g', m' ++ h'.cod TangleStrand.reverse PEmpty.elim)], p', q',
      Or.inl (Or.inl ⟨g', h', m', rfl, rfl⟩), rfl, ?_, rfl, ?_⟩
    · rcases g' with f | a | a | ⟨a, a', o⟩ <;> rcases h' with f' | c | c | ⟨c, c', o'⟩ <;>
        first
        | exact PEmpty.elim ‹_›
        | simp [renameLayer, mapLayer, mapPiece, Layer.whisker, Piece.dom, Piece.cod, Piece.cap,
            Piece.cup, Piece.cross]
    · refine ⟨?_, ?_, ?_⟩
      · rw [e₁]; simp [Layer.whisker, Layer.dom]
      · simp [Layer.whisker, Layer.dom, Layer.cod]
      · rw [← e₃]; simp [IsPath, Layer.whisker, Layer.cod]
  all_goals try simp only [List.map_cons, List.map_nil, Layer.whisker, List.map_eq_cons_iff,
    List.map_eq_nil_iff, List.append_nil, List.nil_append] at e
  · -- zigzag
    obtain ⟨⟨a, g, b⟩, _, rfl, e₁, ⟨a₂, g₂, b₂⟩, _, rfl, e₂, rfl⟩ := e
    simp only [renameLayer, mapLayer, Prod.mk.injEq] at e₁ e₂
    obtain ⟨ha, hg, hb⟩ := e₁
    obtain ⟨ha₂, hg₂, hb₂⟩ := e₂
    obtain ⟨y, rfl, hy⟩ := mapPiece_cup hg
    obtain ⟨z, rfl, -⟩ := mapPiece_cap hg₂
    obtain ⟨y', b, rfl, -, hb⟩ := List.map_eq_cons_iff.1 hb
    obtain ⟨a₂, w, rfl, ha₂', hw'⟩ := exists_split_rename ha₂
    obtain ⟨w, rfl, -⟩ := List.map_eq_singleton_iff.1 hw'
    obtain ⟨h₁, hw, h₃ : _ = Q⟩ := hL
    simp only [Layer.cod, Layer.dom, List.append_assoc] at hw
    obtain ⟨rfl, hw₁⟩ := eq_of_append_rename (ρ := ρ) hw (ha.trans ha₂'.symm)
    simp only [Piece.cod, Piece.dom, Piece.cup, Piece.cap, List.cons_append, List.nil_append,
      List.cons.injEq] at hw₁
    obtain ⟨rfl, h₄, rfl, rfl⟩ := hw₁
    obtain rfl := reverse_inj h₄
    refine ⟨_, [], a, b, Or.inl (Or.inr (Or.inl ⟨y, rfl, rfl⟩)), by simp [Layer.whisker], rfl, rfl,
      ?_⟩
    show P = Q
    simp [h₁, ← h₃, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod]
  · -- the other zigzag
    obtain ⟨⟨a, g, b⟩, _, rfl, e₁, ⟨a₂, g₂, b₂⟩, _, rfl, e₂, rfl⟩ := e
    simp only [renameLayer, mapLayer, Prod.mk.injEq] at e₁ e₂
    obtain ⟨ha, hg, hb⟩ := e₁
    obtain ⟨ha₂, hg₂, hb₂⟩ := e₂
    obtain ⟨y, rfl, -⟩ := mapPiece_cup hg
    obtain ⟨z, rfl, -⟩ := mapPiece_cap hg₂
    obtain ⟨a, y', rfl, ha', hy'⟩ := exists_split_rename ha
    obtain ⟨y', rfl, -⟩ := List.map_eq_singleton_iff.1 hy'
    obtain ⟨z', b₂, rfl, -, hb₂⟩ := List.map_eq_cons_iff.1 hb₂
    obtain ⟨h₁, hw, h₃ : _ = Q⟩ := hL
    simp only [Layer.cod, Layer.dom, List.append_assoc] at hw
    obtain ⟨rfl, hw₁⟩ := eq_of_append_rename (ρ := ρ) hw (ha'.trans ha₂.symm)
    simp only [Piece.cod, Piece.dom, Piece.cup, Piece.cap, List.cons_append, List.nil_append,
      List.cons.injEq] at hw₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₁
    refine ⟨_, [], a, b, Or.inl (Or.inr (Or.inr (Or.inl ⟨y, rfl, rfl⟩))),
      by simp [Layer.whisker], rfl, rfl, ?_⟩
    show P = Q
    simp [h₁, ← h₃, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod]
  · -- a crossing through a cap
    obtain ⟨⟨a, g, b⟩, _, rfl, e₁, ⟨a₂, g₂, b₂⟩, _, rfl, e₂, rfl⟩ := e
    simp only [renameLayer, mapLayer, Prod.mk.injEq] at e₁ e₂
    obtain ⟨ha, hg, hb⟩ := e₁
    obtain ⟨ha₂, hg₂, hb₂⟩ := e₂
    obtain ⟨z', x', rfl, hz', hx'⟩ := mapPiece_cross hg
    obtain ⟨x'', rfl, -⟩ := mapPiece_cap hg₂
    obtain ⟨a, y', rfl, ha', hy'⟩ := exists_split_rename ha
    obtain ⟨y', rfl, -⟩ := List.map_eq_singleton_iff.1 hy'
    obtain ⟨s, b₂, rfl, -, hb₂⟩ := List.map_eq_cons_iff.1 hb₂
    obtain ⟨h₁, hw, h₃ : _ = Q⟩ := hL
    simp only [Layer.cod, Layer.dom, List.append_assoc] at hw
    obtain ⟨rfl, hw₁⟩ := eq_of_append_rename (ρ := ρ) hw (ha'.trans ha₂.symm)
    simp only [Piece.cod, Piece.dom, Piece.cross, Piece.cap, List.cons_append, List.nil_append,
      List.cons.injEq] at hw₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₁
    refine ⟨_, _, a, b, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨z', x', o, rfl, rfl⟩)))),
      by simp [Layer.whisker], ?_, rfl, ?_⟩
    · simp [Layer.whisker, renameLayer, mapLayer, mapPiece, Piece.cross, Piece.cap, ha', hb, hz',
      hx']
    · simp [IsPath, h₁, ← h₃, Layer.whisker, Layer.dom, Layer.cod, Piece.cross, Piece.cap,
        Piece.dom, Piece.cod]
  · -- a crossing through a cup
    obtain ⟨⟨a, g, b⟩, _, rfl, e₁, ⟨a₂, g₂, b₂⟩, _, rfl, e₂, rfl⟩ := e
    simp only [renameLayer, mapLayer, Prod.mk.injEq] at e₁ e₂
    obtain ⟨ha, hg, hb⟩ := e₁
    obtain ⟨ha₂, hg₂, hb₂⟩ := e₂
    obtain ⟨x', rfl, hx'⟩ := mapPiece_cup hg
    obtain ⟨z'', x'', rfl, hz', -⟩ := mapPiece_cross hg₂
    obtain ⟨a, y', rfl, ha', hy'⟩ := exists_split_rename ha
    obtain ⟨y', rfl, -⟩ := List.map_eq_singleton_iff.1 hy'
    obtain ⟨s, b₂, rfl, -, hb₂⟩ := List.map_eq_cons_iff.1 hb₂
    obtain ⟨h₁, hw, h₃ : _ = Q⟩ := hL
    simp only [Layer.cod, Layer.dom, List.append_assoc] at hw
    obtain ⟨rfl, hw₁⟩ := eq_of_append_rename (ρ := ρ) hw (ha'.trans ha₂.symm)
    simp only [Piece.cod, Piece.dom, Piece.cross, Piece.cup, List.cons_append, List.nil_append,
      List.cons.injEq] at hw₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₁
    refine ⟨_, _, a, b, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨y', x', o, rfl, rfl⟩))))), by simp [Layer.whisker], ?_, rfl, ?_⟩
    · simp [Layer.whisker, renameLayer, mapLayer, mapPiece, Piece.cross, Piece.cup, ha', hb, hz',
      hx']
    · simp [IsPath, h₁, ← h₃, Layer.whisker, Layer.dom, Layer.cod, Piece.cross, Piece.cup,
        Piece.dom, Piece.cod]
  · -- the second move
    obtain ⟨⟨a, g, b⟩, _, rfl, e₁, ⟨a₂, g₂, b₂⟩, _, rfl, e₂, rfl⟩ := e
    simp only [renameLayer, mapLayer, Prod.mk.injEq] at e₁ e₂
    obtain ⟨ha, hg, hb⟩ := e₁
    obtain ⟨ha₂, hg₂, hb₂⟩ := e₂
    obtain ⟨x', y', rfl, -, -⟩ := mapPiece_cross hg
    obtain ⟨y'', x'', rfl, -, -⟩ := mapPiece_cross hg₂
    obtain ⟨h₁, hw, h₃ : _ = Q⟩ := hL
    simp only [Layer.cod, Layer.dom, List.append_assoc] at hw
    obtain ⟨rfl, hw₁⟩ := eq_of_append_rename (ρ := ρ) hw (ha.trans ha₂.symm)
    simp only [Piece.cod, Piece.dom, Piece.cross, List.cons_append, List.nil_append,
      List.cons.injEq] at hw₁
    obtain ⟨rfl, rfl, rfl⟩ := hw₁
    refine ⟨_, [], a, b, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x', y', o, rfl, rfl⟩)))))), by simp [Layer.whisker], rfl, rfl, ?_⟩
    show P = Q
    simp [h₁, ← h₃, Layer.dom, Layer.cod, Piece.cross, Piece.dom, Piece.cod]
  · -- the third move
    obtain ⟨⟨a, g, b⟩, _, rfl, e₁, ⟨a₂, g₂, b₂⟩, _, rfl, e₂, ⟨a₃, g₃, b₃⟩, _, rfl, e₃, rfl⟩ := e
    simp only [renameLayer, mapLayer, Prod.mk.injEq] at e₁ e₂ e₃
    obtain ⟨ha, hg, hb⟩ := e₁
    obtain ⟨ha₂, hg₂, hb₂⟩ := e₂
    obtain ⟨ha₃, hg₃, hb₃⟩ := e₃
    obtain ⟨x₁, y₁, rfl, hx, hy⟩ := mapPiece_cross hg
    obtain ⟨x₂, z₂, rfl, -, hz⟩ := mapPiece_cross hg₂
    obtain ⟨y₃, z₃, rfl, -, -⟩ := mapPiece_cross hg₃
    obtain ⟨z₁, b, rfl, -, hb⟩ := List.map_eq_cons_iff.1 hb
    obtain ⟨a₂, y₂, rfl, ha₂', hy₂⟩ := exists_split_rename ha₂
    obtain ⟨y₂, rfl, -⟩ := List.map_eq_singleton_iff.1 hy₂
    obtain ⟨x₃, b₃, rfl, -, hb₃⟩ := List.map_eq_cons_iff.1 hb₃
    obtain ⟨h₁, hw, hw', h₃ : _ = Q⟩ := hL
    simp only [Layer.cod, Layer.dom, List.append_assoc] at hw hw'
    obtain ⟨rfl, hw₁⟩ := eq_of_append_rename (ρ := ρ) hw (ha.trans ha₂'.symm)
    obtain ⟨rfl, hw₂⟩ := eq_of_append_rename (ρ := ρ) hw' (ha.trans ha₃.symm)
    simp only [Piece.cod, Piece.dom, Piece.cross, List.cons_append, List.nil_append,
      List.cons.injEq] at hw₁ hw₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₂
    refine ⟨_, _, a, b, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x₁, y₁, z₁, o, rfl, rfl⟩))))))), by simp [Layer.whisker], ?_, rfl, ?_⟩
    · simp [Layer.whisker, renameLayer, mapLayer, mapPiece, Piece.cross, ha, hb, hx, hy, hz]
    · simp [IsPath, h₁, ← h₃, Layer.whisker, Layer.dom, Layer.cod, Piece.cross, Piece.dom,
        Piece.cod]
  · exact f.elim
  · -- the curls
    obtain ⟨⟨a, g, b⟩, _, rfl, e₁, ⟨a₂, g₂, b₂⟩, _, rfl, e₂, ⟨a₃, g₃, b₃⟩, _, rfl, e₃, rfl⟩ := e
    simp only [renameLayer, mapLayer, Prod.mk.injEq] at e₁ e₂ e₃
    obtain ⟨ha, hg, hb⟩ := e₁
    obtain ⟨ha₂, hg₂, hb₂⟩ := e₂
    obtain ⟨ha₃, hg₃, hb₃⟩ := e₃
    obtain ⟨y, rfl, hy⟩ := mapPiece_cup hg
    obtain ⟨s₂, v, rfl, -, -⟩ := mapPiece_cross hg₂
    obtain ⟨z, rfl, -⟩ := mapPiece_cap hg₃
    obtain ⟨a, s, rfl, ha', hs⟩ := exists_split_rename ha
    obtain ⟨s, rfl, -⟩ := List.map_eq_singleton_iff.1 hs
    obtain ⟨w, b₂, rfl, -, hb₂⟩ := List.map_eq_cons_iff.1 hb₂
    obtain ⟨a₃, t, rfl, ha₃', ht⟩ := exists_split_rename ha₃
    obtain ⟨t, rfl, -⟩ := List.map_eq_singleton_iff.1 ht
    obtain ⟨h₁, hw, hw', h₃ : _ = Q⟩ := hL
    simp only [Layer.cod, Layer.dom, List.append_assoc] at hw hw'
    obtain ⟨rfl, hw₁⟩ := eq_of_append_rename (ρ := ρ) hw (ha'.trans ha₂.symm)
    obtain ⟨rfl, hw₂⟩ := eq_of_append_rename (ρ := ρ) hw' (ha'.trans ha₃'.symm)
    simp only [Piece.cod, Piece.dom, Piece.cross, Piece.cup, Piece.cap, List.cons_append,
      List.nil_append, List.cons.injEq] at hw₁ hw₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₁
    obtain ⟨rfl, h₄, h₅, rfl⟩ := hw₂
    subst h₅
    obtain rfl : s = y := by simpa [TangleStrand.reverse] using h₄
    refine ⟨_, _, a, b, Or.inr ⟨s, o, rfl, rfl⟩, by simp [Layer.whisker, Piece.cup, Piece.cap,
      Piece.cross], ?_, rfl, ?_⟩
    · simp [Layer.whisker, renameLayer, mapLayer, mapPiece, Piece.cup, Piece.cap, Piece.cross,
      ha', hb, hy]
    · simp [IsPath, h₁, ← h₃, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap,
        Piece.cross, Piece.dom, Piece.cod, TangleStrand.reverse]

/-- **A lift of one side lifts the region.** -/
theorem IsMoveRegion.exists_lift {P Q : List (TangleStrand r')} {L : List (TangleLayer r')}
    {R' : List (TangleLayer r)}
    (h : IsMoveRegion (P.map (renameStrand ρ)) (L.map (renameLayer ρ)) R'
      (Q.map (renameStrand ρ)))
    (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q) :
    ∃ L', IsMoveRegion P L L' Q ∧ L'.map (renameLayer ρ) = R' := by
  obtain ⟨E, F, M, M', p, q, hm, e, rfl, -, -, hne⟩ := h
  obtain ⟨L₁₂, F', rfl, e₁₂, rfl⟩ := List.map_eq_append_iff.1 e
  obtain ⟨E', L₂, rfl, rfl, e₂⟩ := List.map_eq_append_iff.1 e₁₂
  obtain ⟨S, hS, hF⟩ := isPath_cut_layers hL
  obtain ⟨S', hE, hM⟩ := isPath_cut_layers hS
  obtain ⟨N, N', p', q', hm', rfl, e', hlen, hN'⟩ := exists_lift_move hm hM e₂
  have hnil : N' = [] ↔ M' = [] := by simp [← List.length_eq_zero_iff, hlen]
  exact ⟨E' ++ N'.map (Layer.whisker p' q') ++ F',
    ⟨E', F', N, N', p', q', hm', rfl, rfl, hL, isPath_append_layers
      (isPath_append_layers hE hN') hF,
      by simpa [hnil] using hne⟩, by rw [List.map_append, List.map_append, e']⟩

/-- A diagram ends on one word. -/
theorem isPath_eq_end : ∀ {L : List (TangleLayer r)} {P Q Q' : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q' → Q = Q'
  | [], _, _, _, h, h' => h.symm.trans h'
  | _ :: _, _, _, _, h, h' => isPath_eq_end h.2 h'.2

/-- A move starts from some layer. -/
theorem ne_nil_of_move {M M' : List (TangleLayer r)}
    (hm : Move TangleStrand.reverse PEmpty.elim PEmpty.elim M M' ∨ TangleCurlMove M M') :
    M ≠ [] := by
  rcases hm with (⟨g, h, m, rfl, -⟩ | ⟨x, rfl, -⟩ | ⟨x, rfl, -⟩ | ⟨z, x, o, rfl, -⟩ |
    ⟨z, x, o, rfl, -⟩ | ⟨x, y, o, rfl, -⟩ | ⟨x, y, z, o, rfl, -⟩ | ⟨-, f, -⟩) | ⟨x, o, rfl, -⟩
  all_goals first
    | exact f.elim
    | exact List.cons_ne_nil _ _

/-- The names of a move are those at its ends. -/
theorem names_mem_of_move {M M' : List (TangleLayer r)} {p q P Q : List (TangleStrand r)}
    (hm : Move TangleStrand.reverse PEmpty.elim PEmpty.elim M M' ∨ TangleCurlMove M M')
    (hP : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P (M.map (Layer.whisker p q)) Q) :
    ∀ l ∈ (M ++ M').map (Layer.whisker p q), ∀ x ∈ l.dom TangleStrand.reverse PEmpty.elim ++
      l.cod TangleStrand.reverse PEmpty.elim, x.1 ∈ (P ++ Q).map Prod.fst := by
  rcases hm with (⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨-, f, -⟩) |
    ⟨x, o, rfl, rfl⟩
  all_goals first
    | exact f.elim
    | obtain ⟨rfl, -, h₃ : _ = Q⟩ := hP
    | obtain ⟨rfl, -, -, h₃ : _ = Q⟩ := hP
  all_goals
    subst h₃
    intro l hl x hx
    have hx' := List.mem_map_of_mem (f := Prod.fst) hx
    clear hx
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false, List.append_nil] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Layer.whisker, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap, Piece.cup,
        Piece.cross, TangleStrand.reverse] at hx' ⊢ <;> grind

/-- **Every name of a region is one at its ends.** -/
theorem IsMoveRegion.names_mem {P Q : List (TangleStrand r)} {R R' : List (TangleLayer r)}
    (h : IsMoveRegion P R R' Q) :
    ∀ l ∈ R ++ R', ∀ x ∈ l.dom TangleStrand.reverse PEmpty.elim ++
      l.cod TangleStrand.reverse PEmpty.elim, x.1 ∈ (P ++ Q).map Prod.fst := by
  obtain ⟨E, F, M, M', p, q, hm, rfl, rfl, hP, hP', ⟨-, rfl, rfl⟩ | ⟨rfl, hl⟩⟩ := h
  · intro l hl
    refine names_mem_of_move hm (by simpa using hP) l ?_
    simpa [List.map_append] using hl
  obtain ⟨⟨l₀, rfl, rfl⟩⟩ | ⟨rfl, l₀, rfl⟩ :
      Nonempty {l₀ // E = [l₀] ∧ F = []} ∨ E = [] ∧ ∃ l₀, F = [l₀] := by
    rcases E with _ | ⟨e, E⟩
    · obtain ⟨l₀, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hl)
      exact Or.inr ⟨rfl, l₀, rfl⟩
    · simp only [List.cons_append, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff,
        List.append_eq_nil_iff] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact Or.inl ⟨e, rfl, rfl⟩
  · simp only [List.map_nil, List.append_nil, List.singleton_append] at hP hP' ⊢
    obtain ⟨rfl, hM⟩ := hP
    obtain ⟨-, rfl : _ = Q⟩ := hP'
    intro l hl x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hl
    rcases hl with (rfl | hl) | rfl
    · exact List.mem_map_of_mem hx
    · have := names_mem_of_move hm hM l (by simpa using hl) x hx
      simp only [List.map_append, List.mem_append] at this ⊢
      exact Or.inr (this.elim id id)
    · exact List.mem_map_of_mem hx
  · simp only [List.map_nil, List.append_nil, List.nil_append] at hP hP' ⊢
    obtain ⟨S, hM, rfl, rfl : _ = Q⟩ := isPath_cut_layers hP
    obtain ⟨rfl, -⟩ := hP'
    intro l hl x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hl
    rcases hl with (hl | rfl) | rfl
    · have := names_mem_of_move hm hM l (by simpa using hl) x hx
      simp only [List.map_append, List.mem_append] at this ⊢
      exact Or.inl (this.elim id id)
    · exact List.mem_map_of_mem hx
    · exact List.mem_map_of_mem hx

/-- **A region of a step is a step.** -/
theorem IsMoveRegion.tangleStep {P Q : List (TangleStrand r)} {R R' : List (TangleLayer r)}
    (h : IsMoveRegion P R R' Q) : TangleStep R R' := by
  obtain ⟨E, F, M, M', p, q, hm | hm, e, e', -⟩ := h
  exacts [Or.inl ⟨E, F, M, M', p, q, hm, e, e'⟩, Or.inr ⟨E, F, M, M', p, q, hm, e, e'⟩]

/-- A move keeps some layer, or another one is beside it. -/
theorem exists_moveRegion_of_tangleStep {ls ls' : List (TangleLayer r)} (h : TangleStep ls ls')
    {U V : List (TangleStrand r)}
    (hls : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U ls V)
    (hls' : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U ls' V) :
    ls' = [] ∨ ∃ (B C R R' : List (TangleLayer r)) (P Q : List (TangleStrand r)),
      IsMoveRegion P R R' Q ∧ R ≠ [] ∧ R' ≠ [] ∧ ls = B ++ R ++ C ∧ ls' = B ++ R' ++ C ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U B P ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim Q C V := by
  obtain ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ : ∃ (B C M M' : List (TangleLayer r))
      (p q : List (TangleStrand r)),
      (Move TangleStrand.reverse PEmpty.elim PEmpty.elim M M' ∨ TangleCurlMove M M') ∧
      ls = B ++ M.map (Layer.whisker p q) ++ C ∧ ls' = B ++ M'.map (Layer.whisker p q) ++ C := by
    rcases h with ⟨B, C, M, M', p, q, h, h₁, h₂⟩ | ⟨B, C, M, M', p, q, h, h₁, h₂⟩
    exacts [⟨B, C, M, M', p, q, Or.inl h, h₁, h₂⟩, ⟨B, C, M, M', p, q, Or.inr h, h₁, h₂⟩]
  have hM := ne_nil_of_move hm
  obtain ⟨Q, hBM, hC⟩ := isPath_cut_layers hls
  obtain ⟨P, hB, hMP⟩ := isPath_cut_layers hBM
  obtain ⟨Q', hBM', hC'⟩ := isPath_cut_layers hls'
  obtain ⟨P', hB', hMP'⟩ := isPath_cut_layers hBM'
  obtain rfl := isPath_eq_end hB hB'
  rcases C with _ | ⟨l, C⟩
  · obtain rfl : Q = V := hC
    obtain rfl : Q' = Q := hC'
    rcases eq_or_ne M' [] with rfl | hM'
    · rcases List.eq_nil_or_concat B with rfl | ⟨B, l, rfl⟩
      · exact Or.inl rfl
      rw [List.concat_eq_append] at hB ⊢
      obtain ⟨S, hS, hl⟩ := isPath_cut_layers hB
      exact Or.inr ⟨B, [], [l] ++ M.map (Layer.whisker p q), [l], S, Q',
        ⟨[l], [], M, [], p, q, hm, by simp, by simp, isPath_append_layers hl hMP,
          by simpa using isPath_append_layers hl hMP', Or.inr ⟨rfl, rfl⟩⟩,
        by simp, by simp, by simp, by simp, hS, rfl⟩
    · exact Or.inr ⟨B, [], M.map (Layer.whisker p q), M'.map (Layer.whisker p q), P, Q',
        ⟨[], [], M, M', p, q, hm, by simp, by simp, hMP, hMP', Or.inl ⟨hM', rfl, rfl⟩⟩,
        by simpa, by simpa, rfl, rfl, hB, rfl⟩
  obtain rfl : Q = Q' := hC.1.trans hC'.1.symm
  rcases eq_or_ne M' [] with rfl | hM'
  · have hl : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim Q [l]
        (l.cod TangleStrand.reverse PEmpty.elim) := ⟨hC.1, rfl⟩
    exact Or.inr ⟨B, C, M.map (Layer.whisker p q) ++ [l], [l], P,
      l.cod TangleStrand.reverse PEmpty.elim,
      ⟨[], [l], M, [], p, q, hm, by simp, by simp, isPath_append_layers hMP hl,
        by simpa using isPath_append_layers hMP' hl, Or.inr ⟨rfl, rfl⟩⟩,
      by simp, by simp, by simp, by simp, hB, hC.2⟩
  · exact Or.inr ⟨B, l :: C, M.map (Layer.whisker p q), M'.map (Layer.whisker p q), P, Q,
      ⟨[], [], M, M', p, q, hm, by simp, by simp, hMP, hMP', Or.inl ⟨hM', rfl, rfl⟩⟩,
      by simpa, by simpa, rfl, rfl, hB, hC⟩

end FoamCat
