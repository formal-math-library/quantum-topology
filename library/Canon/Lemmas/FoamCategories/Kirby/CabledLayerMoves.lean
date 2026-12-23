import Canon.Lemmas.FoamCategories.Kirby.BlockSlide
import Canon.Lemmas.FoamCategories.Kirby.CabledMoves

/-!
# Regular isotopy of cabled diagrams

When every strand becomes as many parallels as its component asks, a diagram becomes a planar
word.  The diagrams before and after a move of regular isotopy become words related by isotopy
moves of planar words.

## Main definitions

* `FoamCat.cabledWord`: the word of a cabled diagram.

## Main results

* `FoamCat.map_ofLayer_cableLayer`: the word of one cabled layer.
* `FoamCat.isotopyMove_cabledWord_step`: **regular isotopy of cabled diagrams**.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ} (w : Option (Fin r) → ℕ)

/-- The number of parallels in a row of cabled strands. -/
def cabledWidth (p : List (TangleStrand r)) : ℕ := (p.map fun x => w x.1).sum

@[simp] theorem cabledWidth_nil : cabledWidth w ([] : List (TangleStrand r)) = 0 := rfl

@[simp] theorem cabledWidth_cons (x : TangleStrand r) (p : List (TangleStrand r)) :
    cabledWidth w (x :: p) = w x.1 + cabledWidth w p :=
  rfl

@[simp] theorem cabledWidth_append (p q : List (TangleStrand r)) :
    cabledWidth w (p ++ q) = cabledWidth w p + cabledWidth w q := by
  simp [cabledWidth]

/-- The word of a cabled piece standing alone. -/
def cabledPiece : Piece (TangleStrand r) PEmpty.{1} → List PlanarPiece
  | .inl f => f.elim
  | .inr (.inl x) => nestedCaps (w x.1)
  | .inr (.inr (.inl x)) => nestedCups (w x.1)
  | .inr (.inr (.inr (x, y, o))) => grid o (w x.1) (w y.1)

/-- The word of a cabled sequence of layers. -/
def cabledWord : List (TangleLayer r) → List PlanarPiece
  | [] => []
  | l :: ls => (cabledPiece w l.2.1).map (PlanarPiece.move (cabledWidth w l.1)) ++ cabledWord ls

/-- One cabled sequence after another. -/
theorem cabledWord_append : ∀ ls ls' : List (TangleLayer r),
    cabledWord w (ls ++ ls') = cabledWord w ls ++ cabledWord w ls'
  | [], _ => rfl
  | l :: ls, ls' => by simp [cabledWord, cabledWord_append ls ls']

/-- Further straight strands move the word. -/
theorem cabledWord_whisker (p q : List (TangleStrand r)) : ∀ ls : List (TangleLayer r),
    cabledWord w (ls.map (Layer.whisker p q)) =
      (cabledWord w ls).map (PlanarPiece.move (cabledWidth w p))
  | [] => rfl
  | l :: ls => by
    simp [cabledWord, cabledWord_whisker p q ls, Layer.whisker, List.map_map, Function.comp_def]

/-- **The word of a cabled layer**, for any lists of parallels of the right lengths. -/
theorem map_ofLayer_cableLayer (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) (j : ℕ)
    (he : ∀ s σ, (layerSegments l j)[s]? = some σ → (e s).length = w σ.strand.1) :
    (cableLayer e l).map PlanarPiece.ofLayer =
      (cabledPiece w l.2.1).map (PlanarPiece.move (cabledWidth w l.1)) := by
  have he' : ∀ s x, ((layerSegments l j).map Segment.strand)[s]? = some x →
      (e s).length = w x.1 := by
    intro s x h
    rw [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨σ, hσ, rfl⟩ := h
    exact he s σ hσ
  rw [map_strand_layerSegments] at he'
  obtain ⟨p, piece, q⟩ := l
  have hp : leftCount e p.length = cabledWidth w p := by
    refine congrArg List.sum (List.ext_getElem (by simp) fun i h h' => ?_)
    have hi : i < p.length := by simpa using h
    simpa using he' i p[i] (by simp [List.getElem?_append, hi])
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · rw [map_ofLayer_cableLayer_cap, hp, he' p.length x (by simp)]
    rfl
  · rw [map_ofLayer_cableLayer_cup, hp, he' p.length x (by simp)]
    rfl
  · rw [map_ofLayer_cableLayer_cross, hp, he' p.length x (by simp),
      he' (p.length + 1) y (by simp)]
    rfl

/-- A cabled piece begins on its lower strands and ends on its upper ones. -/
theorem fits_cabledPiece (g : Piece (TangleStrand r) PEmpty.{1}) :
    Fits (cabledWidth w (g.dom TangleStrand.reverse PEmpty.elim)) (cabledPiece w g) ∧
      wordAfter (cabledWidth w (g.dom TangleStrand.reverse PEmpty.elim)) (cabledPiece w g) =
        cabledWidth w (g.cod TangleStrand.reverse PEmpty.elim) := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · simpa [cabledPiece, Piece.dom, Piece.cod, TangleStrand.reverse, Nat.two_mul] using
      fits_nestedCaps (w x.1)
  · simpa [cabledPiece, Piece.dom, Piece.cod, TangleStrand.reverse, Nat.two_mul] using
      fits_nestedCups (w x.1)
  · simpa [cabledPiece, Piece.dom, Piece.cod, Nat.add_comm (w y.1)] using
      fits_grid o (w x.1) (w y.1)

/-- A cabled diagram fits between its two words. -/
theorem fits_cabledWord : ∀ {ls : List (TangleLayer r)} {a b : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b →
      Fits (cabledWidth w a) (cabledWord w ls) ∧
        wordAfter (cabledWidth w a) (cabledWord w ls) = cabledWidth w b
  | [], a, b, h => by
    obtain rfl : a = b := h
    exact ⟨trivial, rfl⟩
  | l :: ls, a, b, h => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨f, f'⟩ := fits_cabledPiece w l.2.1
    obtain ⟨g, g'⟩ := fits_cabledWord h
    have F := (f.move (cabledWidth w l.1)).pad (cabledWidth w l.2.2)
    have F' := (f.move (cabledWidth w l.1)).wordAfter_pad (cabledWidth w l.2.2)
    rw [f.wordAfter_move, f'] at F'
    simp only [Layer.dom, Layer.cod, cabledWidth_append] at g g' ⊢
    exact ⟨fits_append.2 ⟨F, by rwa [F']⟩, by rw [cabledWord, wordAfter_append, F', g']⟩

/-- The diagram cut between two sequences of layers. -/
theorem exists_isPath_split : ∀ {ls ls' : List (TangleLayer r)} {a b : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a (ls ++ ls') b →
      ∃ m, IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls m ∧
        IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim m ls' b
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | _ :: _, _, _, _, h =>
    let ⟨m, h₁, h₂⟩ := exists_isPath_split h.2
    ⟨m, ⟨h.1, h₁⟩, h₂⟩

/-- **The cables of a move**: the two sides are words related by isotopy moves, on the strands
below the first layer. -/
theorem isotopyMove_cabledWord_move {M M' : List (TangleLayer r)}
    (h : Move TangleStrand.reverse PEmpty.elim PEmpty.elim M M') :
    ∃ l M₀, M = l :: M₀ ∧ IsotopyMove (cabledWidth w (l.dom TangleStrand.reverse PEmpty.elim))
      (cabledWord w M) (cabledWord w M') := by
  rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨-, f, -⟩
  · refine ⟨_, _, rfl, ?_⟩
    obtain ⟨f, f'⟩ := fits_cabledPiece w g
    obtain ⟨F, -⟩ := fits_cabledPiece w h
    have hI := IsotopyMove.of_wordMove (WordMove.interchange (f.pad (cabledWidth w m)) F)
    rw [f.wordAfter_pad, f'] at hI
    simpa [cabledWord, Layer.dom, Nat.add_assoc] using hI
  · refine ⟨_, _, rfl, ?_⟩
    simpa [cabledWord, cabledPiece, Piece.cup, Piece.cap, Piece.dom, Layer.dom] using
      IsotopyMove.nested_zigzag (w x.1)
  · refine ⟨_, _, rfl, ?_⟩
    simpa [cabledWord, cabledPiece, Piece.cup, Piece.cap, Piece.dom, Layer.dom,
      TangleStrand.reverse] using IsotopyMove.nested_zigzag' (w x.1)
  · refine ⟨_, _, rfl, ?_⟩
    simpa [cabledWord, cabledPiece, Piece.cross, Piece.cap, Piece.dom, Layer.dom,
      TangleStrand.reverse, Nat.add_assoc] using IsotopyMove.grid_nestedCaps o (w x.1) (w z.1)
  · refine ⟨_, _, rfl, ?_⟩
    simpa [cabledWord, cabledPiece, Piece.cross, Piece.cup, Piece.dom, Layer.dom,
      TangleStrand.reverse] using IsotopyMove.nestedCups_grid o (w x.1) (w z.1)
  · refine ⟨_, _, rfl, ?_⟩
    simpa [cabledWord, cabledPiece, Piece.cross, Piece.dom, Layer.dom] using
      IsotopyMove.grid_grid o (w y.1) (w x.1)
  · refine ⟨_, _, rfl, ?_⟩
    simpa [cabledWord, cabledPiece, Piece.cross, Piece.dom, Layer.dom, Nat.add_assoc] using
      IsotopyMove.grid_r3 o o (w x.1) (w y.1) (w z.1)
  · exact f.elim

/-- **Regular isotopy of cabled diagrams**: one step gives words related by isotopy moves. -/
theorem isotopyMove_cabledWord_step {ls ls' : List (TangleLayer r)}
    (h : Step TangleStrand.reverse PEmpty.elim PEmpty.elim ls ls')
    {a b : List (TangleStrand r)}
    (hls : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b) :
    IsotopyMove (cabledWidth w a) (cabledWord w ls) (cabledWord w ls') := by
  obtain ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ := h
  rw [List.append_assoc] at hls
  obtain ⟨s, hB, hrest⟩ := exists_isPath_split hls
  obtain ⟨l, M₀, hl, hmove⟩ := isotopyMove_cabledWord_move w hm
  subst hl
  obtain ⟨hs, -⟩ := hrest
  obtain ⟨f, f'⟩ := fits_cabledWord w hB
  simp only [cabledWord_append, cabledWord_whisker, List.append_assoc]
  refine IsotopyMove.context _ f f' ?_
  subst hs
  simpa [Layer.whisker, Layer.dom, Nat.add_assoc] using
    (hmove.move (cabledWidth w p)).pad (cabledWidth w q)

end FoamCat
