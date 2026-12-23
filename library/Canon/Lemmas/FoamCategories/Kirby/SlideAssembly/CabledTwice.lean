/-
Cables of cables.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledCurl
import Canon.Lemmas.FoamCategories.Kirby.CabledLayerMoves

/-!
# Cables of cables

A layer cabled by lists of named strands and cabled again by numbers of parallels of the names is,
up to isotopy moves of planar words, the layer cabled by the total numbers of parallels.  So a
diagram with a doubled component has the cables of the diagram itself.

## Main results

* `FoamCat.isotopyMove_cabledWord_cableLayer`: **cabling twice is cabling once**.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ} (w : Option (Fin r) → ℕ)

/-- The strands crossed by one strand, cabled: one grid. -/
theorem isotopyMove_cabledWord_pass (z : TangleStrand r) (o : Bool) (u v : List (TangleStrand r)) :
    ∀ Y d : List (TangleStrand r),
    IsotopyMove (cabledWidth w u + (cabledWidth w d + (w z.1 + cabledWidth w Y)))
      (cabledWord w ((Layer.pass (N := PEmpty.{1}) z o d Y).map (Layer.whisker u v)))
      ((grid o (w z.1) (cabledWidth w Y)).map
        (PlanarPiece.move (cabledWidth w u + cabledWidth w d)))
  | [], d => by
    simp only [Layer.pass, List.map_nil, cabledWord, cabledWidth_nil, grid_zero_right,
      List.map_nil]
    exact IsotopyMove.refl _ []
  | y :: Y, d => by
    set A := w z.1 with hA
    have ih := isotopyMove_cabledWord_pass z o u v Y (d ++ [y])
    simp only [cabledWidth_append, cabledWidth_cons, cabledWidth_nil, Nat.add_zero] at ih
    obtain ⟨f, f'⟩ := fits_placed (c := cabledWidth w u + cabledWidth w d)
      (y := cabledWidth w Y) (fits_grid o A (w y.1))
      (N := cabledWidth w u + (cabledWidth w d + (A + cabledWidth w (y :: Y))))
      (N' := cabledWidth w u + (cabledWidth w d + w y.1 + (A + cabledWidth w Y)))
      (by simp; omega) (by omega)
    have h₁ :
        IsotopyMove (cabledWidth w u + (cabledWidth w d + (A + cabledWidth w (y :: Y)))) _ _ :=
      IsotopyMove.append_left f (by rw [f']; exact ih)
    refine IsotopyMove.trans ?_ (h₁.trans ?_)
    · refine IsotopyMove.of_eq ?_
      simp [Layer.pass, cabledWord, cabledPiece, Layer.whisker, Piece.cross, hA]
    · have h₂ := ((IsotopyMove.grid_add_right (o := o) (w y.1) (cabledWidth w Y) A).symm.move
        (cabledWidth w u + cabledWidth w d))
      simpa [List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        h₂

/-- A row of strands crossed by a row, cabled: one grid. -/
theorem isotopyMove_cabledWord_rows (o : Bool) (Y v : List (TangleStrand r)) :
    ∀ X u : List (TangleStrand r),
    IsotopyMove (cabledWidth w u + (cabledWidth w X + (cabledWidth w Y + cabledWidth w v)))
      (cabledWord w (X.mapIdx fun j z => (Layer.pass (N := PEmpty.{1}) z o [] Y).map
        (Layer.whisker (u ++ X.take j) (X.drop (j + 1) ++ v))).reverse.flatten)
      ((grid o (cabledWidth w X) (cabledWidth w Y)).map (PlanarPiece.move (cabledWidth w u)))
  | [], u => by simpa [cabledWord, grid] using IsotopyMove.refl _ []
  | x :: X, u => by
    have ih := isotopyMove_cabledWord_rows o Y v X (u ++ [x])
    simp only [List.append_assoc, List.singleton_append, cabledWidth_append, cabledWidth_cons,
      cabledWidth_nil, Nat.add_zero] at ih
    have hp := (isotopyMove_cabledWord_pass w x o u (X ++ v) Y []).pad
      (cabledWidth w X + cabledWidth w v)
    simp only [cabledWidth_nil, Nat.zero_add, Nat.add_zero] at hp
    rw [show cabledWidth w u + (w x.1 + cabledWidth w Y) + (cabledWidth w X + cabledWidth w v) =
      cabledWidth w u + (w x.1 + cabledWidth w X + (cabledWidth w Y + cabledWidth w v)) by omega]
      at hp
    rw [show cabledWidth w u + w x.1 + (cabledWidth w X + (cabledWidth w Y + cabledWidth w v)) =
      cabledWidth w u + (w x.1 + cabledWidth w X + (cabledWidth w Y + cabledWidth w v)) by omega]
      at ih
    obtain ⟨f, f'⟩ := fits_placed (c := cabledWidth w u + w x.1) (y := cabledWidth w v)
      (fits_grid o (cabledWidth w X) (cabledWidth w Y))
      (N := cabledWidth w u + (w x.1 + cabledWidth w X + (cabledWidth w Y + cabledWidth w v)))
      (N' := cabledWidth w u + (w x.1 + cabledWidth w X + (cabledWidth w Y + cabledWidth w v)))
      (by omega) (by omega)
    have h₁ := ih.append (cabledWord w ((Layer.pass (N := PEmpty.{1}) x o [] Y).map
      (Layer.whisker u (X ++ v))))
    have h₂ := IsotopyMove.append_left f (by rw [f']; exact hp)
    refine IsotopyMove.trans ?_ (h₁.trans (h₂.trans ?_))
    · exact IsotopyMove.of_eq (by simp [cabledWord_append, List.mapIdx_cons])
    · refine IsotopyMove.of_eq ?_
      rw [cabledWidth_cons, grid_add, List.map_append, List.map_map]
      simp [Function.comp_def]

/-- Nested cups, cabled: nested cups. -/
theorem cabledWord_nested_cups (v : List (TangleStrand r)) :
    ∀ X u : List (TangleStrand r),
    cabledWord w (X.mapIdx fun j z =>
        ((u ++ X.take j, Piece.cup z,
          ((X.take j).map TangleStrand.reverse).reverse ++ v) : TangleLayer r)) =
      (nestedCups (cabledWidth w X)).map (PlanarPiece.move (cabledWidth w u)) := by
  intro X
  induction X using List.reverseRecOn with
  | nil => simp [cabledWord, nestedCups]
  | append_singleton X x ih =>
    intro u
    rw [List.mapIdx_append, cabledWord_append]
    have : (X.mapIdx fun j z =>
        ((u ++ (X ++ [x]).take j, Piece.cup z,
          (((X ++ [x]).take j).map TangleStrand.reverse).reverse ++ v) : TangleLayer r)) =
      X.mapIdx fun j z => ((u ++ X.take j, Piece.cup z,
          ((X.take j).map TangleStrand.reverse).reverse ++ v) : TangleLayer r) := by
      refine List.ext_getElem (by simp) fun j h h' => ?_
      have hj : j ≤ X.length := (by simpa using h : j < X.length).le
      rw [List.getElem_mapIdx, List.getElem_mapIdx, List.take_append_of_le_length hj]
    rw [this, ih, cabledWidth_append, nestedCups_add]
    simp [cabledWord, cabledPiece, Piece.cup, List.map_map, Function.comp_def]

/-- Nested caps, cabled: nested caps. -/
theorem cabledWord_nested_caps (v : List (TangleStrand r)) :
    ∀ X u : List (TangleStrand r),
    cabledWord w (X.mapIdx fun j z =>
        ((u ++ ((X.drop (j + 1)).map TangleStrand.reverse).reverse, Piece.cap z,
          X.drop (j + 1) ++ v) : TangleLayer r)) =
      (nestedCaps (cabledWidth w X)).map (PlanarPiece.move (cabledWidth w u))
  | [], u => by simp [cabledWord, nestedCaps]
  | x :: X, u => by
    have e : cabledWidth w ((X.map TangleStrand.reverse).reverse) = cabledWidth w X := by
      simp [cabledWidth, List.map_reverse, TangleStrand.reverse, Function.comp_def]
    rw [List.mapIdx_cons, cabledWidth_cons, Nat.add_comm (w x.1), nestedCaps_add]
    simp only [cabledWord, List.drop_succ_cons, List.drop_zero, cabledWidth_append, e,
      cabledWord_nested_caps v X u, cabledPiece]
    simp [Piece.cap, List.map_map, Function.comp_def]

/-- **Cabling twice is cabling once**: a layer cabled by lists of named strands, then by numbers
of parallels of the names, is the layer cabled by the totals. -/
theorem isotopyMove_cabledWord_cableLayer (W : Option (Fin r) → ℕ)
    (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) (j : ℕ)
    (he : ∀ s σ, (layerSegments l j)[s]? = some σ → cabledWidth w (e s) = W σ.strand.1) :
    IsotopyMove (cabledWidth W (l.dom TangleStrand.reverse PEmpty.elim))
      (cabledWord w (cableLayer e l))
      ((cabledPiece W l.2.1).map (PlanarPiece.move (cabledWidth W l.1))) := by
  have he' : ∀ s x, ((layerSegments l j).map Segment.strand)[s]? = some x →
      cabledWidth w (e s) = W x.1 := by
    intro s x h
    rw [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨σ, hσ, rfl⟩ := h
    exact he s σ hσ
  rw [map_strand_layerSegments] at he'
  obtain ⟨p, piece, q⟩ := l
  have hflat : ∀ (f : ℕ → List (TangleStrand r)) (n : ℕ),
      cabledWidth w ((List.range n).flatMap f) =
        ((List.range n).map fun s => cabledWidth w (f s)).sum := fun f n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih]
  have hp : cabledWidth w ((List.range p.length).flatMap e) = cabledWidth W p := by
    rw [hflat]
    refine congrArg List.sum (List.ext_getElem (by simp) fun i h h' => ?_)
    have hi : i < p.length := by simpa using h
    simpa using he' i p[i] (by simp [List.getElem?_append, hi])
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · refine IsotopyMove.of_eq ?_
    simp only [cableLayer]
    rw [cabledWord_nested_caps, hp, he' p.length x (by simp)]
    rfl
  · refine IsotopyMove.of_eq ?_
    simp only [cableLayer]
    rw [cabledWord_nested_cups, hp, he' p.length x (by simp)]
    rfl
  · have hq : cabledWidth w ((List.range q.length).flatMap fun i => e (p.length + 2 + i)) =
        cabledWidth W q := by
      rw [hflat]
      refine congrArg List.sum (List.ext_getElem (by simp) fun i h h' => ?_)
      have hi : i < q.length := by simpa using h
      simpa using he' (p.length + 2 + i) q[i]
        (by simp [Nat.add_assoc, Nat.add_comm 2, hi])
    have h := isotopyMove_cabledWord_rows w o (e (p.length + 1))
      ((List.range q.length).flatMap fun i => e (p.length + 2 + i)) (e p.length)
      ((List.range p.length).flatMap e)
    rw [hp, hq, he' p.length x (by simp), he' (p.length + 1) y (by simp)] at h
    have hn : cabledWidth W (Layer.dom TangleStrand.reverse PEmpty.elim
          ((p, Piece.cross x y o, q) : TangleLayer r)) =
        cabledWidth W p + (W x.1 + (W y.1 + cabledWidth W q)) := by
      simp [Layer.dom, Piece.dom, Piece.cross]
    exact hn ▸ h

end FoamCat
