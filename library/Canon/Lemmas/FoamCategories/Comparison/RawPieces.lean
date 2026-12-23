/-
The pieces of a diagram by the coordinates of their marks.
-/
import Canon.FoamCategories.ColouredHomology

/-!
# Pieces by coordinates

A mark has the number of its boundary and its place there as coordinates.  The arcs and crossings
of a sequence of layers are computed on coordinates, layer by layer.

* `FoamCat.ColouredKR.markCoord`: the coordinates of a mark.
* `FoamCat.ColouredKR.rawArcs`, `FoamCat.ColouredKR.rawCrossings`: the pieces on coordinates.
* `FoamCat.ColouredKR.pieces_coord`: they are those of the diagram.
-/

namespace FoamCat.ColouredKR

open Diagram.Layered

variable {n : ℕ}

/-- The coordinates of a mark. -/
def markCoord (D : LinkDiagram n) (p : Point D) : ℕ × ℕ :=
  (p.1, p.2)

/-- Coordinates determine marks. -/
theorem markCoord_injective (D : LinkDiagram n) : Function.Injective (markCoord D) := by
  rintro ⟨i, a⟩ ⟨i', a'⟩ h
  simp only [markCoord, Prod.mk.injEq] at h
  obtain rfl : i = i' := Fin.ext h.1
  rw [Fin.ext h.2]

/-- The ends of a piece between two coordinates, the first being its head if it runs forwards. -/
def coordPair (forward : Bool) (u v : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if forward then (u, v) else (v, u)

/-- Straight strands `w` between the boundaries `i` and `i + 1`, the first at the places `a`
below and `a'` above. -/
def straightArcs (i : ℕ) : List (Strand n) → ℕ → ℕ → List ((ℕ × ℕ) × (ℕ × ℕ))
  | [], _, _ => []
  | z :: w, a, a' => coordPair z.forward (i + 1, a') (i, a) :: straightArcs i w (a + 1) (a' + 1)

/-- Straight strands of a concatenated word. -/
theorem straightArcs_append (i : ℕ) : ∀ (u v : List (Strand n)) (a a' : ℕ),
    straightArcs i (u ++ v) a a' =
      straightArcs i u a a' ++ straightArcs i v (a + u.length) (a' + u.length)
  | [], _, _, _ => rfl
  | z :: u, v, a, a' => by
    rw [List.cons_append, straightArcs, straightArcs, straightArcs_append i u v, List.cons_append,
      List.length_cons]
    simp only [Nat.add_assoc, Nat.add_comm 1]

/-- The arc of a turn. -/
def turnArcs (i a : ℕ) : Piece (Strand n) PEmpty.{1} → List ((ℕ × ℕ) × (ℕ × ℕ))
  | .inr (.inl x) => [coordPair x.forward (i, a) (i, a + 1)]
  | .inr (.inr (.inl x)) => [coordPair x.forward (i + 1, a) (i + 1, a + 1)]
  | .inr (.inr (.inr _)) => []
  | .inl f => f.elim

/-- The arc of a cap starts at the leg that runs forwards, into the cap, and ends at the other. -/
theorem turnArcs_cap (i a : ℕ) (x : Strand n) :
    let legs := (Piece.cap x : Piece (Strand n) PEmpty.{1}).dom Strand.reverse PEmpty.elim
    ∃ j k : Fin legs.length, legs[j].forward = true ∧ legs[k].forward = false ∧
      turnArcs i a (Piece.cap x) = [((i, a + k), (i, a + j))] := by
  cases hx : x.forward
  · exact ⟨(0 : Fin 2), (1 : Fin 2), by
      simp [Piece.cap, Piece.dom, Strand.reverse, turnArcs, coordPair, hx]⟩
  · exact ⟨(1 : Fin 2), (0 : Fin 2), by
      simp [Piece.cap, Piece.dom, Strand.reverse, turnArcs, coordPair, hx]⟩

/-- The arc of a cup starts at the leg that runs backwards, into the cup, and ends at the
other. -/
theorem turnArcs_cup (i a : ℕ) (x : Strand n) :
    let legs := (Piece.cup x : Piece (Strand n) PEmpty.{1}).cod Strand.reverse PEmpty.elim
    ∃ j k : Fin legs.length, legs[j].forward = false ∧ legs[k].forward = true ∧
      turnArcs i a (Piece.cup x) = [((i + 1, a + k), (i + 1, a + j))] := by
  cases hx : x.forward
  · exact ⟨(0 : Fin 2), (1 : Fin 2), by
      simp [Piece.cup, Piece.cod, Strand.reverse, turnArcs, coordPair, hx]⟩
  · exact ⟨(1 : Fin 2), (0 : Fin 2), by
      simp [Piece.cup, Piece.cod, Strand.reverse, turnArcs, coordPair, hx]⟩

/-- The arcs of a layer above the boundary `i`. -/
def rawLayerArcs (i : ℕ) (l : LinkLayer n) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  straightArcs i l.1 0 0 ++
    straightArcs i l.2.2 (l.1.length + (l.2.1.dom Strand.reverse PEmpty.elim).length)
      (l.1.length + (l.2.1.cod Strand.reverse PEmpty.elim).length) ++
    turnArcs i l.1.length l.2.1

/-- The crossing of a layer: the colours at the bottom, the sign and the four corners. -/
def rawLayerCrossings (i : ℕ) : LinkLayer n → List (ℕ × ℕ × Bool × (Fin 4 → ℕ × ℕ))
  | (p, .inr (.inr (.inr (x, y, over))), _) =>
    let a := p.length
    let xStart := if x.forward then (i, a) else (i + 1, a + 1)
    let xEnd := if x.forward then (i + 1, a + 1) else (i, a)
    let yStart := if y.forward then (i, a + 1) else (i + 1, a)
    let yEnd := if y.forward then (i + 1, a) else (i, a + 1)
    let positive := decide (strandCrossingSign x y over = 1)
    if x.forward = y.forward then
      [(y.colour, x.colour, positive, ![yStart, xStart, xEnd, yEnd])]
    else [(x.colour, y.colour, positive, ![xStart, yStart, yEnd, xEnd])]
  | _ => []

/-- The arcs of a sequence of layers above the boundary `i`. -/
def rawArcs : ℕ → List (LinkLayer n) → List ((ℕ × ℕ) × (ℕ × ℕ))
  | _, [] => []
  | i, l :: ls => rawLayerArcs i l ++ rawArcs (i + 1) ls

/-- The crossings of a sequence of layers above the boundary `i`. -/
def rawCrossings : ℕ → List (LinkLayer n) → List (ℕ × ℕ × Bool × (Fin 4 → ℕ × ℕ))
  | _, [] => []
  | i, l :: ls => rawLayerCrossings i l ++ rawCrossings (i + 1) ls

/-- Pieces of concatenated sequences. -/
theorem rawArcs_append : ∀ (i : ℕ) (A B : List (LinkLayer n)),
    rawArcs i (A ++ B) = rawArcs i A ++ rawArcs (i + A.length) B ∧
      rawCrossings i (A ++ B) = rawCrossings i A ++ rawCrossings (i + A.length) B
  | _, [], _ => ⟨rfl, rfl⟩
  | i, l :: A, B => by
    obtain ⟨h₁, h₂⟩ := rawArcs_append (i + 1) A B
    simp only [List.cons_append, rawArcs, rawCrossings, h₁, h₂, List.append_assoc,
      List.length_cons, show i + 1 + A.length = i + (A.length + 1) by omega, and_self]

variable {P : Type} {colP : P → ℕ}

/-- The straight strands of a layer on coordinates. -/
theorem map_ofFn_straight (f : P → ℕ × ℕ) (i : ℕ) : ∀ (w : List (Strand n)) (a a' : ℕ)
    (c d : Fin w.length → P) (h : ∀ j, colP (c j) = colP (d j)),
    (∀ j, f (d j) = (i, a + j)) → (∀ j, f (c j) = (i + 1, a' + j)) →
    ((List.ofFn fun j => Arc.directed (w[(j : ℕ)]).forward (c j) (d j) (h j)).map
      fun A : Arc colP => (f A.1.1, f A.1.2)) = straightArcs i w a a'
  | [], _, _, _, _, _, _, _ => rfl
  | z :: w, a, a', c, d, h, hd, hc => by
    rw [List.ofFn_succ, List.map_cons, straightArcs]
    congr 1
    · cases hz : z.forward <;>
        simp [hz, Arc.directed, coordPair, hd, hc]
    · refine map_ofFn_straight f i w (a + 1) (a' + 1) (fun j => c j.succ) (fun j => d j.succ)
        (fun j => h j.succ) (fun j => ?_) fun j => ?_
      · simp [hd, Nat.add_assoc, Nat.add_comm 1]
      · simp [hc, Nat.add_assoc, Nat.add_comm 1]

/-- The pieces of a layer on coordinates. -/
theorem layerPieces_coord (f : P → ℕ × ℕ) (i : ℕ) : ∀ (l : LinkLayer n)
    (dp : Fin (l.dom Strand.reverse PEmpty.elim).length → P)
    (cp : Fin (l.cod Strand.reverse PEmpty.elim).length → P)
    (hd : ∀ j, colP (dp j) = ((l.dom Strand.reverse PEmpty.elim)[(j : ℕ)]).colour)
    (hc : ∀ j, colP (cp j) = ((l.cod Strand.reverse PEmpty.elim)[(j : ℕ)]).colour),
    (∀ j, f (dp j) = (i, (j : ℕ))) → (∀ j, f (cp j) = (i + 1, (j : ℕ))) →
    ((layerArcs l dp cp hd hc).map fun A : Arc colP => (f A.1.1, f A.1.2)) = rawLayerArcs i l ∧
      ((layerCrossing l dp cp hd hc).map fun C : Corners colP =>
        (C.1, C.2.1, C.2.2.1, f ∘ C.2.2.2.1)) = rawLayerCrossings i l
  | (_, .inl e, _), _, _, _, _, _, _ => e.elim
  | (p, .inr pc, q), dp, cp, hd, hc, hd', hc' => by
    constructor
    · simp only [layerArcs, List.map_append, rawLayerArcs]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
      · exact map_ofFn_straight f i p 0 0 _ _ _ (fun j => by simp [hd']) fun j => by simp [hc']
      · exact map_ofFn_straight f i q _ _ _ _ _ (fun j => hd' _) fun j => hc' _
      · rcases pc with x | x | ⟨x, y, over⟩
        · cases hx : x.forward <;> simp [hx, turnArcs, Arc.directed, coordPair, hd']
        · cases hx : x.forward <;> simp [hx, turnArcs, Arc.directed, coordPair, hc']
        · rfl
    · rcases pc with x | x | ⟨x, y, over⟩
      · rfl
      · rfl
      · simp only [layerCrossing, rawLayerCrossings]
        split_ifs <;> refine List.singleton_inj.2 ?_ <;>
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)) <;>
          funext j <;> fin_cases j <;> simp [*]

/-- The coordinates of the ends of an arc. -/
def arcCoord (D : LinkDiagram n) (A : Arc (pointColour D)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (markCoord D A.1.1, markCoord D A.1.2)

/-- The data of a crossing on coordinates. -/
def cornersCoord (D : LinkDiagram n) (C : Corners (pointColour D)) :
    ℕ × ℕ × Bool × (Fin 4 → ℕ × ℕ) :=
  (C.1, C.2.1, C.2.2.1, markCoord D ∘ C.2.2.2.1)

/-- **The arcs and the crossings of a diagram on coordinates.** -/
theorem pieces_coord (D : LinkDiagram n) :
    (arcs D).map (arcCoord D) = rawArcs 0 D.1 ∧
      (crossings D).map (cornersCoord D) = rawCrossings 0 D.1 := by
  have key : ∀ (ls : List (LinkLayer n)) (i : ℕ) (f : Fin ls.length → List ((ℕ × ℕ) × (ℕ × ℕ)))
      (g : Fin ls.length → List (ℕ × ℕ × Bool × (Fin 4 → ℕ × ℕ))),
      (∀ j : Fin ls.length, f j = rawLayerArcs (i + j) ls[(j : ℕ)] ∧
        g j = rawLayerCrossings (i + j) ls[(j : ℕ)]) →
      (List.finRange ls.length).flatMap f = rawArcs i ls ∧
        (List.finRange ls.length).flatMap g = rawCrossings i ls := by
    intro ls
    induction ls with
    | nil => exact fun i f g _ => ⟨rfl, rfl⟩
    | cons l ls ih =>
      intro i f g h
      obtain ⟨h₁, h₂⟩ := ih (i + 1) (fun j => f j.succ) (fun j => g j.succ) fun j => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using h j.succ
      simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
        rawArcs, rawCrossings]
      have h0 := h ⟨0, by simp⟩
      exact ⟨congrArg₂ (· ++ ·) (by simpa using h0.1) h₁,
        congrArg₂ (· ++ ·) (by simpa using h0.2) h₂⟩
  simp only [arcs, crossings, List.map_flatMap]
  exact key D.1 0 _ _ fun i => by
    have e := layerPieces_coord (markCoord D) i _ (domPoint D i) (codPoint D i)
      (pointColour_domPoint D i) (pointColour_codPoint D i) (fun _ => rfl) fun _ => rfl
    rw [Nat.zero_add]
    exact e

end FoamCat.ColouredKR
