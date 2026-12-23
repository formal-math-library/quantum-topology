/-
Labels on the parallels below and above a cabled layer.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledLayerMoves
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CodeLines
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.WordLabels
import Canon.Lemmas.FoamCategories.Kirby.SegmentEnds

/-!
# Labels on the parallels of a layer

The parallels of the strands below and above a layer are labelled strand by strand.  The arcs of a
code beside a layer are labels of its cable, and a straight labelling of the cable gives both ends
of a segment the same labels.

## Main definitions

* `FoamCat.layerBlock`: the cable of a layer, as a word.
* `FoamCat.LayerRuns`: labels that run along the strands of a layer.

## Main results

* `FoamCat.LayerReads.labels`: arcs of a code as labels.
* `FoamCat.Labels.layerRuns`: straight labels run along the strands.
* `FoamCat.LayerRuns.segment`: the labels at the two ends of a segment.
-/

open Canon (LinkDiagram)
open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {β : Type*}

/-- The cable of a layer, as a word. -/
def layerBlock (μ : Option (Fin r) → ℕ) (l : TangleLayer r) : List PlanarPiece :=
  (cabledPiece μ l.2.1).map (PlanarPiece.move (cabledWidth μ l.1))

variable {μ : Option (Fin r) → ℕ} {l : TangleLayer r}

/-- A grid consists of crossings. -/
theorem eq_cross_of_mem_grid {o : Bool} {B : ℕ} : ∀ {A : ℕ} {p : PlanarPiece}, p ∈ grid o A B →
    ∃ i, p = .cross i o
  | A + 1, p, h => by
    have hrow : ∀ B, ∀ p ∈ crossingRow o B, ∃ i, p = .cross i o := fun B => by
      induction B with
      | zero => simp [crossingRow]
      | succ B ih =>
        simp only [crossingRow, List.mem_cons, List.mem_map]
        rintro p (rfl | ⟨q, hq, rfl⟩)
        · exact ⟨0, rfl⟩
        · obtain ⟨i, rfl⟩ := ih q hq
          exact ⟨_, rfl⟩
    simp only [grid, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | h
    · obtain ⟨i, rfl⟩ := eq_cross_of_mem_grid hq
      exact ⟨_, rfl⟩
    · exact hrow B p h

/-- The cable of a layer has no cups or no caps. -/
theorem layerBlock_turns (μ : Option (Fin r) → ℕ) (l : TangleLayer r) :
    (∀ p ∈ layerBlock μ l, ∀ i, p ≠ .cup i) ∨ ∀ p ∈ layerBlock μ l, ∀ i, p ≠ .cap i := by
  obtain ⟨p, f | y | y | ⟨y₁, y₂, o⟩, q⟩ := l
  · exact f.elim
  · left
    simp [layerBlock, cabledPiece, nestedCaps_eq]
  · right
    simp [layerBlock, cabledPiece, nestedCups_eq]
  · left
    simp only [layerBlock, cabledPiece, List.mem_map]
    rintro _ ⟨g, hg, rfl⟩ i
    obtain ⟨j, rfl⟩ := eq_cross_of_mem_grid hg
    simp

/-- The labels left of a piece. -/
theorem length_flatten_eq {P : List (List β)} {p : List (TangleStrand r)}
    (h : P.map List.length = p.map fun y => μ y.1) : P.flatten.length = cabledWidth μ p := by
  rw [List.length_flatten, h, cabledWidth]

/-- **The arcs of a code beside a layer** are labels of its cable. -/
theorem LayerReads.labels {D : LinkDiagram} {bot top : List (List (CodeArc D))}
    {x : ℕ → ℕ → Option (Fin D.numCrossings)} {slot : Fin D.numCrossings → Fin 4}
    (h : LayerReads D l bot top x slot)
    (hbot : bot.map List.length =
      (l.dom TangleStrand.reverse PEmpty.elim).map fun y => μ y.1)
    (htop : top.map List.length =
      (l.cod TangleStrand.reverse PEmpty.elim).map fun y => μ y.1)
    {cr : ℕ → Bool → (Fin 4 → CodeArc D) → Prop}
    (hcr : ∀ p y₁ y₂ o q, l = (p, .inr (.inr (.inr (y₁, y₂, o))), q) → ∀ a < μ y₁.1, ∀ b < μ y₂.1,
      ∀ c e, x a b = some c → IsCornered D c (slot c) o e →
        cr ((μ y₁.1 - 1 - a) * μ y₂.1 + b) o e) :
    Labels cr (layerBlock μ l) bot.flatten top.flatten := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | y | y | ⟨y₁, y₂, o⟩
  · exact f.elim
  · obtain ⟨X, rfl, rfl⟩ := h
    simp only [Layer.dom, Piece.dom, List.map_append, List.append_assoc] at hbot
    obtain ⟨hP, hX⟩ := List.append_inj hbot (by simpa using hP)
    have hX : X.length = μ y.1 := by simp at hX; exact hX.2.1
    have h := labels_nestedCaps cr X P.flatten Q.flatten
    rw [length_flatten_eq hP, hX] at h
    simpa [layerBlock, cabledPiece] using h
  · obtain ⟨X, rfl, rfl⟩ := h
    simp only [Layer.cod, Piece.cod, List.map_append, List.append_assoc] at htop
    obtain ⟨hP, hX⟩ := List.append_inj htop (by simpa using hP)
    have hX : X.length = μ y.1 := by simp at hX; exact hX.1
    have h := labels_nestedCups cr X P.flatten Q.flatten
    rw [length_flatten_eq hP, hX] at h
    simpa [layerBlock, cabledPiece] using h
  · obtain ⟨A, B, ξ, η, rfl, rfl, h⟩ := h
    simp only [Layer.dom, Piece.dom, List.map_append, List.append_assoc] at hbot
    obtain ⟨hP, hX⟩ := List.append_inj hbot (by simpa using hP)
    obtain ⟨rfl, rfl⟩ : A = μ y₁.1 ∧ B = μ y₂.1 := by simp at hX; exact ⟨hX.1, hX.2.1⟩
    have h := labels_grid o (μ y₂.1) Q.flatten (μ y₁.1) cr ξ η P.flatten fun a ha b hb => by
      obtain ⟨c, hc, he⟩ := h a ha b hb
      exact hcr p y₁ y₂ o q rfl a ha b hb c _ hc he
    rw [length_flatten_eq hP] at h
    simpa [layerBlock, cabledPiece] using h

/-- **Labels that run along the strands of a layer**: `bot` and `top` list, strand by strand, those
of the parallels below and above it. -/
def LayerRuns (l : TangleLayer r) (bot top : List (List β)) : Prop :=
  ∃ P Q : List (List β), P.length = l.1.length ∧ Q.length = l.2.2.length ∧
    match l.2.1 with
    | .inl f => f.elim
    | .inr (.inl _) => ∃ X, bot = P ++ [X.reverse, X] ++ Q ∧ top = P ++ Q
    | .inr (.inr (.inl _)) => ∃ X, bot = P ++ Q ∧ top = P ++ [X, X.reverse] ++ Q
    | .inr (.inr (.inr _)) => ∃ X Y, bot = P ++ [X, Y] ++ Q ∧ top = P ++ [Y, X] ++ Q

/-- Two lists of lists of the same lengths with the same entries. -/
theorem eq_of_flatten_eq {X Y : List (List β)} (h : X.flatten = Y.flatten)
    (h' : X.map List.length = Y.map List.length) : X = Y :=
  List.eq_iff_flatten_eq.2 ⟨h, h'⟩

/-- **Straight labels of a cabled layer** run along its strands. -/
theorem Labels.layerRuns {bot top : List (List β)}
    (h : Labels IsStraight (layerBlock μ l) bot.flatten top.flatten)
    (hbot : bot.map List.length =
      (l.dom TangleStrand.reverse PEmpty.elim).map fun y => μ y.1)
    (htop : top.map List.length =
      (l.cod TangleStrand.reverse PEmpty.elim).map fun y => μ y.1) :
    LayerRuns l bot top := by
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | y | y | ⟨y₁, y₂, o⟩
  · exact f.elim
  · simp only [Layer.dom, Piece.dom, List.map_append, List.append_assoc] at hbot
    obtain ⟨P, R, rfl, hP, hR⟩ := List.map_eq_append_iff.1 hbot
    obtain ⟨E, Q, rfl, hE, hQ⟩ := List.map_eq_append_iff.1 hR
    obtain ⟨E₁, E₂, rfl⟩ : ∃ E₁ E₂, E = [E₁, E₂] := by
      simpa [List.length_eq_two] using congrArg List.length hE
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hE
    have h' : Labels IsStraight ((nestedCaps (μ y.1)).map (PlanarPiece.move P.flatten.length))
        (P.flatten ++ ((E₁ ++ E₂) ++ Q.flatten)) top.flatten := by
      rw [length_flatten_eq hP]
      simpa [layerBlock, cabledPiece] using h
    obtain ⟨Z, hZ, hE', hT⟩ := Labels.exists_of_nestedCaps
      (by simp [hE, TangleStrand.reverse]; omega) h'
    obtain ⟨rfl, rfl⟩ := List.append_inj' hE' (by simp [hE, hZ])
    refine ⟨P, Q, by simpa using congrArg List.length hP, by simpa using congrArg List.length hQ,
      E₂, by simp, eq_of_flatten_eq (by simp [hT]) ?_⟩
    simpa [Layer.cod, Piece.cod, hP, hQ] using htop
  · simp only [Layer.dom, Piece.dom, List.map_append, List.append_assoc] at hbot
    obtain ⟨P, R, rfl, hP, hR⟩ := List.map_eq_append_iff.1 hbot
    obtain ⟨E, Q, rfl, hE, hQ⟩ := List.map_eq_append_iff.1 hR
    obtain rfl : E = [] := by simpa using hE
    have h' : Labels IsStraight ((nestedCups (μ y.1)).map (PlanarPiece.move P.flatten.length))
        (P.flatten ++ Q.flatten) top.flatten := by
      rw [length_flatten_eq hP]
      simpa [layerBlock, cabledPiece] using h
    obtain ⟨Z, hZ, hT⟩ := Labels.exists_of_nestedCups h'
    refine ⟨P, Q, by simpa using congrArg List.length hP, by simpa using congrArg List.length hQ,
      Z, by simp, eq_of_flatten_eq (by simp [hT]) ?_⟩
    simpa [Layer.cod, Piece.cod, hP, hQ, hZ, TangleStrand.reverse] using htop
  · simp only [Layer.dom, Piece.dom, List.map_append, List.append_assoc] at hbot
    obtain ⟨P, R, rfl, hP, hR⟩ := List.map_eq_append_iff.1 hbot
    obtain ⟨E, Q, rfl, hE, hQ⟩ := List.map_eq_append_iff.1 hR
    obtain ⟨E₁, E₂, rfl⟩ : ∃ E₁ E₂, E = [E₁, E₂] := by
      simpa [List.length_eq_two] using congrArg List.length hE
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hE
    have h' : Labels IsStraight ((grid o E₁.length E₂.length).map
        (PlanarPiece.move P.flatten.length)) (P.flatten ++ (E₁ ++ (E₂ ++ Q.flatten)))
        top.flatten := by
      rw [length_flatten_eq hP, hE.1, hE.2]
      simpa [layerBlock, cabledPiece] using h
    have hT := Labels.eq_of_grid h'
    refine ⟨P, Q, by simpa using congrArg List.length hP, by simpa using congrArg List.length hQ,
      E₁, E₂, by simp, eq_of_flatten_eq (by simp [hT]) ?_⟩
    simpa [Layer.cod, Piece.cod, hP, hQ, hE] using htop

/-- **The labels at the two ends of a segment**, read along it. -/
theorem LayerRuns.segment {bot top : List (List β)} (h : LayerRuns l bot top) {j t : ℕ}
    {σ : Segment r} (hσ : (layerSegments l j)[t]? = some σ) :
    (if σ.tail.1 = j then bot[σ.tail.2]? else (top[σ.tail.2]?).map List.reverse) =
      if σ.head.1 = j then (bot[σ.head.2]?).map List.reverse else top[σ.head.2]? := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  obtain ⟨pw, g, qw⟩ := l
  simp only at hP hQ h
  have key : ∀ (z : TangleStrand r) (A B : ℕ × ℕ), σ = Segment.ofUpward z A B →
      (if A.1 = j then bot[A.2]? else (top[A.2]?).map List.reverse) =
        (if B.1 = j then (bot[B.2]?).map List.reverse else top[B.2]?) →
      (if σ.tail.1 = j then bot[σ.tail.2]? else (top[σ.tail.2]?).map List.reverse) =
        if σ.head.1 = j then (bot[σ.head.2]?).map List.reverse else top[σ.head.2]? := by
    rintro ⟨c, _ | _⟩ A B rfl h
    · have h' := congrArg (Option.map List.reverse) h
      simp only [Segment.ofUpward, Segment.tail, Segment.head, Bool.false_eq_true, if_false]
      split_ifs at h' ⊢ <;> simpa [Function.comp_def, eq_comm] using h'
    · simpa [Segment.ofUpward] using h
  obtain ⟨E, F, hE, hF, rfl, rfl⟩ : ∃ E F : List (List β),
      E.length = (g.dom TangleStrand.reverse PEmpty.elim).length ∧
      F.length = (g.cod TangleStrand.reverse PEmpty.elim).length ∧
      bot = P ++ E ++ Q ∧ top = P ++ F ++ Q := by
    rcases g with f | x | x | ⟨x, y, o⟩
    · exact f.elim
    · obtain ⟨X, rfl, rfl⟩ := h
      exact ⟨[X.reverse, X], [], rfl, rfl, rfl, by simp⟩
    · obtain ⟨X, rfl, rfl⟩ := h
      exact ⟨[], [X, X.reverse], rfl, rfl, by simp, rfl⟩
    · obtain ⟨X, Y, rfl, rfl⟩ := h
      exact ⟨[X, Y], [Y, X], rfl, rfl, rfl, rfl⟩
  simp only [layerSegments, ← hP] at hσ
  rcases getElem?_three hσ with ⟨h₁, h₂⟩ | ⟨h₁, h₁', h₂⟩ | ⟨-, -, h₂⟩
  · obtain ⟨z, hz, h⟩ : ∃ z, pw[t]? = some z ∧ Segment.ofUpward z (j, t) (j + 1, t) = σ := by
      simpa [List.getElem?_mapIdx] using h₂
    have ht : t < P.length := hP ▸ (List.getElem?_eq_some_iff.1 hz).1
    exact key z _ _ h.symm (by simp [List.getElem?_append_left, ht])
  · rcases g with f | x | x | ⟨x, y, o⟩
    · exact f.elim
    all_goals simp only [List.length_mapIdx, List.length_cons, List.length_nil, ← hP] at h₁ h₁' h₂
    · obtain ⟨X, hX, hX'⟩ := h
      obtain rfl : t = P.length := by omega
      refine key x (j, P.length + 1) (j, P.length) (by simpa [eq_comm] using h₂) ?_
      simp [hX]
    · obtain ⟨X, hX, hX'⟩ := h
      obtain rfl : t = P.length := by omega
      refine key x (j + 1, P.length + 1) (j + 1, P.length) (by simpa [eq_comm] using h₂) ?_
      simp [hX']
    · obtain ⟨X, Y, hX, hX'⟩ := h
      rcases (show t = P.length ∨ t = P.length + 1 by omega) with rfl | rfl
      · refine key x (j, P.length) (j + 1, P.length + 1) (by simpa [eq_comm] using h₂) ?_
        simp [hX, hX']
      · refine key y (j, P.length + 1) (j + 1, P.length) (by simpa [eq_comm] using h₂) ?_
        simp [hX, hX']
  · rw [List.getElem?_mapIdx, Option.map_eq_some_iff] at h₂
    obtain ⟨z, -, h⟩ := h₂
    refine key z _ _ h.symm ?_
    simp only [← hE, ← hF, if_true, Nat.succ_ne_self, if_false, ← List.length_append]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp

end FoamCat
