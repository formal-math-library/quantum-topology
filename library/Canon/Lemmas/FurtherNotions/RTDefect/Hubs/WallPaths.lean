/-
Paths in walls.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Pieces
import Canon.Lemmas.FurtherNotions.RTDefect.PieceCycle

/-!
# Paths in walls

A path of edges in walls that meets no points of lines stays in one wall.  In particular the two
ends of a piece of wall lie in the same wall.

## Main results

* `FurtherNotions.RTDefect.label_eq_of_areEnds`: the wall at the two ends of a piece.
* `FurtherNotions.RTDefect.exists_isWallEdge_notMem`: a piece leaves every point between its ends.
-/

open CategoryTheory DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex
  FurtherTheory.RTDefect

universe v

namespace FurtherNotions.RTDefect

section Paths

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {M : Set ℕ} {v : ℕ}

theorem _root_.DefectTQFT.RTDefect.IsWallEdge.mem_faces {u w : ℕ} (h : IsWallEdge S u w) :
    {u, w} ∈ S.faces := by
  obtain ⟨-, w, hw⟩ := h
  exact StratifiedComplex.mem_faces.2 (by rw [hw]; rfl)

/-- The vertices of a path in the walls lie on edges in walls. -/
theorem exists_isWallEdge : ∀ {l : List ℕ}, l.IsChain (IsWallEdge S) → 1 < l.length → v ∈ l →
    ∃ u, IsWallEdge S v u
  | [a, b], h, _, hv => by
    have h := (List.isChain_cons_cons.1 h).1
    obtain rfl | rfl : v = a ∨ v = b := by simpa using hv
    exacts [⟨_, h⟩, ⟨_, h.symm⟩]
  | a :: b :: c :: l, h, _, hv => by
    rw [List.isChain_cons_cons] at h
    obtain rfl | hv := List.mem_cons.1 hv
    exacts [⟨_, h.1⟩, exists_isWallEdge h.2 (by simp) hv]

/-- From a point of a piece of wall between the marks the wall runs to a mark. -/
theorem exists_isWallEdge_notMem {l : List ℕ} (hl : IsPiece S M l) (hv : v ∈ l) (hvM : v ∉ M) :
    ∃ u ∉ M, ∃ a ∈ M, IsWallEdge S u a := by
  by_contra! h
  refine hvM (hl.1.backwards_induction (· ∈ M) l (fun x y hxy hy => ?_) (fun hl' => ?_) v hv)
  · by_contra hx
    exact h x hx y hy hxy
  · have := List.length_pos_of_ne_nil hl'
    exact List.getLast_eq_getElem hl' ▸ (hl.2.2 _ _).2 (.inr (by omega))

variable {x y : ℕ × ℕ}

/-- A piece of wall, read from its other end. -/
theorem AreEnds.symm (h : AreEnds S M x y) : AreEnds S M y x := by
  obtain ⟨l, hl, hx, hy⟩ := h
  exact ⟨l.reverse, isPiece_reverse hl, hy, by rwa [List.reverse_reverse]⟩

/-- Between marks at all vertices the pieces of walls are the edges. -/
theorem AreEnds.eq_swap (h : AreEnds S M x y) (hM : S.vertices ⊆ M) : y = x.swap ∧ x.1 ≠ x.2 := by
  obtain ⟨l, hl, ⟨t, rfl⟩, hy⟩ := h
  have hx := (List.isChain_cons_cons.1 hl.1).1
  cases t with
  | nil =>
    obtain ⟨s, hs⟩ := hy
    obtain ⟨h₁, h₂, -⟩ : y.1 = x.2 ∧ y.2 = x.1 ∧ s = [] := by simpa using hs
    exact ⟨Prod.ext h₁ h₂, hx.1⟩
  | cons c t =>
    have h := (hl.2.2 1 (by simp)).1 (hM (mem_vertices_of_mem hx.mem_faces (by simp)))
    simp at h

end Paths

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (HigherLabel P E) 1}
  (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
include hS

/-- A path in the walls that meets no points of lines stays in one wall. -/
theorem label_of_isChain : ∀ (l : List ℕ) {a b q u : ℕ}, (a :: b :: l).IsChain (IsWallEdge S) →
    (∀ v ∈ (b :: l).dropLast, ∀ x, S.label {v} ≠ some ⟨1, x⟩) → [u, q] <:+ a :: b :: l →
    S.label {a, b} = S.label {u, q}
  | [], a, b, q, u, _, _, hq => by
    obtain ⟨rfl, rfl⟩ : u = a ∧ q = b := by simpa using hq.eq_of_length rfl
    rfl
  | c :: l, a, b, q, u, hl, hm, hq => by
    rw [List.isChain_cons_cons] at hl
    obtain ⟨w, hw⟩ := (label_of_isWallEdge hS hl.1.symm).resolve_right fun ⟨x, hx⟩ =>
      hm b (by simp) x hx
    obtain ⟨_, _, -, -, h⟩ := exists_wallEdges hS hw
    rw [Finset.pair_comm, (h a hl.1.symm).1, ← (h c (List.isChain_cons_cons.1 hl.2).1).1]
    exact label_of_isChain l hl.2 (fun v hv => hm v (List.mem_cons_of_mem b hv))
      ((List.suffix_cons_iff.1 hq).resolve_left fun h => by simp at h)

/-- The two ends of a piece lie in the same wall. -/
theorem label_eq_of_areEnds {M : Set ℕ} (hM : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ M)
    {x y : ℕ × ℕ} (h : AreEnds S M x y) : S.label {x.1, x.2} = S.label {y.1, y.2} := by
  obtain ⟨l, hl, ⟨t, rfl⟩, hy⟩ := h
  rw [Finset.pair_comm y.1]
  exact label_of_isChain hS t hl.1 (fun v hv x hx => notMem_of_isPiece hl hv (hM v x hx))
    (by simpa using List.reverse_suffix.2 hy)

end FurtherNotions.RTDefect
