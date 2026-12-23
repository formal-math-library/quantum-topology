import Canon.DefectTQFT.TrivialRT.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Expansion
import Canon.Lemmas.FurtherTheory.PointDefects.Balls

/-!
# The cells of a ball around a point

The lines and surfaces of a ball are the cones on the points and arcs of its boundary.

## Main definitions

* `FurtherTheory.ballLine`, `FurtherTheory.ballSurface`: the cones on points and arcs.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

namespace FurtherTheory

section Labels

variable {n : ℕ} {L : Fin (n + 1) → Type u} {M : StratifiedComplex L 1} {a : ℕ} {x : L 0} {ε : ℤˣ}
  {y : Σ i, L i} {s : Finset ℕ}

theorem notMem_of_label (ha : a ∉ M.vertices) (hs : M.label s = some y) : a ∉ s := fun h =>
  ha (mem_vertices_of_mem (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hs⟩)) h)

theorem label_ballComplex_insert (ha : a ∉ M.vertices) (hs : M.label s = some y) :
    (ballComplex M a x ε).label (insert a s) = some y := by
  have has := notMem_of_label ha hs
  rw [label_ballComplex, erase_insert has, if_neg fun h => ?_, hs]
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hs⟩))
  exact has (mem_singleton.1 (h ▸ mem_insert_of_mem hv) ▸ hv)

theorem label_erase_ballComplex (hs : (ballComplex M a x ε).label s = some y)
    (hc : s.card = y.1 + 1) (h2 : 2 ≤ s.card) : a ∈ s ∧ M.label (s.erase a) = some y := by
  rw [label_ballComplex, if_neg fun h => by rw [h, card_singleton] at h2; omega] at hs
  refine ⟨by_contra fun h => ?_, hs⟩
  have := M.card_le hs
  rw [erase_eq_of_notMem h] at this
  omega

end Labels

variable {k : Type u} [Field k] {P : Type (u + 1)}
  {M : StratifiedComplex (trivialRTLabels k P) 1} {a : ℕ} (x : trivialRTLabels k P 0) (ε : ℤˣ)
  (ha : a ∉ M.vertices)

/-- The lines of a ball are the cones on the points of its boundary. -/
def ballLine : LineCell M ≃ LineCell (ballComplex M a x ε) where
  toFun p := ⟨(insert a p.cell, p.label), label_ballComplex_insert ha p.label_eq, by
    have := p.card_eq
    rw [card_insert_of_notMem (notMem_of_label ha p.label_eq)]
    omega⟩
  invFun e :=
    have h := label_erase_ballComplex e.label_eq e.card_eq e.card_eq.ge
    ⟨(e.cell.erase a, e.label), h.2, by
      have := e.card_eq
      rw [card_erase_of_mem h.1]
      omega⟩
  left_inv p := LineCell.ext_cell (erase_insert (notMem_of_label ha p.label_eq))
  right_inv e := LineCell.ext_cell
    (insert_erase (label_erase_ballComplex e.label_eq e.card_eq e.card_eq.ge).1)

/-- The triangles of surfaces of a ball are the cones on the edges of arcs of its boundary. -/
def ballSurface : SurfaceCell M ≃ SurfaceCell (ballComplex M a x ε) where
  toFun t := ⟨(insert a t.cell, t.label), label_ballComplex_insert ha t.label_eq, by
    have := t.card_eq
    rw [card_insert_of_notMem (notMem_of_label ha t.label_eq)]
    omega⟩
  invFun t :=
    have h := label_erase_ballComplex t.label_eq t.card_eq ((Nat.le_succ 2).trans t.card_eq.ge)
    ⟨(t.cell.erase a, t.label), h.2, by
      have := t.card_eq
      rw [card_erase_of_mem h.1]
      omega⟩
  left_inv t := SurfaceCell.ext_cell (erase_insert (notMem_of_label ha t.label_eq))
  right_inv t := SurfaceCell.ext_cell (insert_erase
    (label_erase_ballComplex t.label_eq t.card_eq ((Nat.le_succ 2).trans t.card_eq.ge)).1)

end FurtherTheory
