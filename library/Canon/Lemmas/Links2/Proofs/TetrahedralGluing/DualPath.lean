/-
Paths of glued tetrahedra in the proofs and walks in the face pairing graph.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.DualPath
import Canon.Published2.GluingComponents
import Canon.Published2.Multigraph.Walk

/-!
# Paths of glued tetrahedra

A path of the proofs steps from a tetrahedron to one that is glued to it.  It is a walk, of the same
length, in the official face pairing graph of the gluing.

## Main results

* `Published2.Links.TetrahedralGluing.dualPath_iff`: paths are walks in the face pairing graph.
-/

open Published2.Multigraph Published2.GluingComponents

namespace Published2.Links.TetrahedralGluing

/-- A walk that is not constant is a first edge followed by a walk. -/
theorem hasWalk_succ_iff {α β : Type*} {G : Graph α β} {n : ℕ} {x y : α} :
    HasWalk G (n + 1) x y ↔ ∃ e z, G.IsLink e x z ∧ HasWalk G n z y := by
  constructor
  · rintro ⟨v, e, rfl, rfl, -, h⟩
    exact ⟨e 0, v 1, h 0, v ∘ Fin.succ, e ∘ Fin.succ, rfl, rfl, (h 0).right_mem, fun i => h i.succ⟩
  · rintro ⟨e, z, he, v, f, rfl, rfl, -, h⟩
    refine ⟨Fin.cons x v, Fin.cons e f, rfl, rfl, he.left_mem, Fin.cases he fun i => ?_⟩
    exact h i

variable {σ : Type} {K : TetrahedralGluing σ}

/-- Two tetrahedra are linked in the face pairing graph when a face of the first is glued to the
second. -/
theorem exists_isLink_iff {s t : σ} :
    (∃ e, (facePairingGraph K).IsLink e s t) ↔ ∃ a, (K.partner (s, a)).1 = t := by
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, h⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
    · exact ⟨f.2, rfl⟩
    · exact ⟨(K.partner f).2, congrArg Prod.fst (K.partner_partner f)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨(s, a), rfl⟩, rfl⟩

/-- **Paths of glued tetrahedra** in the proofs are walks in the official face pairing graph. -/
theorem dualPath_iff {n : ℕ} {s t : σ} :
    K.DualPath n s t ↔ HasWalk (facePairingGraph K) n s t := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun h => ⟨fun _ => s, Fin.elim0, rfl, h, trivial, fun i => i.elim0⟩, ?_⟩
    rintro ⟨v, e, rfl, rfl, -, -⟩
    rfl
  | succ n ih =>
    rw [hasWalk_succ_iff, exists_comm]
    simp only [exists_and_right, exists_isLink_iff]
    simp [TetrahedralGluing.DualPath, ih]

end Published2.Links.TetrahedralGluing
