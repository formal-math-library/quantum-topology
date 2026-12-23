import Canon.Bridge.Proofs.GilmerMasbaum.TreeColours
import Canon.WRT.Colouring

/-!
# Colourings of binary trees

The proofs colour the leaves and the vertices of a binary tree and say when such a colouring is
admissible at level `k`. A colour at a vertex is the colour of the edge above the vertex. So these
are colourings of the edges of a graph whose vertices have degree three or one, and they are
admissible exactly if they are official colourings (`WRT.colourings`) of this graph in the `SU(2)`
theory at `r = k + 2`.

## Main results

* `isAdmissible_iff`: the two notions of an admissible colouring agree, for all trees and levels.
-/

namespace Published2.Links.FusionPath

open Canon

/-- The edges of a binary tree: one above each leaf and one above each vertex. -/
def Edge : ColourTree → Type
  | .leaf _ => Unit
  | .node _ l r => Option (Edge l ⊕ Edge r)

/-- The edge at the root of a binary tree. -/
def rootEdge : (T : ColourTree) → Edge T
  | .leaf _ => ()
  | .node _ _ _ => none

/-- The vertices of degree three of a binary tree. -/
def Vertex : ColourTree → Type
  | .leaf _ => Empty
  | .node _ l r => Option (Vertex l ⊕ Vertex r)

/-- The three edges at a vertex of a binary tree: the left and the right one below it, and the one
above it. -/
def ends : (T : ColourTree) → Vertex T → Fin 3 → Edge T
  | .node _ l r, none => ![some (.inl (rootEdge l)), some (.inr (rootEdge r)), none]
  | .node _ l _, some (.inl v) => fun i => some (.inl (ends l v i))
  | .node _ _ r, some (.inr v) => fun i => some (.inr (ends r v i))

/-- The leaves of a binary tree. -/
def Leaf : ColourTree → Type
  | .leaf _ => Unit
  | .node _ l r => Leaf l ⊕ Leaf r

/-- The edge above a leaf. -/
def leafEdge : (T : ColourTree) → Leaf T → Edge T
  | .leaf _, _ => ()
  | .node _ l _, .inl x => some (.inl (leafEdge l x))
  | .node _ _ r, .inr x => some (.inr (leafEdge r x))

/-- The colours of the edges of a coloured binary tree. -/
def edgeColour : (T : ColourTree) → Edge T → ℕ
  | .leaf s, _ => s
  | .node c _ _, none => c
  | .node _ l _, some (.inl e) => edgeColour l e
  | .node _ _ r, some (.inr e) => edgeColour r e

/-- The colour of the edge at the root is the colour at the root. -/
theorem edgeColour_rootEdge : ∀ T : ColourTree, edgeColour T (rootEdge T) = T.root
  | .leaf _ => rfl
  | .node _ _ _ => rfl

/-- A coloured binary tree is admissible at level `k` in the sense of the proofs exactly if the
colours of its edges are an official colouring of the tree at the level `2 (k + 2)`, where the root
and the leaves end at banded points with the colours of the tree. -/
theorem isAdmissible_iff (k : ℕ) (T : ColourTree) :
    T.IsAdmissible k ↔ edgeColour T ∈ WRT.colourings (2 * (k + 2)) (ends T)
      (fun x : Option (Leaf T) => x.elim (rootEdge T) (leafEdge T))
      (fun x => edgeColour T (x.elim (rootEdge T) (leafEdge T))) := by
  have hk : WRT.colourLevel (2 * (k + 2)) = k + 2 := by
    simp [WRT.colourLevel, Nat.not_odd_iff_even]
  have hodd : ¬Odd (2 * (k + 2)) := by simp
  simp only [WRT.colourings, Set.mem_ofPred_eq, hk, hodd, false_imp_iff, and_true, implies_true]
  have hv (a b c : ℕ) : TuraevViro.Admissible (k + 2) a b c ↔ TL.truncatedCG k a b c = 1 := by
    simp only [TuraevViro.Admissible, TL.truncatedCG, Nat.even_iff]
    split_ifs <;> simp <;> omega
  simp only [hv, add_le_add_iff_right]
  induction T with
  | leaf s => exact ⟨fun h => ⟨fun _ => h, fun v => v.elim⟩, fun h => h.1 ()⟩
  | node c l r hl hr =>
    refine (and_congr Iff.rfl (and_congr hl hr)).trans ?_
    constructor
    · rintro ⟨h, ⟨h₁, h₂⟩, h₃, h₄⟩
      refine ⟨?_, ?_⟩
      · rintro (_ | e | e)
        · have := (hv _ _ _).2 h
          have := this.2.2.1
          show c ≤ k
          omega
        · exact h₁ e
        · exact h₃ e
      · rintro (_ | v | v)
        · have := h
          rw [← edgeColour_rootEdge, ← edgeColour_rootEdge] at this
          exact this
        · exact h₂ v
        · exact h₄ v
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ⟨fun e => h₁ (some (.inl e)), fun v => h₂ (some (.inl v))⟩,
        fun e => h₁ (some (.inr e)), fun v => h₂ (some (.inr v))⟩
      rw [← edgeColour_rootEdge, ← edgeColour_rootEdge]
      exact h₂ none

end Published2.Links.FusionPath
