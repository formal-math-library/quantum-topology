/-
Strands which pass the nodes of pictures of seams, and crossings turned upside down.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Words

/-!
# Strands which pass nodes

A strand which is free from a node may pass it, and a crossing may be turned upside down.

## Main definitions

* `FoamCat.SpaceFoam.pass`: a strand passes other strands.
* `FoamCat.SpaceFoam.IsFree`: a strand is free from a node.

## Main results

* `FoamCat.SpaceFoam.equivalent_pass`: a free strand passes a node.
* `FoamCat.SpaceFoam.equivalent_upsideDown`, `FoamCat.SpaceFoam.equivalent_upsideDown'`: a crossing
  turned upside down in one and in the other direction.
-/

namespace FoamCat.SpaceFoam

attribute [local simp] Node.dom Node.cod

variable {O : Finset ℕ} {c k l : ℕ}

/-- The strand `c` passes the strands `w` from left to right. -/
def pass (c : ℕ) : List ℕ → List Layer
  | [] => []
  | k :: w => ([], .cross c k, w) :: beside [k] (pass c w) []

theorem isPath_pass (c : ℕ) (w : List ℕ) : IsPath (c :: w) (pass c w) (w ++ [c]) := by
  induction w with
  | nil => rfl
  | cons k w ih => exact ⟨rfl, by simpa using ih.beside [k] []⟩

/-- The strand `c` is free from the node `g`: an open cut lies between them, or `g` is a dot on a
facet which `c` does not bound. -/
def IsFree (O : Finset ℕ) (c : ℕ) : Node → Prop
  | .dot b a _ => c < b ∨ b + a < c
  | g => ∃ m ∈ O, (c < m ∧ ∀ k ∈ g.dom ++ g.cod, m < k) ∨ m < c ∧ ∀ k ∈ g.dom ++ g.cod, k < m

/-- **A free strand passes a node.** -/
theorem equivalent_pass {g : Node} (h : IsFree O c g) (hg : ∀ k, g ≠ .cross k k) :
    Equivalent O (c :: g.dom) (g.cod ++ [c]) (([c], g, []) :: pass c g.cod)
      (pass c g.dom ++ [([], g, [c])]) := by
  cases g with
  | cup k =>
    obtain ⟨m, hm, h⟩ := h
    simp only [Node.dom, Node.cod, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      or_self, forall_eq] at h
    have hck : k ≠ c := by omega
    have h₁ := Equivalent.of_move_between (x := [c]) (y := [k, k, c]) (Move.turnCup (O := O) [] [] hck)
      [] [([k], .cross c k, [])] (by simp) (by simp)
    have h₂ := Equivalent.of_move_between (x := [c]) (y := [k, k, c])
      (Move.bigon (O := O) [k] [] (k := k) (l := c) hm ⟨by simp; omega, by simp; omega, by simp; omega⟩)
      [([], .cup k, [c])] [] (by simp) (by simp)
    simpa [pass] using h₁.symm.trans h₂
  | cap k =>
    obtain ⟨m, hm, h⟩ := h
    simp only [Node.dom, Node.cod, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
      or_self, forall_eq] at h
    have hck : k ≠ c := by omega
    have hm' : m ∈ openAt O [k] := Finset.mem_symmDiff.2 (.inl ⟨hm, by simp; omega⟩)
    have h₁ := Equivalent.of_move_between (x := [c, k, k]) (y := [c]) (Move.turnCap (O := O) [] [] hck)
      [([], .cross c k, [k])] [] (by simp) (by simp)
    have h₂ := Equivalent.of_move_between (x := [c, k, k]) (y := [c])
      (Move.bigon (O := O) [] [k] (k := c) (l := k) hm' ⟨by simp; omega, by simp; omega, by simp; omega⟩)
      [] [([c], .cap k, [])] (by simp) (by simp)
    simpa [pass] using h₂.symm.trans h₁
  | cross k l =>
    obtain ⟨m, hm, h⟩ := h
    have hk : c < m ∧ m < k ∨ m < c ∧ k < m :=
      h.imp (fun h => ⟨h.1, h.2 k (by simp)⟩) fun h => ⟨h.1, h.2 k (by simp)⟩
    have hl : c < m ∧ m < l ∨ m < c ∧ l < m :=
      h.imp (fun h => ⟨h.1, h.2 l (by simp)⟩) fun h => ⟨h.1, h.2 l (by simp)⟩
    have hkl : k ≠ l := fun e => hg k (by rw [e])
    have h₁ := Equivalent.of_move (x := [c, k, l]) (y := [l, k, c])
      (Move.triple (O := O) [] [] (i := c) (j := k) (k := l) (m := m) (by simp [hkl]; omega) hm
        ⟨by simp; omega, by simp; omega, by simp; omega⟩) (by simp) (by simp)
    simpa [pass] using h₁.symm
  | dot b a j =>
    simpa [pass] using Equivalent.of_move (x := [c]) (y := [c]) (Move.slideDot (O := O) [] [] j h)
      (by simp) (by simp)

/-- A crossing turned upside down, its left strand below being led up on the right. -/
theorem equivalent_upsideDown (h : k ≠ l) : Equivalent O [k, l] [l, k]
    [([], .cup l, [k, l]), ([l], .cup k, [l, k, l]), ([l, k], .cross k l, [k, l]),
      ([l, k, l], .cap k, [l]), ([l, k], .cap l, [])] [([], .cross k l, [])] := by
  have h₁ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k]) (.turnCup [l] [k, l] h)
    [([], .cup l, [k, l])] [([l, k, l], .cap k, [l]), ([l, k], .cap l, [])] (by simp) (by simp)
  have h₂ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k])
    (.exchange [l] [] [l] (.cross l k) (.cap k)) [([], .cup l, [k, l]), ([l, l], .cup k, [k, l])]
    [([l, k], .cap l, [])] (by simp) (by simp)
  have h₃ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k])
    (.zigzagLeft [l, l] [l] k) [([], .cup l, [k, l])] [([l], .cross l k, [l]), ([l, k], .cap l, [])]
    (by simp) (by simp)
  have h₄ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k]) (.turnCap [l] [] h.symm)
    [([], .cup l, [k, l])] [] (by simp) (by simp)
  have h₅ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k])
    (.exchange [] [] [] (.cup l) (.cross k l)) [] [([l], .cap l, [k])] (by simp) (by simp)
  have h₆ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k]) (.zigzagLeft [] [k] l)
    [([], .cross k l, [])] [] (by simp) (by simp)
  simp only [Node.dom, Node.cod, List.nil_append, List.cons_append,
    List.append_nil] at h₁ h₂ h₃ h₄ h₅ h₆
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

/-- A crossing turned upside down, its right strand below being led up on the left. -/
theorem equivalent_upsideDown' (h : k ≠ l) : Equivalent O [k, l] [l, k]
    [([k, l], .cup k, []), ([k, l, k], .cup l, [k]), ([k, l], .cross k l, [l, k]),
      ([k], .cap l, [k, l, k]), ([], .cap k, [l, k])] [([], .cross k l, [])] := by
  have h₁ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k])
    (.turnCup [k, l] [k] h.symm) [([k, l], .cup k, [])]
    [([k], .cap l, [k, l, k]), ([], .cap k, [l, k])] (by simp) (by simp)
  have h₂ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k])
    (.exchange [k] [] [k] (.cap l) (.cross l k)) [([k, l], .cup k, []), ([k, l], .cup l, [k, k])]
    [([], .cap k, [l, k])] (by simp) (by simp)
  have h₃ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k])
    (.zigzagRight [k] [k, k] l) [([k, l], .cup k, [])]
    [([k], .cross l k, [k]), ([], .cap k, [l, k])] (by simp) (by simp)
  have h₄ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k]) (.turnCap [] [k] h)
    [([k, l], .cup k, [])] [] (by simp) (by simp)
  have h₅ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k])
    (.exchange [] [] [] (.cross k l) (.cup k)) [] [([l], .cap k, [k])] (by simp) (by simp)
  have h₆ := Equivalent.of_move_between (O := O) (x := [k, l]) (y := [l, k]) (.zigzagRight [l] [] k)
    [([], .cross k l, [])] [] (by simp) (by simp)
  simp only [Node.dom, Node.cod, List.nil_append, List.cons_append,
    List.append_nil] at h₁ h₂ h₃ h₄ h₅ h₆
  exact h₁.symm.trans (h₂.symm.trans (h₃.trans (h₄.symm.trans (h₅.symm.trans h₆))))

end FoamCat.SpaceFoam
