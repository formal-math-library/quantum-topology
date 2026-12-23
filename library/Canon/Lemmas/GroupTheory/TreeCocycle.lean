/-
Homomorphisms out of groups acting on trees.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Homomorphisms from cocycles on trees

A function on the oriented edges of a tree with values in a group, inverse on opposite edges, is
the coboundary of a function on the vertices.  Hence, if a group `W` acts on the tree and a
cocycle `c : W → V → H` intertwines the values on the edges, there is a homomorphism `W →* H`
which near each vertex is conjugate to the cocycle.  This replaces the presentation of `W` as
the fundamental group of a graph of groups.

## Main results

* `SimpleGraph.IsTree.exists_potential`
* `SimpleGraph.IsTree.exists_hom_of_cocycle`
-/

namespace SimpleGraph.IsTree

variable {V W H : Type*} {T : SimpleGraph V} [Group H]

/-- A function on oriented edges, inverse on opposite edges, is a coboundary. -/
theorem exists_potential (hT : T.IsTree) (ε : V → V → H)
    (hε : ∀ {x y}, T.Adj x y → ε y x = (ε x y)⁻¹) (x₀ : V) :
    ∃ Φ : V → H, Φ x₀ = 1 ∧ ∀ {x y}, T.Adj x y → Φ y = Φ x * ε x y := by
  choose p hp using fun x => (hT.connected.preconnected x₀ x).exists_isPath
  refine ⟨fun x => ((p x).darts.map fun d => ε d.fst d.snd).prod, ?_, fun {x y} hxy => ?_⟩
  · have : p x₀ = .nil := (Walk.isPath_iff_nil.1 (hp x₀)).eq_nil
    simp [this]
  · beta_reduce
    by_cases hx : x ∈ (p y).support
    · rw [hT.isAcyclic.path_concat (hp x) (hp y) hxy hx]
      simp [Walk.darts_concat]
    · have hy := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp x) (hp y) hxy hx
      rw [hT.isAcyclic.path_concat (hp y) (hp x) hxy.symm hy]
      simp [Walk.darts_concat, hε hxy]

/-- A cocycle which intertwines a function on the edges is conjugate to a homomorphism. -/
theorem exists_hom_of_cocycle [Group W] [MulAction W V] (hT : T.IsTree)
    (hadj : ∀ (w : W) {x y : V}, T.Adj x y → T.Adj (w • x) (w • y))
    (c : W → V → H) (hc : ∀ w w' x, c (w * w') x = c w (w' • x) * c w' x)
    (ε : V → V → H) (hε : ∀ {x y}, T.Adj x y → ε y x = (ε x y)⁻¹)
    (hcε : ∀ w {x y}, T.Adj x y → c w x * ε x y = ε (w • x) (w • y) * c w y) (x₀ : V) :
    ∃ (φ : W →* H) (Φ : V → H), Φ x₀ = 1 ∧ (∀ {x y}, T.Adj x y → Φ y = Φ x * ε x y) ∧
      ∀ w x, φ w * Φ x = Φ (w • x) * c w x := by
  obtain ⟨Φ, hΦ₀, hΦ⟩ := hT.exists_potential ε hε x₀
  have key : ∀ w x, Φ (w • x₀) * c w x₀ * Φ x = Φ (w • x) * c w x := by
    intro w x
    obtain ⟨p⟩ := hT.connected.preconnected x₀ x
    suffices ∀ {a b : V} (p : T.Walk a b), Φ (w • x₀) * c w x₀ * Φ a = Φ (w • a) * c w a →
        Φ (w • x₀) * c w x₀ * Φ b = Φ (w • b) * c w b from this p (by simp [hΦ₀])
    intro a b p ha
    induction p with
    | nil => exact ha
    | cons h p ih =>
      apply ih
      rw [hΦ h, ← mul_assoc, ha, mul_assoc, hcε w h, ← mul_assoc, ← hΦ (hadj w h)]
  refine ⟨MonoidHom.mk' (fun w => Φ (w • x₀) * c w x₀) fun w w' => ?_, Φ, hΦ₀, hΦ, key⟩
  rw [hc, mul_smul, ← mul_assoc, ← key w (w' • x₀), ← mul_assoc]

end SimpleGraph.IsTree
