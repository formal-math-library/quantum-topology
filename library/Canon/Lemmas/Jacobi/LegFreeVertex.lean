/-
A closed Jacobi diagram with few legs has a trivalent vertex none of whose edges ends in a leg.
-/
import Canon.Jacobi.Primitive

/-!
# A trivalent vertex without legs

A closed diagram of degree `n` has `2 n` vertices, trivalent and univalent.  If it has fewer than
`n` legs, it has more trivalent vertices than legs; as a leg is the end of one edge only, the
trivalent vertices cannot all have an edge that ends in a leg.

## Main result

* `Jacobi.TangleDiagram.exists_forall_pair_inl`: a closed diagram of degree `n ≥ 1` with at most
  `n - 1` legs has a trivalent vertex whose three edges all end in trivalent vertices.
-/

namespace Jacobi.TangleDiagram

/-- A closed diagram of degree `n ≥ 1` with at most `n - 1` legs has a trivalent vertex none of
whose three edges ends in a leg. -/
theorem exists_forall_pair_inl (D : TangleDiagram Unit) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : D.degree = n) (hlegs : D.numLegs () ≤ n - 1) :
    ∃ v : D.V, ∀ i : Fin 3, ∃ x : D.V × Fin 3, D.graph.pair (Sum.inl (v, i)) = Sum.inl x := by
  have hL : Fintype.card D.L = (D.legs ()).length := by
    rw [← List.toFinset_card_of_nodup (D.legs_nodup ()), ← Finset.card_univ]
    congr 1
    ext l
    obtain ⟨s, hs⟩ := D.legs_cover l
    simpa using hs
  have hcard : Fintype.card D.L < Fintype.card D.V := by
    unfold degree at hdeg
    unfold numLegs at hlegs
    omega
  by_contra hcon
  push Not at hcon
  choose i hi using hcon
  have hleg : ∀ v, ∃ l, D.graph.pair (Sum.inl (v, i v)) = Sum.inr l := by
    intro v
    rcases h : D.graph.pair (Sum.inl (v, i v)) with x | l
    · exact absurd h (hi v x)
    · exact ⟨l, rfl⟩
  choose g hg using hleg
  have hinj : Function.Injective g := by
    intro v w hvw
    have h1 := hg v
    rw [hvw, ← hg w] at h1
    exact (Prod.mk.inj (Sum.inl.inj (D.graph.pair_injective h1))).1
  exact absurd (Fintype.card_le_of_injective g hinj) (not_le.mpr hcard)

end Jacobi.TangleDiagram
