/-
Scalars on the oriented edges of a tree come from a potential on its vertices.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Potentials for scalars on the edges of a tree

* `SimpleGraph.IsTree.exists_potential`: scalars `r` on the oriented edges of a tree, inverse to
  each other on opposite orientations, are the ratios of a nowhere-zero function on the vertices.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {K : Type*} [CommGroupWithZero K]

/-- On a tree, scalars `r` on the oriented edges with `r i j * r j i = 1` are `μ j / μ i` for a
nowhere-zero `μ`. -/
theorem IsTree.exists_potential (hG : G.IsTree) (r : V → V → K)
    (hr : ∀ i j, G.Adj i j → r i j * r j i = 1) :
    ∃ μ : V → K, (∀ i, μ i ≠ 0) ∧ ∀ i j, G.Adj i j → r i j = μ j / μ i := by
  obtain ⟨c⟩ := hG.connected.nonempty
  have hr0 : ∀ i j, G.Adj i j → r i j ≠ 0 := fun i j h => left_ne_zero_of_mul_eq_one (hr i j h)
  choose p hp huniq using fun i => hG.existsUnique_path c i
  let μ : V → K := fun i => ((p i).darts.map fun a => r a.fst a.snd).prod
  have hμ : ∀ i, μ i ≠ 0 := fun i => List.prod_ne_zero (by
    simp only [List.mem_map, not_exists, not_and]
    exact fun a _ => hr0 _ _ a.adj)
  have hstep : ∀ i j (h : G.Adj i j), p j = (p i).concat h → r i j = μ j / μ i := fun i j h e => by
    rw [eq_div_iff (hμ i)]
    simp [μ, e, Walk.darts_concat, mul_comm]
  refine ⟨μ, hμ, fun i j h => ?_⟩
  by_cases hj : j ∈ (p i).support
  · have e := hG.isAcyclic.path_concat (hp j) (hp i) h.symm hj
    have := hstep j i h.symm e
    rw [← inv_div, ← this]
    exact eq_inv_of_mul_eq_one_left (hr i j h)
  · exact hstep i j h (huniq j _ ((hp i).concat hj h)).symm

end SimpleGraph
