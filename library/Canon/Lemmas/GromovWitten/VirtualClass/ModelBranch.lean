/-
The branch points of the polar maps of the charts at the vertices.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.VertexBranch
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModel

/-!
# The branch points of the polar maps of a chart

The polar map of a vector of a chart has, apart from its poles, the branch divisor of the vector.

## Main results

* `GromovWitten.VertexModel.branchPoints_eq_of_stable`,
  `GromovWitten.VertexModel.branchPoints_eq_of_cover`,
  `GromovWitten.VertexModel.branchPoints_eq_of_node`
-/

open StableMappingClass.Moduli GromovWitten.FixedMaps
open scoped OnePoint

noncomputable section

namespace GromovWitten.VertexModel

variable {g n m r N k : ℕ}

open scoped Classical in
/-- The branch points at a stable vertex. -/
theorem branchPoints_eq_of_stable {μ k : Fin n → ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hg : 2 < 2 * g + n)
    (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (hm : 0 < m)
    (hk : ∀ i, k i * μ i = m) (hr : r + 2 = 2 * g + n + ∑ i, μ i) {X P t}
    (h : (stable hg hz hN hμ hm hk hr).IsMap X P t) :
    (branchPoints P.curve P.toFun).filter (· ≠ ∞) =
      ((stable hg hz hN hμ hm hk hr).branch X).map ((↑) : ℂ → OnePoint ℂ) := by
  obtain ⟨C, x, f, i, j, rfl, hf, h⟩ := h
  refine (h.branchPoints_eq (hf.isPolarFunction.hasMarkPoles_polarParts hμ (hz.order_mark C))).trans
    (congrArg _ ?_)
  exact (branch_stableVertex hg hz hN hμ hm hk hr x hf).symm

open scoped Classical in
/-- The branch points at the end of one cover. -/
theorem branchPoints_eq_of_cover {μ : Fin 1 → ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m)
    (hk : k * μ 0 = m) (hr : r = μ 0 - 1) {X P t} (h : (cover hg hn hm hk hr).IsMap X P t) :
    (branchPoints P.curve P.toFun).filter (· ≠ ∞) =
      ((cover hg hn hm hk hr).branch X).map ((↑) : ℂ → OnePoint ℂ) := by
  obtain ⟨j, h⟩ := h
  refine h.branchPoints_eq ?_
  rw [natDegree_centredPolynomial]
  exact Nat.pos_of_mul_pos_left (hk ▸ hm)

open scoped Classical in
/-- The branch points at a node between two covers. -/
theorem branchPoints_eq_of_node {μ : Fin 2 → ℕ} {l : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m)
    (hk : k * μ 0 = m) (hl : l * μ 1 = m) (hr : r = μ 0 + μ 1) {X P t}
    (h : (node hg hn hm hk hl hr).IsMap X P t) :
    (branchPoints P.curve P.toFun).filter (· ≠ ∞) =
      ((node hg hn hm hk hl hr).branch X).map ((↑) : ℂ → OnePoint ℂ) := by
  obtain ⟨j, h⟩ := h
  refine h.branchPoints_eq (monic_polarPolynomial _) ?_ (monic_polarPolynomial _) ?_ <;>
    rw [natDegree_polarPolynomial]
  exacts [Nat.pos_of_mul_pos_left (hk ▸ hm), Nat.pos_of_mul_pos_left (hl ▸ hm)]

end GromovWitten.VertexModel
