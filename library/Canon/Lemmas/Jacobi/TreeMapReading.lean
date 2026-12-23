/-
The map from tree diagrams to the free Lie algebra, with the brackets in the other order.
-/
import Canon.Lemmas.Jacobi.TreeKernel
import Canon.Lemmas.Jacobi.TreeMapValues

/-!
# The map of trees and the order of the brackets

The Lie words `T_v` of a tree may also be read so that a trivalent vertex, entered through the
half-edge `e`, gives the bracket of the words of `e₁` and `e₂`, where `(e, e₁, e₂)` is its cyclic
order. There is exactly one such reading, and `∑_v a_{c(v)} ⊗ T_v` is then the value of
`Jacobi.treeMap` times the sign of the number of trivalent vertices.

* `Jacobi.existsUnique_reading`
* `Jacobi.treeMap_eq_sum_reading`
-/

noncomputable section

open TensorProduct

namespace Jacobi

variable {k : Type*} [CommRing k] {X : Type*} {V L : Type} [Fintype V] [Fintype L]

/-- Changing the signs of the generators multiplies the Lie words of length `n` by `(-1) ^ n`. -/
theorem lift_neg_of {n : ℕ} {w : FreeLieAlgebra k X} (hw : w ∈ FreeLieAlgebra.gradedPart k X n) :
    FreeLieAlgebra.lift k (fun x => -FreeLieAlgebra.of k x) w = (-1 : k) ^ n • w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p, rfl, rfl⟩ := hw
    induction p with
    | ih1 x => simp [FreeLieAlgebra.monomial]
    | ih2 a b ha hb =>
      rw [FreeLieAlgebra.monomial_mul, LieHom.map_lie, ha, hb]
      simp [pow_add, smul_smul, mul_comm]
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, hv, hw, smul_add]
  | smul r w _ hw => rw [map_smul, hw, smul_comm]

/-- A reading with the brackets in the order of the half-edges is the reading in the other order
with a sign for each vertex. -/
theorem reading_eq {D : Diagram V L} (hD : ¬ D.HasCycle) {c : L → X}
    {T : HalfEdge V L → FreeLieAlgebra k X}
    (hl : ∀ x l, D.pair x = .inr l → T x = FreeLieAlgebra.of k (c l))
    (hv : ∀ x v i, D.pair x = .inl (v, i) → T x = ⁅T (.inl (v, i + 1)), T (.inl (v, i + 2))⁆)
    (x : HalfEdge V L) :
    T x = -FreeLieAlgebra.lift k (fun x => -FreeLieAlgebra.of k x) (D.word k c x) := by
  induction hn : (D.reach x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [hv x v i hx, ih _ (Diagram.card_reach_lt hD (Diagram.step_add_one hx)) _ rfl,
        ih _ (Diagram.card_reach_lt hD (Diagram.step_add_two hx)) _ rfl,
        Diagram.word_of_pair_eq_inl hD c hx]
      simp
    · simp [hl x l hx, D.word_of_pair_eq_inr c hx]

/-- **The Lie words of a graph without cycles**: there is exactly one way to see a Lie word through
every half-edge such that a leg gives its letter and a trivalent vertex, entered through `e`, the
bracket of the words seen through `e₁` and `e₂`, where `(e, e₁, e₂)` is its cyclic order. -/
theorem existsUnique_reading {D : Diagram V L} (hD : ¬ D.HasCycle) (c : L → X) :
    ∃! T : HalfEdge V L → FreeLieAlgebra k X,
      (∀ x l, D.pair x = .inr l → T x = FreeLieAlgebra.of k (c l)) ∧
      ∀ x v i, D.pair x = .inl (v, i) → T x = ⁅T (.inl (v, i + 1)), T (.inl (v, i + 2))⁆ :=
  ⟨fun x => -FreeLieAlgebra.lift k (fun x => -FreeLieAlgebra.of k x) (D.word k c x),
    ⟨fun x l h => by simp [D.word_of_pair_eq_inr c h],
      fun x v i h => by simp [Diagram.word_of_pair_eq_inl hD c h]⟩,
    fun _ hT => funext (reading_eq hD hT.1 hT.2)⟩

/-- **The map of trees with the brackets in the order of the half-edges**: if a trivalent vertex,
entered through `e`, gives the bracket of the words seen through `e₁` and `e₂`, where `(e, e₁, e₂)`
is its cyclic order, then `∑_v a_{c(v)} ⊗ T_v` is the value of `treeMap` on the tree times the sign
of the number of its trivalent vertices. -/
theorem treeMap_eq_sum_reading {m : ℕ} {D : TangleDiagram (Fin m)} (hD : D.IsTree)
    {T : HalfEdge D.V D.L → FreeLieAlgebra k (Fin m)}
    (hl : ∀ x l, D.graph.pair x = .inr l → T x = FreeLieAlgebra.of k (D.site l))
    (hv : ∀ x v i, D.graph.pair x = .inl (v, i) →
      T x = ⁅T (.inl (v, i + 1)), T (.inl (v, i + 2))⁆) :
    ∑ l, Finsupp.single (D.site l) (1 : k) ⊗ₜ[k] T (.inr l) =
      (-1 : k) ^ Fintype.card D.V • treeMap k m (TangleSpace.of k _ D) := by
  rw [treeMap_of_isTree k m hD, TangleDiagram.treeTensor, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : Fintype.card D.L - 1 = Fintype.card D.V + 1 := by
    have := hD.card_add_two_eq_card
    omega
  rw [reading_eq hD.2 hl hv, lift_neg_of (Diagram.word_inr_mem_gradedPart hD.1 hD.2 D.site l), e,
    pow_succ, mul_neg_one, neg_smul, neg_neg, TensorProduct.tmul_smul, Diagram.word]

end Jacobi
