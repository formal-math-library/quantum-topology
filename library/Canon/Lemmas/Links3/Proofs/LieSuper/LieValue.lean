import Canon.Lemmas.LieSuper.StateSum
import Canon.Lemmas.Links3.Proofs.LieSuper.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Evaluation

/-!
# The tensor of a Jacobi diagram in a metrised Lie superalgebra

The proofs evaluate a Jacobi diagram in a metrised Lie superalgebra by
`Canon.FiniteType.JacobiDiagram.lieValue`: a multilinear form receives the tensor of the diagram.
The official tensor `LieSuperalgebraB.tensorCoeff` is given by its coefficients in a homogeneous
basis. The two tensors are the same, with the same signs.

## Main results

* `Published3.Links.LieSuper.lieValue_eq_sum_tensorCoeff`: the value of a multilinear form on the
  tensor of the proofs is its value on the official tensor.
-/

namespace Published3.Links.LieSuper

open Canon.FiniteType Canon.FiniteType.JacobiDiagram Jacobi.Diagram

section Graph

variable {X : Skeleton} {C : Type*} (D : JacobiDiagram X C) {k : ℕ}
  (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)

/-- The ends of the edges of a diagram as half-edges of a graph whose legs are the univalent
vertices of the diagram, numbered by `o`. -/
def halfEdgeEquiv : Jacobi.HalfEdge (Fin D.numVertices) (Fin k) ≃ D.Ends :=
  (Equiv.refl _).sumCongr o

/-- The graph of a Jacobi diagram, with its univalent vertices numbered by `o` as legs. -/
def graph : Jacobi.Diagram (Fin D.numVertices) (Fin k) where
  pair := (halfEdgeEquiv D o).trans (D.mate_involutive.toPerm.trans (halfEdgeEquiv D o).symm)
  pair_pair x := by simp
  pair_ne x h := D.mate_ne (halfEdgeEquiv D o x) ((Equiv.symm_apply_eq _).1 h)

theorem halfEdgeEquiv_graph_pair (x : Jacobi.HalfEdge (Fin D.numVertices) (Fin k)) :
    halfEdgeEquiv D o ((graph D o).pair x) = D.mate (halfEdgeEquiv D o x) :=
  (halfEdgeEquiv D o).apply_symm_apply _

theorem rowRank_halfEdgeEquiv (x : Jacobi.HalfEdge (Fin D.numVertices) (Fin k)) :
    D.rowRank o (halfEdgeEquiv D o x) = rank x := by
  rcases x with ⟨w, i⟩ | q
  · exact D.rowRank_vertexEnd o w i
  · exact (D.rowRank_outer o q).trans (by rw [rank, mul_comm])

/-- The weight of a labelling of the ends of a diagram is that of the labelling of the half-edges of
its graph. -/
theorem edgeWeight_graph {R ι : Type*} [CommRing R] (p : ι → ZMod 2) (Ω : ι → ι → R)
    (i : D.Ends → ι) : Jacobi.Diagram.edgeWeight p Ω rank (graph D o).pair (i ∘ halfEdgeEquiv D o) =
      Jacobi.Diagram.edgeWeight p Ω (D.rowRank o) D.mate i := by
  rw [← edgeWeight_comp (halfEdgeEquiv D o)]
  congr 1
  exact funext fun x => (rowRank_halfEdgeEquiv D o x).symm

end Graph

variable {R α : Type*} [CommRing R] [Fintype α]

/-- The Koszul signs of a change of order are the same in both definitions. -/
theorem orderSign_eq_koszul (s t : α → ℕ) (q : α → ZMod 2) :
    orderSign R s t q = koszul R s t q := by
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
  by_cases h : s x < s y ∧ t y < t x
  · rw [if_pos h]
    rcases zmod_two_eq (q x) with hx | hx <;> rcases zmod_two_eq (q y) with hy | hy <;>
      simp [h, hx, hy]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

omit [Fintype α] in
/-- The order in which the ends of a diagram are listed edge by edge keeps the two ends of each edge
together. -/
theorem isAdjacentRanking_edgeRank {r : α → ℕ} (hr : Function.Injective r) {π : α → α}
    (hπ : Function.Involutive π) (hπ' : ∀ x, π x ≠ x) : IsAdjacentRanking π (edgeRank r π) :=
  ⟨edgeRank_injective hr hπ, fun _ _ h h' => (edgeRank_lt_iff hr hπ hπ' h h').1.symm⟩

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The tensor of a diagram.** Let a Lie superalgebra be metrised by `B`, with a homogeneous basis
`b`. A multilinear form at the univalent vertices of a diagram, which are numbered by `o`, has on
the tensor of the diagram in the sense of the proofs the value that it has on the official tensor
of the graph of the diagram. -/
theorem lieValue_eq_sum_tensorCoeff (hB : g.IsMetric B) (b : (official g).HomogeneousBasis ι)
    {X : Skeleton} {C : Type*} (D : JacobiDiagram X C) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) :
    D.lieValue g B o Ψ =
      ∑ a : Fin k → ι, (official g).tensorCoeff B b (graph D o) a * Ψ fun q => b.basis (a q) := by
  have hb : IsHomogeneousBasis g.toSuperGrading b.basis b.degree := b.mem_part
  have hr := D.rowRank_injective o
  rw [D.lieValue_eq_sum o hb hB (isAdjacentRanking_edgeRank hr D.mate_involutive D.mate_ne) Ψ]
  simp_rw [LieSuperalgebraB.tensorCoeff, superStateSum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (((halfEdgeEquiv D o).symm.arrowCongr (Equiv.refl ι)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun i => ?_
  have hi : Sum.elim (fun x => i (halfEdgeEquiv D o (.inl x)))
      (fun q => i (halfEdgeEquiv D o (.inr q))) = i ∘ halfEdgeEquiv D o := by
    ext (x | q) <;> rfl
  refine Eq.trans ?_ (mul_assoc _ _ _).symm
  refine congrArg₂ (· * ·) (Eq.trans ?_ ((edgeWeight_graph D o b.degree
    (LieSuperalgebraB.casimirMatrix B b.basis) i).symm.trans (by rw [← hi]; rfl))) rfl
  refine congrArg₂ (· * ·) ((orderSign_comm _ _ _).trans (orderSign_eq_koszul _ _ _)) ?_
  rw [JacobiDiagram.edgeWeight, Finset.prod_filter]
  exact Finset.prod_congr rfl fun x _ =>
    if_congr (edgeRank_lt_pair hr D.mate_involutive D.mate_ne x) rfl rfl

end Published3.Links.LieSuper
