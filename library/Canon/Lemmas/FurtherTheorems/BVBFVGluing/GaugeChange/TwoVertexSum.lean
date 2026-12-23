/-
The total over the joinings of two vertices by graphs.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.CutEdges
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# Two collapsing vertices, graph by graph

The faces where two vertices collapse cancel exactly if, for each number of edges, the sum over the
graphs with these edges vanishes.

## Main definitions

* `FurtherTheorems.BVBFVGluing.edgesTotal`: the sum over the graphs with a number of edges.

## Main results

* `FurtherTheorems.BVBFVGluing.twoVertexFaceTotal_eq_zero_iff`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- The graph of a joining of two vertices. -/
theorem edgeMatrix_eq_edgesOf {τ : Fin (0 + 2) → V.Monomial}
    {Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)} (hQ : IsJoining V G τ [] Q) :
    edgeMatrix Q = edgesOf (edgeMatrix Q 0 1) (edgeMatrix Q 1 0) ∧
      internalEdgeCount V G τ [] Q = edgeMatrix Q 0 1 + edgeMatrix Q 1 0 := by
  have h : ∀ u, edgeMatrix Q u u = 0 := fun u => by
    rw [← count_joinEdges, List.count_eq_zero]
    exact fun h => joinEdges_loopless hQ _ h rfl
  constructor
  · funext u u'
    have := h u
    fin_cases u <;> fin_cases u' <;> first | exact this | rfl
  · have h0 := h 0
    have h1 := h 1
    have h2 := internalEdgeCount_eq_sum hQ
    rw [h2]
    refine (Fin.sum_univ_two _).trans ((congrArg₂ (· + ·) (Fin.sum_univ_two _)
      (Fin.sum_univ_two _)).trans ?_)
    rw [h0, h1, zero_add, add_zero]

variable [DecidableEq ι]

/-- The face of two vertices with `N` edges. -/
def edgesTotal (V : Interaction n P.M ι) (G : GaugeData n P.M P.N) (w : List (ι ⊕ ι)) (x : P.M)
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (N : ℕ) : ℝ :=
  ∑ c ∈ Finset.antidiagonal N, ∑ place : Fin w.length → Fin (0 + 2),
    collapsedGraphTotal V G 0 (edgesOf c.1 c.2) w place x v

open Classical in
/-- The sum over the graphs as one over the joinings. -/
theorem edgesTotal_eq (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (N : ℕ) :
    edgesTotal V G w x v N = ∑ τ : Fin (0 + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point)),
        ∑ σ : {h // Q h = none} → Fin w.length,
          if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
            if internalEdgeCount V G τ [] Q = N then
              ((sortingSign (actionOrder V G τ [] (collapsedRank V G τ [] Q fun h =>
                if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤ) : ℝ) *
                hiddenFaceIntegral V G τ Q x v
            else 0
          else 0 := by
  simp only [edgesTotal, collapsedGraphTotal]
  rw [← Finset.sum_product', Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q
  swap
  · simp only [hQ, false_and, if_false, Finset.sum_const_zero]
  obtain ⟨hE, hcount⟩ := edgeMatrix_eq_edgesOf hQ
  have hiff : ∀ c : ℕ × ℕ, (∀ u u', edgeMatrix Q u u' = edgesOf c.1 c.2 u u') ↔
      c = (edgeMatrix Q 0 1, edgeMatrix Q 1 0) := fun c => by
    constructor
    · exact fun h => Prod.ext (h 0 1).symm (h 1 0).symm
    · rintro rfl u u'
      exact congrFun (congrFun hE u) u'
  simp only [edgeMatrix] at hiff
  rw [if_pos hQ, Finset.sum_product]
  simp only [hQ, true_and, hiff]
  by_cases hN : internalEdgeCount V G τ [] Q = N
  swap
  · simp only [hN, if_false, ite_self, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun p _ => if_neg ?_
    rintro rfl
    exact hN (hcount.trans (Finset.mem_antidiagonal.1 hc))
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_antidiagonal.2 (hcount.symm.trans hN))
    fun c _ hc => Finset.sum_eq_zero fun p _ => if_neg hc]
  simp only [if_true, hN]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : Function.Bijective σ ∧ ∀ g, w.get (σ g) = g.1.field
  swap
  · rw [if_neg hσ]
    exact Finset.sum_eq_zero fun p _ => if_neg fun he => hσ ⟨he.1, he.2.1⟩
  rw [if_pos hσ, Finset.sum_eq_single_of_mem
    (fun b => collapseVertex V G ((Equiv.ofBijective σ hσ.1).symm b).1) (Finset.mem_univ _)
    fun p _ hp => if_neg fun he => hp (funext fun b => (congrArg p
        ((Equiv.ofBijective σ hσ.1).apply_symm_apply b).symm).trans (he.2.2 _))]
  rw [if_pos ⟨hσ.1, hσ.2, fun g => congrArg (collapseVertex V G ·.1)
      ((Equiv.ofBijective σ hσ.1).symm_apply_apply g)⟩]

/-- The coefficients of the total of two vertices. -/
theorem coeff_twoVertexFaceTotal (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (N : ℕ) :
    (twoVertexFaceTotal V G w x v).coeff N =
      ((-1) ^ (n + 1) * Complex.I) ^ N * (edgesTotal V G w x v N : ℂ) := by
  classical
  rw [edgesTotal_eq, twoVertexFaceTotal]
  simp only [Complex.ofReal_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Q _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hσ hN
  · rw [coeff_hbarMonomial, if_pos (by rw [hN]), hN]
    push_cast
    ring
  · rw [coeff_hbarMonomial, if_neg fun h => hN (by exact_mod_cast h.symm)]
    simp
  · simp

/-- The faces of two vertices cancel if those with each number of edges do. -/
theorem twoVertexFaceTotal_eq_zero_iff (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    twoVertexFaceTotal V G w x v = 0 ↔ ∀ N, edgesTotal V G w x v N = 0 := by
  classical
  constructor
  · intro h N
    have h1 := coeff_twoVertexFaceTotal (V := V) (G := G) w x v N
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm, mul_eq_zero] at h1
    exact Complex.ofReal_eq_zero.1 (h1.resolve_left (pow_ne_zero _
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) Complex.I_ne_zero)))
  · intro h
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun e => ?_)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [coeff_twoVertexFaceTotal, h N]
      simp
    · rw [twoVertexFaceTotal]
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q _ =>
        Finset.sum_eq_zero fun σ _ => ?_
      split_ifs
      · exact (coeff_hbarMonomial _ _ _).trans (if_neg (by omega))
      · rfl

end FurtherTheorems.BVBFVGluing

end
