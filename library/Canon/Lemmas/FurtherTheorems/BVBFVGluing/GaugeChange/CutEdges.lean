/-
Edges cut into external fields, in dimension one.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.GraphSums

/-!
# Cutting an edge in dimension one

In dimension one the propagator is a function, so the order of the edges does not matter.  The sum
over the joinings of a graph, times the number of its edges between two vertices, is the sum over
the joinings of the graph with such an edge less and a conjugate pair of external fields at its
ends.

## Main results

* `FurtherTheorems.BVBFVGluing.count_joinEdges`: the number of edges between two vertices.
* `FurtherTheorems.BVBFVGluing.graphSum_cut`: **an edge cut.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section Lists

variable {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]

theorem count_eraseIdx_add (e : α) : ∀ (l : List α) (s : Fin l.length),
    (l.eraseIdx s).count e + (if l.get s = e then 1 else 0) = l.count e
  | x :: l, ⟨0, _⟩ => by simp [List.count_cons]
  | x :: l, ⟨s + 1, hs⟩ => by
    have h := count_eraseIdx_add e l ⟨s, by simpa using hs⟩
    simp only [List.eraseIdx_cons_succ, List.count_cons, List.get_cons_succ] at h ⊢
    omega

theorem sum_get_eq (e : α) (W : ℝ) : ∀ l : List α,
    ∑ s : Fin l.length, (if l.get s = e then W else 0) = l.count e * W
  | [] => by simp
  | x :: l => by
    have h := sum_get_eq e W l
    rw [show ∑ s : Fin (x :: l).length, (if (x :: l).get s = e then W else 0) =
      (if x = e then W else 0) + ∑ s : Fin l.length, (if l.get s = e then W else 0) from
        Fin.sum_univ_succ _, h, List.count_cons]
    by_cases hx : x = e
    · simp [hx]; ring
    · simp [hx]

/-- Leaving out one element of a list such that `a` elements `e` stay. -/
theorem sum_eraseIdx_count (e : α) {a : ℕ} {l : List α} (h : l.count e = a + 1) (W : ℝ) :
    ∑ s : Fin l.length, (if (l.eraseIdx s).count e = a then W else 0) = (a + 1) * W := by
  have h1 := sum_get_eq e W l
  rw [h] at h1
  push_cast at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun s _ => if_congr ?_ rfl rfl
  have := count_eraseIdx_add e l s
  split_ifs at this with hs
  · exact iff_of_true (by omega) hs
  · exact iff_of_false (by omega) hs

end Lists

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {N : ℕ}

/-- The number of edges from one vertex to another. -/
theorem count_joinEdges {k : ℕ} {τ : Fin k → V.Monomial}
    (Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)) (u u' : Fin k) :
    (joinEdges τ Q).count (u, u') = edgeMatrix Q u u' := by
  classical
  rw [joinEdges_eq, List.count_filterMap, edgeMatrix, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (nodup_insertionList.filter _)]
  refine congrArg Finset.card (Finset.ext fun h => ?_)
  simp only [List.mem_toFinset, List.mem_filter, mem_insertionList, true_and, Finset.mem_filter,
    Finset.mem_univ, beq_iff_eq]
  have hv : ∀ h : BulkInsertion V G τ, collapseVertex V G h = insertionVertex h := fun _ => rfl
  rw [edgeAt]
  by_cases hl : h.field.isLeft
  · rw [if_pos hl]
    rcases Q h with _ | h'
    · simp
    · simp [hv, hl]
  · simp [hl]

/-- The edges of a graph with two vertices. -/
def edgesOf (a b : ℕ) : Fin (0 + 2) → Fin (0 + 2) → ℕ :=
  ![![0, a], ![b, 0]]

theorem edgesOf_zero : edgesOf 0 0 = 0 := by
  funext u u'
  fin_cases u <;> fin_cases u' <;> rfl

theorem edgesOf_sub_left (a b : ℕ) : (fun u u' => edgesOf (a + 1) b u u' -
    if u = 0 ∧ u' = 1 then 1 else 0) = edgesOf a b := by
  funext u u'
  fin_cases u <;> fin_cases u' <;> simp [edgesOf]

theorem edgesOf_sub_right (a b : ℕ) : (fun u u' => edgesOf a (b + 1) u u' -
    if u = 1 ∧ u' = 0 then 1 else 0) = edgesOf a b := by
  funext u u'
  fin_cases u <;> fin_cases u' <;> simp [edgesOf]

/-- Only the values at the joinings of the graph matter. -/
theorem graphSum_congr_placed {k : ℕ} {w : Fin N → ι ⊕ ι} {place : Fin N → Fin k}
    {E : Fin k → Fin k → ℕ} {F F' : (Fin k → V.Monomial) → List (Fin k × Fin k) → ℝ}
    (h : ∀ τ es, (∀ u u', es.count (u, u') = E u u') → F τ es = F' τ es) :
    graphSum V G w place E F = graphSum V G w place E F' := by
  classical
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun q hq => ?_
  rw [h τ _ fun u u' => by rw [count_joinEdges, (Finset.mem_filter.1 hq).2.2.2]]

/-- A common factor. -/
theorem graphSum_const_mul {k : ℕ} {w : Fin N → ι ⊕ ι} {place : Fin N → Fin k}
    {E : Fin k → Fin k → ℕ} (C : ℝ) (F : (Fin k → V.Monomial) → List (Fin k × Fin k) → ℝ) :
    graphSum V G w place E (fun τ es => C * F τ es) = C * graphSum V G w place E F := by
  classical
  simp only [graphSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _

/-- The value zero. -/
theorem graphSum_zero {k : ℕ} {w : Fin N → ι ⊕ ι} {place : Fin N → Fin k}
    {E : Fin k → Fin k → ℕ} :
    graphSum V G w place E (fun _ _ => 0) = 0 := by
  classical
  simp [graphSum]

/-- In dimension one an edge is cut into two external fields. -/
theorem graphSum_cut [Fintype ι] {P : PolarisedManifold 0} {V : Interaction 0 P.M ι}
    {G : GaugeData 0 P.M P.N} {k : ℕ} (w : Fin N → ι ⊕ ι) (place : Fin N → Fin k)
    (E : Fin k → Fin k → ℕ) {u u' : Fin k} (hu : u ≠ u') {a : ℕ} (ha : E u u' = a + 1)
    (W : (Fin k → V.Monomial) → ℝ) :
    (a + 1) * graphSum V G w place E (fun τ _ => W τ) =
      ∑ i, graphSum V G (Fin.append w ![Sum.inl i, Sum.inr i]) (Fin.append place ![u, u'])
        (fun v v' => E v v' - if v = u ∧ v' = u' then 1 else 0) (fun τ _ => W τ) := by
  classical
  have h := graphSum_strike (V := V) (G := G) w place E (fun τ => rfl)
    (fun τ es => if es.count (u, u') = a then W τ else 0)
  simp only [zero_mul, pow_zero, one_mul] at h
  rw [← graphSum_const_mul]
  refine (graphSum_congr_placed fun τ es hes => ?_).trans (h.trans ?_)
  · exact (sum_eraseIdx_count (u, u') ((hes u u').trans ha) (W τ)).symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (u, u')]
  · simp only
    rw [if_pos ⟨hu, by omega⟩]
    exact graphSum_congr_placed fun τ es hes => if_pos (by rw [hes, ha]; simp)
  · rintro ⟨v, v'⟩ - hne
    simp only
    split_ifs with hv
    · refine (graphSum_congr_placed fun τ es hes => if_neg ?_).trans graphSum_zero
      rw [hes, if_neg fun h => hne (Prod.ext h.1.symm h.2.symm), ha]
      omega
    · rfl
  · simp

end FurtherTheorems.BVBFVGluing

end
