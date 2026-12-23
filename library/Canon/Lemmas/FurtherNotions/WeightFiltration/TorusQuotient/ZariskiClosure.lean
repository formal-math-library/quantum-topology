import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Basic

/-!
# Differences of algebraic sets that are closed for the usual topology

## Main statements

* `FurtherNotions.WeightFiltration.IsZariskiClosed.closure_sdiff`: the closure of a difference of two
  algebraic subsets of `ℂ^ι` for the usual topology is algebraic.
* `FurtherNotions.WeightFiltration.IsZariskiClosed.sdiff_union`: the same when one has to add an
  algebraic set to make the difference closed, for example the vertex of a cone.
-/

open MvPolynomial

namespace FurtherNotions.WeightFiltration

variable {ι : Type*} {A B C : Set (ι → ℂ)}

/-- The union of two algebraic sets is algebraic. -/
theorem IsZariskiClosed.union (hA : IsZariskiClosed A) (hB : IsZariskiClosed B) :
    IsZariskiClosed (A ∪ B) := by
  obtain ⟨P, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := hB
  refine ⟨Set.image2 (· * ·) P Q, fun x => ?_⟩
  rw [Set.mem_union, hP, hQ, Set.forall_mem_image2]
  simp only [map_mul, mul_eq_zero]
  refine ⟨fun h p hp q hq => h.imp (fun h => h p hp) fun h => h q hq, fun h => ?_⟩
  by_contra! hne
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := hne
  exact (h p hp q hq).elim hpx hqx

/-- The closure of a difference of two algebraic sets for the usual topology is algebraic. -/
theorem IsZariskiClosed.closure_sdiff [Finite ι] (hA : IsZariskiClosed A)
    (hB : IsZariskiClosed B) : IsZariskiClosed (closure (A \ B)) := by
  obtain ⟨P, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := hB
  have hmem : ∀ x, x ∈ A \ B ↔ (∀ p ∈ P, eval x p = 0) ∧ ∃ q ∈ Q, eval x q ≠ 0 := fun x => by
    rw [Set.mem_sdiff, hP, hQ]
    push Not
    rfl
  refine ⟨{p | ∀ x ∈ A \ B, eval x p = 0}, fun x => ⟨fun hx p hp => ?_, fun hx => ?_⟩⟩
  · exact closure_minimal hp (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) hx
  · rw [Set.ext hmem]
    exact FurtherTheory.mem_closure_of_forall_eval_eq_zero fun p hp =>
      hx p fun y hy => hp y ((hmem y).mp hy).1 ((hmem y).mp hy).2

/-- If the difference of two algebraic sets becomes closed for the usual topology when an algebraic
set is added, then the union is algebraic. -/
theorem IsZariskiClosed.sdiff_union [Finite ι] (hA : IsZariskiClosed A) (hB : IsZariskiClosed B)
    (hC : IsZariskiClosed C) (h : closure (A \ B) ⊆ A \ B ∪ C) :
    IsZariskiClosed (A \ B ∪ C) := by
  have : A \ B ∪ C = closure (A \ B) ∪ C :=
    (Set.union_subset_union_left C subset_closure).antisymm
      (Set.union_subset h Set.subset_union_right)
  rw [this]
  exact (hA.closure_sdiff hB).union hC

end FurtherNotions.WeightFiltration
