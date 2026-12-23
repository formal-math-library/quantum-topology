/-
Exchanges of curves keep the complement connected.
-/
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.PlanarPoint

/-!
# Exchanges of curves

If some curves together do not separate a surface, and one of them is replaced by a curve that
crosses it once and misses the others, then the new curves do not separate either.

## Main results

* `FurtherNotions.CutComplex.isConnected_compl_exchange`
-/

open Set

namespace FurtherNotions.CutComplex

open Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {K a b : Set S}

/-- A curve `a` beside the closed set `K` may be exchanged for a curve that crosses it once. -/
theorem isConnected_compl_exchange (hS : ∀ x : S, IsPlanarAt x) (hK : IsClosed K)
    (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b) (hKa : Disjoint K a)
    (hKb : Disjoint K b) (hab : CrossOnce a b) (h : IsPreconnected (K ∪ a)ᶜ) :
    IsConnected (K ∪ b)ᶜ := by
  have hS' : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := hS x
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
      by simpa using he⟩
  obtain ⟨x, hx, hxb⟩ := ha.infinite.exists_notMem_finite
    (finite_of_encard_eq_coe hab.encard_inter : (a ∩ b).Finite)
  refine ⟨⟨x, fun h => h.elim (disjoint_right.1 hKa hx) fun h => hxb ⟨hx, h⟩⟩,
    isPreconnected_compl_union_of_crossOnce hS' hK ?_ hb ha hKb hKa.symm hab.symm⟩
  refine h.subset_closure (compl_subset_compl.2 subset_union_left) fun x hx => ?_
  by_cases hxa : x ∈ a
  · obtain ⟨U, P, N, -, hxU, hUK, -, -, hPN, hcl⟩ :=
      exists_two_sides hS' ha hxa (hK.isOpen_compl.mem_nhds hx)
    refine closure_mono (fun y hy => ?_) (hcl ⟨hxU, hxa⟩).1
    have hy' : y ∈ U \ a := hPN ▸ Or.inl hy
    exact fun h => h.elim (hUK hy'.1) hy'.2
  · exact subset_closure fun h => h.elim hx hxa

end FurtherNotions.CutComplex
