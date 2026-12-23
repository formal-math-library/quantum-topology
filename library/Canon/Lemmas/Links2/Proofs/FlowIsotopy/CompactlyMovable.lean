import Canon.Bridge.Proofs.Sutured.Moves.Basic
import Canon.Lemmas.Links2.Proofs.FlowIsotopy.Movable
import Canon.Skein.AmbientIsotopyB

/-!
# Subsets moved by flows with compact support

The proofs on sutured manifolds move a subset of a three-manifold by flows of vector fields with
compact support, through `Sutured.Moves.IsCompactlyMovable`. These are the official motions
`Published2.FlowIsotopy.IsFlowMovable` off the complement of a compact set, and they are ambient
isotopies.

## Main results

* `Published2.Links.FlowIsotopy.isCompactlyMovable_iff`: the two notions agree.
* `Published2.Links.FlowIsotopy.ambientIsotopic_of_isCompactlyMovable`
-/

open Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.FlowIsotopy

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [T2Space P] {U V : Set P}

/-- A motion off a set is a motion off every smaller set. -/
theorem isFlowMovable_anti {K K' : Set P} (hK : K' ⊆ K)
    (h : FlowIsotopy.IsFlowMovable (𝓡 3) K U V) : FlowIsotopy.IsFlowMovable (𝓡 3) K' U V := by
  induction h with
  | refl => exact .refl
  | flow _ X φ hX h0 hφ h ih => exact ih.flow X φ hX h0 hφ (h.filter_mono (nhdsSet_mono hK))

/-- **Motions with compact support** are the official motions off the complement of a compact set,
for all subsets of every Hausdorff three-manifold. -/
theorem isCompactlyMovable_iff : Sutured.Moves.IsCompactlyMovable U V ↔
    ∃ C : Set P, IsCompact C ∧ FlowIsotopy.IsFlowMovable (𝓡 3) Cᶜ U V := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨∅, isCompact_empty, .refl⟩
    | tail _ h ih =>
      obtain ⟨C, hC, hm⟩ := ih
      obtain ⟨ψ, Y, K, hY, hψ, hK, hYK, rfl⟩ := h
      refine ⟨C ∪ K, hC.union hK, (isFlowMovable_anti ?_ hm).flow Y ψ hY hψ.map_zero
        hψ.isIntegralCurve ?_⟩
      · exact compl_subset_compl.2 subset_union_left
      · rw [(hC.union hK).isClosed.isOpen_compl.nhdsSet_eq]
        exact fun x hx => hYK x fun h => hx (Or.inr h)
  · rintro ⟨C, hC, h⟩
    induction h with
    | refl => exact .refl
    | flow _ X φ hX h0 hφ hX0 ih =>
      rw [hC.isClosed.isOpen_compl.nhdsSet_eq] at hX0
      exact ih.tail ⟨φ, X, C, hX, (isFlowOf_iff hX).2 ⟨h0, hφ⟩, hC, fun x hx => hX0 hx, rfl⟩

/-- Flows with compact support are ambient isotopies. -/
theorem ambientIsotopic_of_isCompactlyMovable (h : Sutured.Moves.IsCompactlyMovable U V) :
    Skein.AmbientIsotopic (𝓡 3) U V := by
  induction h with
  | refl => exact .refl U
  | tail _ h ih =>
    obtain ⟨ψ, Y, K, hY, hψ, hK, hYK, rfl⟩ := h
    refine ih.trans ⟨⟨⟨fun p => (p.1, ψ p.1 p.2), fun p => (p.1, ψ (-p.1) p.2), fun p => ?_,
      fun p => ?_⟩, contMDiff_fst.prodMk hψ.contMDiff, contMDiff_fst.prodMk ?_⟩, fun _ => rfl,
      fun x => ?_, ⟨K, hK, fun t x hx => ?_⟩, rfl⟩
    · exact Prod.ext rfl (hψ.neg_apply _ _)
    · exact Prod.ext rfl (hψ.apply_neg _ _)
    · exact hψ.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
    · exact Prod.ext rfl (hψ.map_zero x)
    · exact Prod.ext rfl (hψ.eq_self_of_field_eq_zero hY (hYK x hx) t)

end Published2.Links.FlowIsotopy
