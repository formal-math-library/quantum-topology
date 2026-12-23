/-
Weak compression bodies in three-space are tame.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Connected
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.CutInduction
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Slab
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.TamingProduct

/-!
# Taming of bodies in three-space

A weak compression body that lies in three-space is a tame one: cut slabs at the circles one after
another, each away from the earlier ones, and what is left is a product.  For bodies elsewhere,
whose spheres bound balls by the Poincaré conjecture, see
`FloerTheory.BorderedUniqueness.IsWeakCompressionBody.exists_isTameCompressionBody`.

## Main result

* `FurtherProofs.ContactClass.DualCore.exists_isTameCompressionBody_of_injOn`
-/

open Set Metric Topology BorderedFloer FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {n : ℕ} {W S : Set M} {a : Fin n → Circle → M}
  {l : Fin 2 → Circle → M} {j : M → EuclideanSpace ℝ (Fin 3)}

/-- Slabs at all the circles, their rims off a closed set that misses the circles. -/
private theorem exists_slabs_off (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ n W S a l) (hj : ContinuousOn j W)
    (hj' : InjOn j W) {K : Set M} (hK : IsClosed K) (hKa : ∀ i, Disjoint K (range (a i))) :
    ∃ e P, IsTameCompressionBody ((𝓡∂ 3).boundary M) φ W S a l e P ∧
      ∀ i w, ‖(w.1 : ℂ)‖ = 1 → e i w ∉ K := by
  induction n generalizing W S K with
  | zero =>
    obtain ⟨P, hP⟩ := exists_product_of_injOn hφ h hj hj'
    exact ⟨_, P, hP, fun (i : Fin 0) => i.elim0⟩
  | succ n ih =>
    have hl : IsClosed (⋃ s, range (l s)) := isClosed_iUnion_of_finite fun s =>
      (isCompact_range (h.curve_isEmbedding.2 s).1.continuous).isClosed
    have ha : IsClosed (⋃ i : Fin n, range (a i.succ)) := isClosed_iUnion_of_finite fun i =>
      (isCompact_range (h.curve_isEmbedding.1 i.succ).1.continuous).isClosed
    obtain ⟨e, he, heW, hebd, heS, heO, hea, hcut⟩ :=
      h.exists_slab hφ (h.isConnected_compl hφ) ((hK.union ha).union hl).isOpen_compl
        (by
          rintro y hy ((hy' | hy') | hy')
          · exact disjoint_left.1 (hKa 0) hy' hy
          · obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
            exact disjoint_left.1 (h.curve_disjoint.1 (Fin.succ_ne_zero i)) hi hy
          · obtain ⟨s, hs⟩ := mem_iUnion.1 hy'
            exact disjoint_left.1 (h.curve_disjoint.2.1 0 s) hy hs)
        (fun i => disjoint_left.2 fun y hy hy' => hy (.inl (.inr (mem_iUnion.2 ⟨i, hy'⟩))))
        (fun s => disjoint_left.2 fun y hy hy' => hy (.inr (mem_iUnion.2 ⟨s, hy'⟩)))
    obtain ⟨e', P, hP, hrim⟩ := ih hcut (hj.mono sdiff_subset) (hj'.mono sdiff_subset)
      (hK.union (isCompact_range he.continuous).isClosed) (fun i => disjoint_left.2 (by
        rintro y (hy | ⟨w, rfl⟩) hy'
        · exact disjoint_left.1 (hKa i.succ) hy hy'
        · exact heO w ((heS w).1 ((h.curve_isEmbedding.1 i.succ).2 hy'))
            (.inl (.inr (mem_iUnion.2 ⟨i, hy'⟩)))))
    refine ⟨Fin.cons e e', P, hP.of_cut he heW hebd heS hea
      (fun s => disjoint_left.2 ?_) (fun i w hw hw' => hrim i w hw (.inr hw')), fun i w hw => ?_⟩
    · rintro _ ⟨w, rfl⟩ hy
      exact heO w ((heS w).1 ((h.curve_isEmbedding.2 s).2 hy)) (.inr (mem_iUnion.2 ⟨s, hy⟩))
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact fun hw' => heO w hw (.inl (.inl hw'))
      · exact fun hw' => hrim i w hw (.inl hw')

/-- **A weak compression body in three-space is tame.** -/
theorem exists_isTameCompressionBody_of_injOn (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ n W S a l) (hj : ContinuousOn j W)
    (hj' : InjOn j W) : ∃ e P, IsTameCompressionBody ((𝓡∂ 3).boundary M) φ W S a l e P :=
  let ⟨e, P, hP, _⟩ := exists_slabs_off hφ h hj hj' isClosed_empty fun _ => empty_disjoint _
  ⟨e, P, hP⟩

end FurtherProofs.ContactClass.DualCore

end
