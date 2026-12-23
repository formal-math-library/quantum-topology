/-
Every bordered diagram has a tame one with the same curves.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.BallCutWeak
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.CarriedCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Collar
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Connected
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.CutInduction
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Product
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Slab

/-!
# Taming of bordered diagrams

A weak compression body is a tame one: cut slabs at the circles one after another, each away from
the earlier ones, and what is left is the product.  With the collar of the surface this makes a
bordered diagram tame without changing its curves up to a homeomorphism of the surfaces.

## Main results

* `FloerTheory.BorderedUniqueness.IsWeakCompressionBody.exists_isTameCompressionBody`
* `FloerTheory.BorderedUniqueness.exists_isTameDiagram`
-/

open Set Metric Topology BorderedFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {n : ℕ} {W S : Set M} {l : Fin 2 → Circle → M}

/-- **Slabs at all the circles**, their rims off a closed set that misses the circles. -/
theorem IsWeakCompressionBody.exists_slabs_off {a : Fin n → Circle → M}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ n W S a l) {K : Set M} (hK : IsClosed K)
    (hKa : ∀ i, Disjoint K (range (a i))) :
    ∃ e P, IsTameCompressionBody ((𝓡∂ 3).boundary M) φ W S a l e P ∧
      ∀ i w, ‖(w.1 : ℂ)‖ = 1 → e i w ∉ K := by
  induction n generalizing W S K with
  | zero =>
    obtain ⟨P, hP⟩ := h.exists_product hφ
    exact ⟨_, P, hP, fun (i : Fin 0) => i.elim0⟩
  | succ n ih =>
    set Z : Set M := (K ∪ ⋃ i : Fin n, range (a i.succ)) ∪ ⋃ s, range (l s)
    have hZ : IsClosed Z :=
      (hK.union (isClosed_iUnion_of_finite fun (i : Fin n) =>
        (isCompact_range (h.curve_isEmbedding.1 i.succ).1.continuous).isClosed)).union
        (isClosed_iUnion_of_finite fun s =>
          (isCompact_range (h.curve_isEmbedding.2 s).1.continuous).isClosed)
    obtain ⟨e, he, heW, hebd, heS, heO, hea, hcut⟩ :=
      h.exists_slab hφ (h.isConnected_compl hφ) hZ.isOpen_compl
        (by
          rintro y hy ((hy' | hy') | hy')
          · exact disjoint_left.1 (hKa 0) hy' hy
          · obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
            exact disjoint_left.1 (h.curve_disjoint.1 (Fin.succ_ne_zero i)) hi hy
          · obtain ⟨s, hs⟩ := mem_iUnion.1 hy'
            exact disjoint_left.1 (h.curve_disjoint.2.1 0 s) hy hs)
        (fun i => disjoint_left.2 fun y hy hy' => hy (.inl (.inr (mem_iUnion.2 ⟨i, hy'⟩))))
        (fun s => disjoint_left.2 fun y hy hy' => hy (.inr (mem_iUnion.2 ⟨s, hy'⟩)))
    obtain ⟨e', P, hP, hrim⟩ := ih hcut (K := K ∪ range e)
      (hK.union (isCompact_range he.continuous).isClosed) fun i => disjoint_left.2 fun y hy hy' => by
        rcases hy with hy | ⟨w, rfl⟩
        · exact disjoint_left.1 (hKa i.succ) hy hy'
        · exact heO w ((heS w).1 ((h.curve_isEmbedding.1 i.succ).2 hy'))
            (.inl (.inr (mem_iUnion.2 ⟨i, hy'⟩)))
    refine ⟨Fin.cons e e', P, hP.of_cut he heW hebd heS hea
      (fun s => disjoint_left.2 ?_) (fun i w hw hw' => hrim i w hw (.inr hw')), fun i w hw => ?_⟩
    · rintro _ ⟨w, rfl⟩ hy
      exact heO w ((heS w).1 ((h.curve_isEmbedding.2 s).2 hy)) (.inr (mem_iUnion.2 ⟨s, hy⟩))
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact fun hw' => heO w hw (.inl (.inl hw'))
      · exact fun hw' => hrim i w hw (.inl hw')

/-- **A weak compression body is tame.** -/
theorem IsWeakCompressionBody.exists_isTameCompressionBody {a : Fin n → Circle → M}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ n W S a l) :
    ∃ e P, IsTameCompressionBody ((𝓡∂ 3).boundary M) φ W S a l e P :=
  let ⟨e, P, hP, _⟩ := h.exists_slabs_off hφ isClosed_empty fun _ => empty_disjoint _
  ⟨e, P, hP⟩

/-- **Taming.** -/
theorem exists_isTameDiagram (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) {g : ℕ}
    {C U : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
    (hd : IsBorderedDiagramOf ((𝓡∂ 3).boundary M) φ g C U a b l) :
    ∃ (C' U' : Set M) (h : ↥(C ∩ U) ≃ₜ ↥(C' ∩ U')) (a' : Fin g → Circle → M)
      (b' : Fin (g + 1) → Circle → M) (l' : Fin 2 → Circle → M),
      IsTameDiagram ((𝓡∂ 3).boundary M) φ g C' U' a' b' l' ∧
        IsCarried h a a' ∧ IsCarried h b b' ∧ IsCarried h l l' := by
  obtain ⟨C', U', h, a', b', l', B, K, D, G, hcov, hC, hU, hUbd, hcol, ⟨e, he⟩, hb, ha, hb', hl,
    hball, hW, hbW⟩ := exists_ballCut hφ hd
  obtain ⟨hda, hdal, hdl, hl1⟩ := hd.lower_disjoint
  have hl1' : l' 1 1 = l' 0 1 := by
    obtain ⟨x, hx, hx'⟩ := hl 1 1
    obtain ⟨y, hy, hy'⟩ := hl 0 1
    rw [← hx', ← hy', show x = y from Subtype.ext (hx.trans (hl1.trans hy.symm))]
  obtain ⟨e₀, P, hP⟩ := IsWeakCompressionBody.exists_isTameCompressionBody hφ
    (hball.isWeakCompressionBody hφ.continuous hφ.range_eq hφ.apply_eq_iff hW hbW
      (isOfType_inter_of_handlebody e he)
      ⟨fun i => ha.isEmbedding i (hd.lower_isEmbedding.1 i).1,
        fun s => hl.isEmbedding s (hd.lower_isEmbedding.2 s).1⟩
      ⟨fun i j hij => ha.disjoint ha (hda hij), fun i s => ha.disjoint hl (hdal i s),
        hl.inter_eq_singleton hdl, hl1'⟩
      (hl.exists_crossingChart hd.transverse.1))
  have hmem : ∀ y ∈ C', (y ∈ C' ∩ U' ↔ y ∈ U') := fun y hy => ⟨And.right, And.intro hy⟩
  have hPC : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, P (x, r) ∈ C' := fun x r hr =>
    (hP.image_eq ▸ mem_image_of_mem P (mk_mem_prod (mem_univ x) hr) :).1
  refine ⟨C', U', h, a', b', l', ⟨hcov, ⟨hC, hU⟩, hUbd, hcol, ⟨e, he⟩, hb, e₀, P,
    { hP with
      slab_mem_iff := fun i w => ?_
      top_iff := fun x r hr => ?_ }⟩, ha, hb', hl⟩
  · rw [← hmem _ ((hP.slab_isEmbedding i).2 (mem_range_self w)).1]
    exact hP.slab_mem_iff i w
  · rw [← hmem _ (hPC x r hr)]
    exact hP.top_iff x r hr

end FloerTheory.BorderedUniqueness

end
