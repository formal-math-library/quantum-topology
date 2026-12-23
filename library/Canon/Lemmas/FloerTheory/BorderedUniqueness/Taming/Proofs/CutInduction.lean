/-
A tame compression body found in a body cut along a slab.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Basic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Weak

/-!
# A tame compression body from the body cut along a slab

If the body cut along a slab at the first circle is a tame compression body, with rims of its
slabs away from the first slab, then so is the body, with the slab added.

## Main results

* `FloerTheory.BorderedUniqueness.IsTameCompressionBody.of_cut`
-/

open Set Metric Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {bd W S : Set M} {φ : ℝ × ℝ → M}
  {a : Fin (n + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {e : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M}
  {e' : Fin n → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M} {P : (ℝ × ℝ) × ℝ → M}

/-- **A slab is added** to a tame compression body in the body cut along it. -/
theorem IsTameCompressionBody.of_cut (he : IsEmbedding e) (heW : range e ⊆ W)
    (hebd : Disjoint (range e) bd) (heS : ∀ w, e w ∈ S ↔ ‖(w.1 : ℂ)‖ = 1)
    (hea : e '' {w | ‖(w.1 : ℂ)‖ = 1 ∧ (w.2 : ℝ) = 0} = range (a 0))
    (hel : ∀ s, Disjoint (range e) (range (l s)))
    (h : IsTameCompressionBody bd φ (cutBody W e) (cutSurface S e) (fun i => a i.succ) l e' P)
    (hrim : ∀ i w, ‖(w.1 : ℂ)‖ = 1 → e' i w ∉ range e) :
    IsTameCompressionBody bd φ W S a l (Fin.cons e e') P := by
  have hface : ∀ w, e w ∈ cutBody W e → e w ∈ cutSurface S e := fun w hw =>
    .inr ⟨w, le_antisymm (abs_le.2 w.2.2) (not_lt.1 fun hlt => hw.2 ⟨w, hlt, rfl⟩), rfl⟩
  have hoff : ∀ i w, e' i w ∉ range e := fun i w hw => by
    obtain ⟨v, hv⟩ := hw
    have hm : e' i w ∈ cutSurface S e :=
      hv ▸ hface v (hv ▸ ((h.slab_isEmbedding i).2 (mem_range_self w)).1)
    exact hrim i w ((h.slab_mem_iff i w).1 hm) ⟨v, hv⟩
  have hcut : ∀ y ∈ cutBody W e,
      (y ∈ S ∨ ∃ w, |(w.2 : ℝ)| = 1 ∧ e w = y) ↔ y ∈ cutSurface S e := fun y hy => by
    constructor
    · rintro (hyS | hw)
      · exact .inl ⟨hyS, hy.2⟩
      · exact .inr hw
    · rintro (hyS | hw)
      · exact .inl hyS.1
      · exact .inr hw
  refine
    { slab_isEmbedding := fun i => Fin.cases ⟨he, subset_sdiff.2 ⟨heW, hebd⟩⟩
        (fun i => ⟨(h.slab_isEmbedding i).1, fun y hy =>
          ⟨((h.slab_isEmbedding i).2 hy).1.1, ((h.slab_isEmbedding i).2 hy).2⟩⟩) i
      slab_mem_iff := fun i => Fin.cases heS (fun i w => ((h.slab_mem_iff i w).symm.trans
        ⟨fun hS => hS.elim And.left fun hw => absurd (image_subset_range _ _ hw) (hoff i w),
          fun hS => .inl ⟨hS, fun hw => hoff i w (image_subset_range _ _ hw)⟩⟩).symm) i
      slab_disjoint := fun i j hne => ?_
      slab_rim := fun i => Fin.cases hea h.slab_rim i
      slab_loop := fun i => Fin.cases hel h.slab_loop i
      continuousOn := h.continuousOn
      apply_eq_iff := h.apply_eq_iff
      apply_zero := h.apply_zero
      image_eq := ?_
      top_iff := fun x r hr => ?_
      apply_axis := h.apply_axis }
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact absurd rfl hne
    · refine disjoint_left.2 fun y hy => ?_
      rintro ⟨w, rfl⟩
      exact hoff j w hy
    · refine disjoint_left.2 ?_
      rintro _ ⟨w, rfl⟩
      exact hoff i w
    · exact h.slab_disjoint fun h' => hne (congrArg Fin.succ h')
  · rw [h.image_eq]
    ext y
    simp only [cutBody, mem_sdiff, mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    tauto
  · rw [← h.top_iff x r hr]
    have hy : P (x, r) ∈ cutBody W e :=
      (h.image_eq ▸ mem_image_of_mem P (mk_mem_prod (mem_univ x) hr) :).1
    simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, ← or_assoc, hcut _ hy]

end FloerTheory.BorderedUniqueness

end
