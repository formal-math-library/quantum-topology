/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Hom

/-!
# The strands of a graph without one coupon

The strands of a graph with cut arcs are those of the graph without the coupon `D` and the strand
between `D` and the coupon next to it.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.injective_oldStrand`, `range_oldStrand`: the old
  strands.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.exists_next`: the coupon next to the erased one.
-/

open Set RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph.IsErasable

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e)

theorem injective_oldStrand : h.oldStrand.Injective :=
  Function.LeftInverse.injective h.arc_oldStrand

/-- **The old strands** are all but the one between the erased coupon and the coupon next to it. -/
theorem range_oldStrand : range h.oldStrand = {Γ.legStrand e (Γ.first D)}ᶜ := by
  refine Subset.antisymm (range_subset_iff.2 fun r => h.oldStrand_ne r) fun s hs => ?_
  obtain ⟨a, i, rfl⟩ : ∃ a i, Γ.strand a i = s :=
    ⟨s.1.1, s.1.2, Γ.strand_eq_iff.2 ⟨rfl, fun _ => rfl⟩⟩
  have ha : a ≠ cond e (Γ.above D) (Γ.first D) := by
    rintro rfl
    exact hs (h.legStrand_first i).symm
  obtain ⟨b, rfl⟩ : ∃ b, h.old b e = a := by
    cases e
    · exact ⟨h.keepArc.symm ⟨a, ha⟩, congrArg Subtype.val (h.keepArc.apply_symm_apply _)⟩
    · have ha' : Γ.perm a ≠ Γ.first D := fun h' => ha ((Γ.perm.eq_symm_apply).2 h')
      refine ⟨h.restPerm.symm (h.keepArc.symm ⟨Γ.perm a, ha'⟩), (Γ.perm.symm_apply_eq).2 ?_⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨_, h.oldStrand_strand b i⟩

open scoped Classical in
theorem prod_strand {M : Type*} [CommMonoid M] (f : Γ.Strand → M) :
    ∏ r, f r = f (Γ.legStrand e (Γ.first D)) * ∏ r, f (h.oldStrand r) := by
  rw [Fintype.prod_eq_mul_prod_compl (Γ.legStrand e (Γ.first D)), ← Finset.prod_image
    (s := Finset.univ) (g := h.oldStrand) fun r _ r' _ hr => h.injective_oldStrand hr]
  refine congrArg (_ * ·) (Finset.prod_congr (Finset.coe_injective ?_) fun _ _ => rfl)
  simp [h.range_oldStrand]

theorem old_mem_cut_iff (b : h.erase.Arc) : h.old b e ∈ Γ.cut ↔ b ∈ h.erase.cut := by
  refine ⟨fun hb => by cases e; exacts [.inl hb, .inr hb], fun hb => ?_⟩
  by_cases hb' : h.old b false = Γ.above D
  · have hn := h.notMem_cut
    have h₁ := h.old_true_of_eq hb'
    cases e
    · exact hb.resolve_right fun h' => hn (h₁ ▸ h')
    · exact hb.resolve_left fun h' => hn (hb' ▸ h')
  · have h₁ := h.old_true_of_ne hb'
    cases e <;> simpa [restCut, h₁] using hb

theorem oldStrand_fst (r : h.erase.Strand) : (h.oldStrand r).1.1 = h.old r.1.1 e :=
  (Γ.strand_eq_iff.1 (rfl : _ = h.oldStrand r)).1.symm

theorem oldStrand_mem_cut_iff (r : h.erase.Strand) :
    (h.oldStrand r).1.1 ∈ Γ.cut ↔ r.1.1 ∈ h.erase.cut := by
  rw [oldStrand_fst, old_mem_cut_iff]

theorem oldStrand_snd (r : h.erase.Strand) : (h.oldStrand r).1.2 = r.1.2 := by
  by_cases hr : r.1.1 ∈ h.erase.cut
  · exact ((Γ.strand_eq_iff.1 (rfl : _ = h.oldStrand r)).2 ((h.old_mem_cut_iff _).2 hr)).symm
  · have h₁ := fun h' => hr (r.2 h')
    have h₂ := fun h' => (mt (h.oldStrand_mem_cut_iff r).1 hr) ((h.oldStrand r).2 h')
    exact (Bool.eq_false_iff.2 h₂).trans (Bool.eq_false_iff.2 h₁).symm

include h in
theorem legStrand_first_notMem_cut : (Γ.legStrand e (Γ.first D)).1.1 ∉ Γ.cut := by
  rw [h.legStrand_first false, ← (Γ.strand_eq_iff.1 rfl).1]
  exact h.notMem_cut

include h in
theorem legStrand_first_ne : Γ.legStrand (!e) (Γ.first D) ≠ Γ.legStrand e (Γ.first D) := by
  have key : Γ.legStrand true (Γ.first D) ≠ Γ.legStrand false (Γ.first D) := fun h' =>
    h.above_ne ((Γ.strand_eq_iff.1 h').1.trans (Γ.strand_eq_iff.1 rfl).1.symm)
  cases e
  exacts [key, key.symm]

/-- **The coupon next to the erased one**, at the other end of the strand that is not cut. -/
theorem exists_next : ∃ (c : Fin h.erase.coupons) (i : Fin (h.erase.size c)),
    Γ.legStrand (!e) ⟨Γ.keep D c, i⟩ = Γ.legStrand e (Γ.first D) ∧
      ∀ c' ≠ c, ∀ i', Γ.legStrand (!e) ⟨Γ.keep D c', i'⟩ ≠ Γ.legStrand e (Γ.first D) := by
  obtain ⟨⟨c₀, i⟩, hs⟩ := (Γ.exists_legStrand_iff (r := Γ.legStrand e (Γ.first D)) (e := e)).2
    fun h' => (h.legStrand_first_notMem_cut h').elim
  have ha : c₀ ≠ D := fun ha => h.legStrand_first_ne (h.eq_first (a := ⟨c₀, i⟩) ha ▸ hs)
  obtain ⟨c, hc⟩ := (Γ.keep D).surjective ⟨c₀, ha⟩
  obtain rfl : (Γ.keep D c : Fin Γ.coupons) = c₀ := congrArg Subtype.val hc
  exact ⟨c, i, hs, fun c' hc' i' h' => hc' ((Γ.keep D).injective (Subtype.ext (congrArg Sigma.fst
    (Γ.toUpright.injective_leg _ (h'.trans hs.symm)))))⟩

end FurtherTheorems.GraphHQFT.CutGraph.IsErasable

end
