/-
The spines of the boxes of arcs are disjoint.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.ArcBox
import Canon.Lemmas.FurtherProofs.Exterior.BoxChart

/-!
# The spines of the boxes of arcs

The spine of the box of an arc is its middle line with the squares at the attached ends.  The boxes
of arcs embed the spines disjointly.

## Main results

* `FurtherTheory.GraphHQFT.FramedGraph.IsArcBox.eq_of_spine`: the spines are embedded disjointly.
-/

open Set RibbonGraphB
open HQFTExterior (portPlace_inj)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ}
  {F : κ → ℝ × ℝ × ℝ → W.W} {legs : κ → Bool → List (ι × Bool)}

/-- A point on a base of a coupon is in at most one arc, at one place. -/
theorem eq_of_joint_eq {l : Bool → List (ι × Bool)} {top top' : Bool} {i : Fin (l top).length}
    {i' : Fin (l top').length} {x x' : ι × Bool} (hi : (l top).get i = x)
    (hi' : (l top').get i' = x') {s s' z z' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : joint (l top).length i x.2 top s 0 z =
      joint (l top').length i' x'.2 top' s' 0 z') : x = x' ∧ s = s' ∧ z = z' := by
  have hsub : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨by linarith [h.2], by linarith [h.1]⟩
  have hj : ∀ {n i : ℕ} {e top : Bool} {s z : ℝ}, joint n i e top s 0 z =
      (portPlace n i (if e = top then 1 - s else s), level top, z) := by
    intro n i e top s z
    unfold joint
    split_ifs <;> simp
  rw [hj, hj, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h, ht, hz⟩ := h
  obtain rfl : top = top' := by
    cases top <;> cases top' <;> simp [level] at ht ⊢
  obtain ⟨rfl, he⟩ := portPlace_inj (by split_ifs <;> [exact hsub hs; exact hs])
    (by split_ifs <;> [exact hsub hs'; exact hs']) h
  obtain rfl := hi.symm.trans hi'
  refine ⟨rfl, ?_, hz⟩
  split_ifs at he
  · linarith
  · exact he

namespace IsArcBox

variable {r r' : ι} {T T' : ℝ × ℝ × ℝ → W.W} {p p' : ℝ × ℝ × ℝ}

/-- The squares at the attached ends are in the boxes of the coupons. -/
theorem exists_apply_eq_joint (hT : Ω.IsArcBox F legs r T) {e : Bool}
    (he : e ∈ (freeEnds legs r)ᶜ) : ∃ c top, ∃ i : Fin (legs c top).length,
      (legs c top).get i = (r, e) ∧ ∀ p : ℝ × ℝ × ℝ, p.2.1 = level e →
        T p = F c (joint (legs c top).length i e top p.1 0 p.2.2) := by
  simp only [freeEnds, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at he
  obtain ⟨c, top, he⟩ := he
  obtain ⟨i, hi⟩ := List.get_of_mem he
  obtain ⟨δ, hδ, h⟩ := hT.eq_coupon c top i e hi
  refine ⟨c, top, i, hi, fun p hp => ?_⟩
  rw [h p (by rwa [hp, sub_self, abs_zero]), hp, sub_self]

/-- The points of the spine in the box of a coupon are those of the squares. -/
theorem mem_square_iff (h : Ω.IsThickNormal F legs) (hT : Ω.IsArcBox F legs r T)
    (hp : p ∈ spine (freeEnds legs r)ᶜ) : (∃ c, ∃ q ∈ box, T p = F c q) ↔
      ∃ e ∈ (freeEnds legs r)ᶜ, p ∈ Icc (0 : ℝ) 1 ×ˢ {level e} ×ˢ Icc (-1 : ℝ) 1 := by
  refine ⟨fun ⟨c, q, hq, he⟩ => ?_, fun ⟨e, he, hp⟩ => ?_⟩
  · rcases hp with ⟨h1 : p.1 = 1 / 2, h2, h3 : p.2.2 = 0⟩ | hp
    · rw [show p = (1 / 2, p.2.1, 0) from Prod.ext h1 (Prod.ext rfl h3), hT.apply_line _ h2] at he
      obtain ⟨e, top, he, ht⟩ := h.arc_mem r (1 - p.2.1) ⟨by linarith [h2.2], by linarith [h2.1]⟩ c
        q hq he
      refine ⟨e, fun h => h c top he, ?_, (by linarith : p.2.1 = level e), ?_⟩
      · rw [h1]
        norm_num
      · rw [h3]
        norm_num
    · simp only [mem_iUnion, exists_prop] at hp
      exact hp
  · obtain ⟨c, top, i, -, hc⟩ := hT.exists_apply_eq_joint he
    exact ⟨c, _, RibbonGraph.joint_mem i e top hp.1 hp.2.2, hc p hp.2.1⟩

/-- The squares at the attached ends are embedded disjointly. -/
theorem eq_of_square (h : Ω.IsThickNormal F legs) (hT : Ω.IsArcBox F legs r T)
    (hT' : Ω.IsArcBox F legs r' T') {e e' : Bool} (he : e ∈ (freeEnds legs r)ᶜ)
    (he' : e' ∈ (freeEnds legs r')ᶜ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ {level e} ×ˢ Icc (-1 : ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ {level e'} ×ˢ Icc (-1 : ℝ) 1) (heq : T p = T' p') :
    r = r' ∧ p = p' := by
  obtain ⟨c, top, i, hi, hc⟩ := hT.exists_apply_eq_joint he
  obtain ⟨c', top', i', hi', hc'⟩ := hT'.exists_apply_eq_joint he'
  obtain ⟨hs, hl, hz⟩ := hp
  obtain ⟨hs', hl', hz'⟩ := hp'
  rw [hc p hl, hc' p' hl'] at heq
  have hb := RibbonGraph.joint_mem i e top hs hz
  have hb' := RibbonGraph.joint_mem i' e' top' hs' hz'
  obtain rfl : c = c' := by
    by_contra hcc
    exact (h.disjoint c c' hcc).ne_of_mem (mem_image_of_mem _ hb) (mem_image_of_mem _ hb') heq
  obtain ⟨U, -, hU, -, hinj, -⟩ := h.isThick c
  have hw : ∀ {q}, q ∈ box → q ∈ U ∩ within ∅ := fun hq => ⟨hU hq, by simp [within]⟩
  obtain ⟨h1, h2, h3⟩ := eq_of_joint_eq hi hi' hs hs' (hinj (hw hb) (hw hb') heq)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  exact ⟨rfl, Prod.ext h2 (Prod.ext (hl.trans hl'.symm) h3)⟩

/-- **The boxes of arcs embed the spines disjointly.** -/
theorem eq_of_spine (h : Ω.IsThickNormal F legs) (hT : Ω.IsArcBox F legs r T)
    (hT' : Ω.IsArcBox F legs r' T') (hp : p ∈ spine (freeEnds legs r)ᶜ)
    (hp' : p' ∈ spine (freeEnds legs r')ᶜ) (he : T p = T' p') : r = r' ∧ p = p' := by
  have hsq := hT.mem_square_iff h hp
  have hsq' := hT'.mem_square_iff h hp'
  rw [← he, hsq] at hsq'
  by_cases hc : ∃ e ∈ (freeEnds legs r)ᶜ, p ∈ Icc (0 : ℝ) 1 ×ˢ {level e} ×ˢ Icc (-1 : ℝ) 1
  · obtain ⟨e', hfe', hs'⟩ := hsq'.1 hc
    obtain ⟨e, hfe, hs⟩ := hc
    exact eq_of_square h hT hT' hfe hfe' hs hs' he
  · have hc' := mt hsq'.2 hc
    simp only [spine, mem_union, mem_iUnion, exists_prop, hc, hc', or_false] at hp hp'
    obtain ⟨h1 : p.1 = 1 / 2, h2, h3 : p.2.2 = 0⟩ := hp
    obtain ⟨h1' : p'.1 = 1 / 2, h2', h3' : p'.2.2 = 0⟩ := hp'
    rw [show p = (1 / 2, p.2.1, 0) from Prod.ext h1 (Prod.ext rfl h3), hT.apply_line _ h2,
      show p' = (1 / 2, p'.2.1, 0) from Prod.ext h1' (Prod.ext rfl h3'), hT'.apply_line _ h2'] at he
    have h4 := Ω.arc_injective r r' _ ⟨by linarith [h2.2], by linarith [h2.1]⟩ _
      ⟨by linarith [h2'.2], by linarith [h2'.1]⟩ he
    exact ⟨h4.1, Prod.ext (h1.trans h1'.symm) (Prod.ext (by linarith [h4.2]) (h3.trans h3'.symm))⟩

end IsArcBox

end FurtherTheory.GraphHQFT.FramedGraph
