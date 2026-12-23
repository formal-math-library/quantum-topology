/-
Cancelling pairs of diagrams.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Rows
import Canon.Lemmas.Kirby.EmbeddedTangle.StripClosure

/-!
# Cancelling pairs of diagrams

The closure of a line of a strip is a closed component.  When its return strand passes through a
dotted unknot, whose disk nothing else meets, the two form a cancelling pair.

## Main results

* `Kirby.CubeTangle.related_cancel_pair_of_strip`: the pair may be erased from the diagram.
-/

open Set Function
open TangleB hiding strands

noncomputable section

namespace Kirby.CubeTangle

open KirbyDiagram

variable {l l' : ℕ} {A A' : Finset ℝ} {q : ℝ × ℝ → ℝ × ℝ × ℝ} {η : ℝ} {S : Set (ℝ × ℝ × ℝ)}
  {𝒟 : Set (Set (ℝ × ℝ × ℝ))} {T : MarkedStrand l 0 l' 0}

/-- One minimum is the only nested one. -/
theorem related_nestedCup_one : Related (nestedCup 1) cup :=
  (((related_id_comp _).comp (.refl _)).trans ((related_tensor_zero _).comp (.refl _))).trans
    ((related_zero_tensor cup).trans (related_id_comp cup))

/-- One maximum is the only nested one. -/
theorem related_nestedCap_one : Related (nestedCap 1) cap :=
  ((related_id_comp _).trans (related_comp_id _)).trans
    ((related_tensor_zero _).trans
      ((related_comp_id _).symm.trans ((related_zero_tensor cap).trans (related_id_comp cap))))

/-- The closure of a strand through a dotted unknot, by a nested minimum and a nested maximum. -/
theorem related_ringedClosure (h₁ : l + (1 + 1) + 0 = l + 1 + 0 + 1)
    (h₂ : l' + 1 + 0 + 1 = l' + (1 + 1) + 0) :
    Related ((((KirbyDiagram.id l).tensor (nestedCup 1)).tensor (KirbyDiagram.id 0)).comp
      (((strands h₁).comp ((T.realize 1).tensor (.ring 1))).comp ((strands h₂).comp
        (((KirbyDiagram.id l').tensor (nestedCap 1)).tensor (KirbyDiagram.id 0)))))
      T.ringedClosure := by
  have e₁ : Related ((strands h₁).comp ((T.realize 1).tensor (.ring 1)))
      ((T.realize 1).tensor (.ring 1)) := related_id_comp _
  have e₂ : Related ((((KirbyDiagram.id l).tensor (nestedCup 1)).tensor (KirbyDiagram.id 0)))
      ((KirbyDiagram.id l).tensor cup) :=
    (related_tensor_zero _).trans ((Related.refl _).tensor related_nestedCup_one)
  have e₃ : Related ((strands h₂).comp
      (((KirbyDiagram.id l').tensor (nestedCap 1)).tensor (KirbyDiagram.id 0)))
      ((KirbyDiagram.id l').tensor cap) :=
    (related_id_comp _).trans ((related_tensor_zero _).trans
      ((Related.refl _).tensor related_nestedCap_one))
  exact e₂.comp (e₁.comp e₃)

/-- The same without the strand and the dotted unknot. -/
theorem related_realize_zero (h₁ : l + (0 + 0) + 0 = l + 0 + 0 + 0)
    (h₂ : l' + 0 + 0 + 0 = l' + (0 + 0) + 0) :
    Related ((((KirbyDiagram.id l).tensor (nestedCup 0)).tensor (KirbyDiagram.id 0)).comp
      (((strands h₁).comp ((T.realize 0).tensor (.id 0))).comp ((strands h₂).comp
        (((KirbyDiagram.id l').tensor (nestedCap 0)).tensor (KirbyDiagram.id 0)))))
      (T.realize 0) := by
  have h : ∀ a, Related (((KirbyDiagram.id a).tensor (KirbyDiagram.id 0)).tensor
      (KirbyDiagram.id 0)) (KirbyDiagram.id a) := fun _ =>
    (related_tensor_zero _).trans (related_tensor_zero _)
  have e₁ : Related ((strands h₁).comp ((T.realize 0).tensor (.id 0))) (T.realize 0) :=
    (related_id_comp _).trans (related_tensor_zero _)
  have e₃ : Related ((strands h₂).comp
      (((KirbyDiagram.id l').tensor (nestedCap 0)).tensor (KirbyDiagram.id 0)))
      (KirbyDiagram.id l') := (related_id_comp _).trans (h l')
  exact ((h l).comp (e₁.comp e₃)).trans ((related_id_comp _).trans (related_comp_id _))

/-- **Cancelling pairs of diagrams**: the closure of a distinguished strand, which has a strip, is
erased together with a dotted unknot through which it passes. -/
theorem related_cancel_pair_of_strip
    (h : IsStripOf (fun n => T.realize n) A ∅ A' ∅ q η S 𝒟) (hA : AreEnds l 0 A ∅)
    (hA' : AreEnds l' 0 A' ∅) : Related T.ringedClosure (T.realize 0) := by
  have hq := h.isFlatStrip
  have hη : |(3 / 8 : ℝ) - 3 / 8| < η := by simpa using hq.pos
  -- the two Kirby tangles
  obtain ⟨R, hR⟩ := exists_isRow (X := {5 / 8}) (x := 5 / 8) (r := 1 / 4) (z := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hRc : HasClass (.ring 1) R := hasClass_ring hR (by norm_num) rfl
  obtain ⟨E, hE, hEu⟩ := exists_isPlain_strands (X := ∅) (by simp) rfl
  have hEc : HasClass (.id 0) E := hasClass_of_isPlain (w := .id 0) hE
  have hX : ∀ (B : Finset ℝ) (x : ℝ), x ∈ B.image (· / 2) ↔ 2 * x ∈ B ∨ x ∈ (∅ : Finset ℝ) :=
    fun B x => by
      rw [Finset.mem_image, or_iff_left (Finset.notMem_empty x)]
      exact ⟨fun ⟨y, hy, e⟩ => by rwa [← e, mul_div_cancel₀ _ two_ne_zero], fun h =>
        ⟨_, h, by simp⟩⟩
  obtain ⟨K', hu', hd', hc'⟩ := h.exists_closure hA hA' (U := {3 / 8}) (N := ∅) (by simpa using hη)
    (by simp) (hX A) (hX A') (P := {5 / 8}) (fun x => by
      simp only [Finset.mem_singleton, Finset.notMem_empty, or_false]
      constructor <;> intro h <;> linarith) hRc (n := 1) (m := 0) rfl rfl rfl rfl
  obtain ⟨K, hu, hd, hc⟩ := h.exists_closure hA hA' (U := ∅) (N := ∅) (by simp) (by simp) (hX A)
    (hX A') (P := ∅) (by simp) hEc (n := 0) (m := 0) rfl rfl rfl rfl
  suffices hp : K.IsPair K' from ⟨_, _, K', K, (related_ringedClosure _ _).hasClass_iff.1 hc',
    (related_realize_zero _ _).hasClass_iff.1 hc,
    .symm _ _ (.rel _ _ (Or.inr (Or.inr (Or.inl hp))))⟩
  -- their points
  obtain ⟨K₀, hK₀, hd₀, -⟩ := h.exists_hasClass ∅ (by simp)
  rw [Finset.coe_empty, empty_prod, image_empty, union_empty] at hK₀
  have hu₀ : K.undotted = outerStrands A A' ∅ ∪ stripPart '' S := by
    rw [hu, hEu]
    simp
  have hC : K'.undotted = K.undotted ∪ closedLine q (3 / 8) := by
    rw [hu', hu₀, union_assoc (outerStrands A A' ∅ ∪ stripPart '' S),
      image_returnPart_union (N := ∅) hq (by simpa using hη) hR.1 fun x => by simp; grind]
    simp
  have hdisj : Disjoint K.undotted (closedLine q (3 / 8)) :=
    hu₀ ▸ h.disjoint_closedLine hA hA' hη (by simp)
  have hd₁ : K'.disks = K.disks ∪ {returnPart '' flatDisk (5 / 8) (1 / 4) (1 / 2)} := by
    rw [hd', hd, hR.2, hE.1, image_empty, union_empty, image_singleton]
  have hm : (13 / 16, 0, 5 / 8) ∈ closedLine q (3 / 8) :=
    mem_closedLine.2 (Or.inr (Or.inl ⟨by norm_num, rfl, by norm_num, by norm_num⟩))
  refine ⟨_, hd₁.superset (Or.inr rfl), closedLine q (3 / 8),
    closedLine_mem_closedComponents hq hη K.isCompact_undotted.isClosed hdisj hC, ?_, ?_,
    (13 / 16, 0, 5 / 8), hm, Subset.antisymm ?_ ?_⟩
  · rw [hd₁, union_sdiff_cancel_right]
    rintro _ ⟨hΔ, rfl⟩
    rw [hd, hE.1, image_empty, union_empty] at hΔ
    obtain ⟨Δ, hΔ, e⟩ := hΔ
    have h1 : (13 / 16, 0, 5 / 8) ∈ stripPart '' Δ :=
      e.superset (mem_image_returnPart.2 (by norm_num [flatDisk]))
    have h2 := (subset_openBox_of_mem_disks (hd₀.superset hΔ) (mem_image_stripPart.1 h1)).2.1
    norm_num at h2
  · rw [hC]
    exact (union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.1 hdisj).le).symm
  · rintro ⟨x, y, z⟩ ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := mem_image_returnPart.1 h2
    simp only at h3 h4
    obtain rfl : z = 5 / 8 := by linarith
    have h5 : 1 / 2 < x := by nlinarith
    rw [hC, hu₀] at h1
    obtain (⟨-, h1⟩ | h1) | h1 := h1
    · norm_num at h1
    · rw [mem_image_stripPart, ← hK₀] at h1
      linarith [(K₀.fst_mem_Ioo h1).2]
    · obtain ⟨p, hp, e⟩ | ⟨rfl, rfl, -⟩ | h1 | h1 := mem_closedLine.1 h1
      · have := (hq.mem p ((mem_Ioo_of_abs_lt hq hη).2 hp)).1.2
        rw [e] at this
        simp only at this
        linarith
      · norm_num
      all_goals
        have := snd_snd_nonneg_of_mem_bentLine (by norm_num) h1
        norm_num at this
  · rintro _ rfl
    exact ⟨hC ▸ Or.inr hm, mem_image_returnPart.2 (by norm_num [flatDisk])⟩

end Kirby.CubeTangle

end
