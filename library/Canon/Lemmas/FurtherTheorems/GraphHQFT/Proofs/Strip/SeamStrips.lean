/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.PartStrips
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SeamGraph

/-!
# Strips that are cut at the boundary of a piece

The ribbon graph of a piece has boxes that are cut off from those of a larger graph.  Its strips are
those of the larger graph, cut in the middles of the coupons on the boundary of the piece.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.IsSeam.exists_stripMap`: the coordinates on the strips.
-/

open Set Function RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph)
open FurtherTheory.GraphHQFT.RibbonGraph (block stripBox)

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Δ : RibbonGraph W} {j : V.W → W.W}
  {arc : Fin Γ.arcs → Fin Δ.arcs} {coupon : Fin Γ.coupons → Fin Δ.coupons} {ι : Type}
  {tip : ι → Fin Γ.arcs × Bool} {joint : ι → Fin Δ.coupons × Bool} {tail : ι → ℝ × ℝ × ℝ → W.W}

theorem inward_lineMap (e : Bool) (t : ℝ) :
    inward e (AffineMap.lineMap (1 / 2) (level e) t) = (1 - t) / 2 := by
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  cases e <;> simp only [inward, level, cond_true, cond_false] <;> norm_num <;> ring

theorem lineMap_inward (e : Bool) (u : ℝ) :
    AffineMap.lineMap (1 / 2) (level e) (1 - 2 * inward e u) = u :=
  inward_injective e (by rw [inward_lineMap]; ring)

/-- The strip next to an end that stays an end of the piece or goes to one of its coupons. -/
theorem IsSeam.apply_cutBox_of_notMem (h : IsSeam j arc coupon tip joint tail)
    {a : Fin Γ.arcs × Bool} (ha : a ∉ range tip) {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : inward a.2 u ≤ 1 / 2) (hz : z ∈ Icc (-1 : ℝ) 1) :
    j ((h.cutBox a.1).toFun (1 / 2, u, z)) = Δ.arc (arc a.1) (1 / 2, u, z) := by
  have hm : ((1 / 2, u, z) : ℝ × ℝ × ℝ) ∈ FieldTheoryResults.SurgeryHQFT.box := ⟨by norm_num, hu, hz⟩
  have e : withHeight (h.cutBox a.1).height (1 / 2, u, z) = (1 / 2, u, z) :=
    Prod.ext rfl (Prod.ext ((h.cutBox a.1).height_of_notMem ha hu' _ _) rfl)
  rw [(h.cutBox a.1).apply hm, e, prolonged_of_mem (inward_nonneg hm)]

/-- The strip next to an end on the boundary of the piece, in the longer box. -/
theorem IsSeam.exists_prolonged_eq (h : IsSeam j arc coupon tip joint tail) (i : ι) {p : ℝ × ℝ}
    (hp : p ∈ stripBox) : ∃ w, inward (tip i).2 w ∈ Icc (-(1 / 6)) (1 / 2) ∧
      (p.1 = 0 → inward (tip i).2 w = 1 / 2) ∧ (p.1 = 1 → inward (tip i).2 w = -(1 / 6)) ∧
        block (Γ := Δ) ((arc (tip i).1, (tip i).2), false) (p.1, 0, p.2) =
          prolonged (Δ.arc (arc (tip i).1)) (h.tails (tip i).1) (1 / 2, w, p.2) := by
  let l : Δ.Leg := ⟨(joint i).1, (joint i).2, ⟨0, by rw [h.legs_joint]; simp⟩⟩
  have hl : l.tip = (arc (tip i).1, (tip i).2) := by
    simp [l, RibbonGraph.Leg.tip, h.legs_joint i]
  obtain ⟨s, ζ⟩ := p
  obtain ⟨⟨h₀, h₁⟩, hζ⟩ := hp
  simp only at h₀ h₁ hζ ⊢
  rw [← hl]
  rcases le_or_gt s (1 / 2) with hs | hs
  · have hw := inward_lineMap (tip i).2 (2 * s)
    refine ⟨AffineMap.lineMap (1 / 2) (level (tip i).2) (2 * s), ?_, ?_, ?_, ?_⟩
    · rw [hw]
      constructor <;> linarith
    · rintro rfl
      rw [hw]
      norm_num
    · intro h
      linarith
    · rw [RibbonGraph.block_zero_arm l false hs, hl]
      refine (prolonged_of_mem (inward_nonneg (p := (1 / 2, _, ζ)) ⟨by norm_num, ?_, hζ⟩)).symm
      exact (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem_Icc _)
        ⟨by linarith, by linarith⟩
  · have hw := inward_lineMap (tip i).2 (1 + (2 * s - 1) / 3)
    refine ⟨AffineMap.lineMap (1 / 2) (level (tip i).2) (1 + (2 * s - 1) / 3), ?_, ?_, ?_, ?_⟩
    · rw [hw]
      constructor <;> linarith
    · intro h
      linarith
    · rintro rfl
      rw [hw]
      norm_num
    · obtain ⟨q, rfl, e⟩ := RibbonGraph.block_zero_seat l false hs.le h₁ hζ
      have hp : (RibbonGraph.legPlace l.2.2 l.2.1).1.1 = 1 / 2 := by
        simp [RibbonGraph.legPlace, l, h.legs_joint i, FieldTheoryResults.SurgeryHQFT.portPlace]
        norm_num
      rw [prolonged_of_neg (e := (tip i).2) (p := (1 / 2, _, ζ)) (by
        rw [hw]
        linarith), h.tails_tip, h.tail_strip i _ (AffineMap.lineMap (1 / 2) (level (joint i).2)
          (2 - 2 * s)) (by rw [hw]; constructor <;> linarith)
            (by rw [hw, inward_lineMap]; ring) _ hζ, e, hp, AffineMap.lineMap_same_apply]

/-- **The strips of the piece are those of the larger graph**, cut off at its boundary. -/
theorem IsSeam.exists_stripMap (h : IsSeam j arc coupon tip joint tail) :
    ∃ A : h.graph.StripMap, (∀ a, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map a (1, ζ) = (1, ζ)) ∧
      ∀ a : Fin Γ.arcs × Bool, ∀ p ∈ stripBox,
        block (Γ := Δ) ((arc a.1, a.2), false) (p.1, 0, p.2) =
          j (block (Γ := h.graph) (a, false) ((A.map a p).1, 0, (A.map a p).2)) := by
  refine RibbonGraph.exists_stripMap (Γ := h.graph) h.isPiece.isClosedEmbedding.continuous
    h.isPiece.isClosedEmbedding.injective h.legs_eq (fun c p hp => (h.apply_couponBox hp).symm)
      (fun l u hu hl z hz => ?_) fun a ha p hp => ?_
  · refine (h.apply_cutBox_of_notMem (a := l.tip) (fun hl => ?_) hu ?_ hz).symm
    · exact (h.free_iff _).2 (.inr hl) l.1 l.2.1 (List.get_mem _ _)
    · rw [abs_le] at hl
      cases he : l.tip.2 <;> rw [he] at hl <;> norm_num [inward, level] at hl ⊢ <;> linarith
  · have hs := hp.1
    by_cases hi : a ∈ range tip
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨w, ⟨hw₀, hw₁⟩, h₀, h₁, hw⟩ := h.exists_prolonged_eq i hp
      have hE : ∀ e, (e ∈ {e | ((tip i).1, e) ∈ range tip} → -(1 / 6) ≤ inward e w) ∧
          (e ∉ {e | ((tip i).1, e) ∈ range tip} → 0 ≤ inward e w) := fun e => by
        obtain rfl | rfl : e = (tip i).2 ∨ e = !(tip i).2 := by
          cases e <;> cases (tip i).2 <;> simp
        · exact ⟨fun _ => hw₀, fun he => (he ⟨i, rfl⟩).elim⟩
        · rw [inward_not]
          exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      obtain ⟨u, hu, rfl⟩ := (h.cutBox (tip i).1).exists_height_eq (s := 1 / 2) (z := p.2)
        (by norm_num) hp.2 hE
      have hle := fun {t t' : ℝ} => (h.cutBox (tip i).1).inward_height_le_iff (s := 1 / 2)
        (z := p.2) (by norm_num) hp.2 (tip i).2 (t := t) (t' := t')
      have hh : inward (tip i).2 (1 / 2) = 1 / 2 := by cases (tip i).2 <;> norm_num [inward]
      have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have h₂ : 0 ≤ inward (tip i).2 u := inward_nonneg (p := (1 / 2, u, p.2)) ⟨hm, hu, hp.2⟩ _
      have h₃ : inward (tip i).2 u ≤ 1 / 2 := by
        rw [← hh, ← hle hu hm, CutBox.height_half, hh]
        exact hw₁
      refine ⟨1 - 2 * inward (tip i).2 u, ⟨by linarith, by linarith⟩, ?_, fun hp₀ => ?_,
        fun hp₁ => ?_⟩
      · rw [lineMap_inward, hw]
        exact ((h.cutBox (tip i).1).apply (p := (1 / 2, u, p.2)) ⟨hm, hu, hp.2⟩).symm
      · have := (hle hm hu).1 (by rw [CutBox.height_half, hh, h₀ hp₀])
        linarith
      · have := (hle hu (level_mem_Icc (tip i).2)).1 (by
          rw [h₁ hp₁, (h.cutBox (tip i).1).height_level _ ⟨i, rfl⟩])
        rw [inward_eq_zero_iff.2 rfl] at this
        linarith
    · have ha' : ¬ ∃ l : Δ.Leg, l.tip = (arc a.1, a.2) := fun hl => by
        obtain ⟨c, top, hm⟩ := RibbonGraph.exists_leg_iff.1 hl
        exact ((h.free_iff a).1 fun c top hm => ha
          (RibbonGraph.exists_leg_iff.2 ⟨c, top, hm⟩)).resolve_right hi c top hm
      refine ⟨p.1, hs, ?_, id, id⟩
      refine Eq.trans ?_ (h.apply_cutBox_of_notMem hi
        ((convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem_Icc _) hs)
        (by rw [inward_lineMap]; linarith [hs.1]) hp.2).symm
      rw [RibbonGraph.block_free ha', RibbonGraph.armBlock]
      simp

end FurtherTheorems.GraphHQFT.Thickening

end
