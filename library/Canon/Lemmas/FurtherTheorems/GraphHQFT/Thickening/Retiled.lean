/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.ImageGraph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CouponStep
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileDiffeo

/-!
# Ribbon graphs with given ends

The square across the end of an arc on the boundary can be chosen, within the same strata.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_retiled`: the ribbon graph with given squares.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick face subBox level_false level_true)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2}

/-- The half of a box that contains the level `e`. -/
def endHalf (e : Bool) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  subBox 0 1 (level e / 2) (1 / 2)

theorem endHalf_level (e : Bool) (s z : ℝ) : endHalf e (s, level e, z) = (s, level e, z) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [endHalf, subBox] <;> ring

theorem face_endHalf (f : ℝ × ℝ × ℝ → W.W) (e : Bool) : face (f ∘ endHalf e) e = face f e :=
  funext fun _ => congrArg f (endHalf_level _ _ _)

/-- The half of a thick box at a level on the boundary is one, with this level there. -/
theorem isThick_endHalf {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W F f) {e : Bool}
    (he : e ∈ F) : IsThick W {e} (f ∘ endHalf e) := by
  refine hf.comp_subBox (V := {p | p.2.1 ∈ Ioo (-1 : ℝ) 2}) (by norm_num) ?_
    (isOpen_Ioo.preimage (by fun_prop)) ?_ ?_
  · rintro p ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h₅⟩ <;> cases e <;> simp only [subBox, level] <;> norm_num <;>
      linarith
  · exact fun p hp => ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
  · rintro p ⟨⟨h₁, h₂⟩, hp₀, hp₁⟩
    cases e
    · have h₃ : 0 ≤ p.2.1 := hp₀ rfl
      refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ?_⟩ <;>
        simp only [subBox, Bool.exists_bool, level_false, level_true, mem_singleton_iff, he,
          true_and, reduceCtorEq, false_and, or_false]
      · linarith
      · linarith
      · exact ⟨fun h => by rcases h with h | ⟨-, h⟩ <;> linarith, fun h => .inl (by linarith)⟩
    · have h₃ : p.2.1 ≤ 1 := hp₁ rfl
      refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ?_⟩ <;>
        simp only [subBox, Bool.exists_bool, level_false, level_true, mem_singleton_iff, he,
          true_and, reduceCtorEq, false_and, false_or]
      · linarith
      · linarith
      · exact ⟨fun h => by rcases h with ⟨-, h⟩ | h <;> linarith, fun h => .inr (by linarith)⟩

/-- The squares at different ends of arcs are disjoint. -/
theorem disjoint_endHalf (Γ : RibbonGraph W) {a b : Fin Γ.arcs × Bool} (hab : a ≠ b) :
    Disjoint (face (Γ.arc a.1 ∘ endHalf a.2) a.2 '' tile)
      (face (Γ.arc b.1 ∘ endHalf b.2) b.2 '' tile) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
  have h₁ : Γ.arc b.1 (q' 0, level b.2, q' 1) = Γ.arc a.1 (q 0, level a.2, q 1) := by
    rw [← endHalf_level, ← endHalf_level a.2]
    exact h
  by_cases hr : a.1 = b.1
  · rw [← hr] at h₁
    have h₂ : level b.2 = level a.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((Γ.isThick_arc _).injOn_box (mem_box_of_tile _ hq') (mem_box_of_tile _ hq) h₁)
    refine hab (Prod.ext hr ?_)
    revert h₂
    cases a.2 <;> cases b.2 <;> simp [level]
  · exact disjoint_left.1 (Γ.arc_disjoint _ _ hr) (mem_image_of_mem _ (mem_box_of_tile _ hq))
      ⟨_, mem_box_of_tile _ hq', h₁⟩

/-- **A diffeomorphism that keeps the strata of a ribbon graph** gives another one with the same
strata. -/
theorem exists_image_sameStrata (Γ : RibbonGraph W) (Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W)
    (hΦ : W.orientation.IsPreserving W.orientation Φ)
    (hc : ∀ c, ∀ p ∈ box, ∀ᶠ w in 𝓝 (Γ.coupon c p), Φ w = w)
    (ha : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, Φ (Γ.arc r (mid t)) = Γ.arc r (mid t) ∧
      SameRay ℝ (speed fun z => Γ.arc r (1 / 2, t, z))
        (speed fun z => Φ (Γ.arc r (1 / 2, t, z)))) :
    ∃ (Γ' : RibbonGraph W) (h : SameStrata Γ Γ'), (∀ r, (h.arc r : ℕ) = r) ∧
      (∀ c, (h.coupon c : ℕ) = c) ∧ (∀ c, Γ'.coupon (h.coupon c) = Φ ∘ Γ.coupon c) ∧
      ∀ r, Γ'.arc (h.arc r) = Φ ∘ Γ.arc r := by
  let Γ' : RibbonGraph W := {
    arcs := Γ.arcs
    coupons := Γ.coupons
    legs := Γ.legs
    arc := fun r => Φ ∘ Γ.arc r
    coupon := fun c => Φ ∘ Γ.coupon c
    isThick_arc := fun r => isThick_diffeomorph_comp Φ hΦ (Γ.isThick_arc r)
    isThick_coupon := fun c => isThick_diffeomorph_comp Φ hΦ (Γ.isThick_coupon c)
    arc_eq_coupon := fun c top i => by
      obtain ⟨δ, hδ, h⟩ := Γ.arc_eq_coupon c top i
      exact ⟨δ, hδ, fun s hs z hz t ht => congrArg Φ (h s hs z hz t ht)⟩
    coupon_disjoint := fun c c' h => by
      rw [image_comp, image_comp]
      exact (disjoint_image_iff Φ.injective).2 (Γ.coupon_disjoint c c' h)
    arc_disjoint := fun r r' h => by
      rw [image_comp, image_comp]
      exact (disjoint_image_iff Φ.injective).2 (Γ.arc_disjoint r r' h)
    arc_coupon := fun r c p hp q hq h => Γ.arc_coupon r c p hp q hq (Φ.injective h)
    end_notMem := fun r e h hm => Γ.end_notMem r e h ((ha r _ (level_mem_Icc e)).1 ▸ hm) }
  refine ⟨Γ', {
    arc := Equiv.refl _
    coupon := Equiv.refl _
    legs_eq := fun c top => (List.map_id _).symm
    image_coupon := fun c => ?_
    coupon_eq := fun c x hx y hy h => ?_
    image_arc := fun r => ?_
    arc_eq := fun r t ht t' ht' h => ?_ }, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · refine image_congr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hc c _ (sheet_mem_box hx)).self_of_nhds.symm
  · have h₁ : Γ.coupon c (sheet x) = Γ.coupon c (sheet y) :=
      h.trans (hc c _ (sheet_mem_box hy)).self_of_nhds
    have h₂ := (Γ.isThick_coupon c).injOn_box (sheet_mem_box hx) (sheet_mem_box hy) h₁
    obtain rfl : x = y := Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h₂)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₂)
    refine ⟨fun b => Iff.rfl, ?_⟩
    show SameRay ℝ _ (speed fun z => Φ (Γ.coupon c (x.1, x.2, z)))
    rw [speed_congr (Γ.isThick_coupon c) (s := x.1) (t := x.2) (sheet_mem_box hx)
      (hc c _ (sheet_mem_box hx))]
  · refine image_congr ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (ha r t ht).1.symm
  · have h₁ := (Γ.isThick_arc r).injOn_box (mid_mem_box ht) (mid_mem_box ht')
      (h.trans (ha r t' ht').1)
    obtain rfl : t = t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₁
    exact ⟨fun b => Iff.rfl, (ha r t ht).2⟩

/-- **Every ribbon graph can be given other squares at its ends.**  The new squares are those of
thick boxes `T`, with the same middles and the same direction of the framing there, and they agree
near the unit square.  Arcs change only near these ends. -/
theorem exists_retiled (Γ : RibbonGraph W) (T : Fin Γ.arcs × Bool → ℝ × ℝ × ℝ → W.W)
    (hT : ∀ a, (∀ c top, a ∉ Γ.legs c top) → IsThick W {a.2} (T a))
    (hm : ∀ a, (∀ c top, a ∉ Γ.legs c top) →
      T a (mid (level a.2)) = Γ.arc a.1 (mid (level a.2)))
    (hf : ∀ a, (∀ c top, a ∉ Γ.legs c top) →
      SameRay ℝ (speed fun z => Γ.arc a.1 (1 / 2, level a.2, z))
        (speed fun z => T a (1 / 2, level a.2, z)))
    (hd : ∀ a b, (∀ c top, a ∉ Γ.legs c top) → (∀ c top, b ∉ Γ.legs c top) → a ≠ b →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (-1 : ℝ) 1,
        T a (s, level a.2, z) ≠ T b (s', level b.2, z')) :
    ∃ (Γ' : RibbonGraph W) (h : SameStrata Γ Γ'), (∀ r, (h.arc r : ℕ) = r) ∧
      (∀ c, (h.coupon c : ℕ) = c) ∧ (∀ c, EqOn (Γ'.coupon (h.coupon c)) (Γ.coupon c) box) ∧
      (∀ r, ∀ p ∈ box, (∀ e, (∀ c top, (r, e) ∉ Γ.legs c top) → 1 / 4 ≤ |p.2.1 - level e|) →
        Γ'.arc (h.arc r) p = Γ.arc r p) ∧
      ∀ r e, (∀ c top, (r, e) ∉ Γ.legs c top) →
        ∀ᶠ q : ℝ × ℝ in 𝓝ˢ (Icc 0 1 ×ˢ Icc (-1) 1),
          Γ'.arc (h.arc r) (q.1, level e, q.2) = T (r, e) (q.1, level e, q.2) := by
  let ι : Type := {a : Fin Γ.arcs × Bool // ∀ c top, a ∉ Γ.legs c top}
  let A : ι → ℝ × ℝ × ℝ → W.W := fun a => Γ.arc a.1.1 ∘ endHalf a.1.2
  have hA : ∀ a : ι, IsThick W {a.1.2} (A a) := fun a => isThick_endHalf (Γ.isThick_arc _) a.2
  have hAl : ∀ (a : ι) s z, A a (s, level a.1.2, z) = Γ.arc a.1.1 (s, level a.1.2, z) :=
    fun a s z => congrArg (Γ.arc a.1.1) (endHalf_level _ _ _)
  -- the part that stays
  set S : Fin Γ.arcs → Set (ℝ × ℝ × ℝ) := fun r => box ∩ {p | ∀ e,
    (∀ c top, (r, e) ∉ Γ.legs c top) → 1 / 4 ≤ |p.2.1 - level e|} with hS
  set K : Set W.W := (⋃ c, Γ.coupon c '' box) ∪ ⋃ r, Γ.arc r '' S r with hK
  have hKc : IsClosed K := (isClosed_iUnion_of_finite fun c => isClosed_image_of_isThick
      (Γ.isThick_coupon c) isCompact_box.isClosed subset_rfl).union
    (isClosed_iUnion_of_finite fun r => isClosed_image_of_isThick (Γ.isThick_arc r) (by
      simp only [hS, ofPred_forall]
      exact isCompact_box.isClosed.inter (isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop))) inter_subset_left)
  have hKb : Disjoint K ((𝓡∂ (2 + 1)).boundary W.W) := by
    refine disjoint_left.2 fun w hw hb => ?_
    rcases hw with hw | hw
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
      obtain ⟨_, h, -⟩ := (H p ⟨hU hp, box_subset_within _ hp⟩).2.1.1 hb
      exact h
    · obtain ⟨r, p, hp, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
      obtain ⟨e, he, h⟩ := (H p ⟨hU hp.1, box_subset_within _ hp.1⟩).2.1.1 hb
      have h₁ : 1 / 4 ≤ |p.2.1 - level e| := hp.2 e he
      rw [h, sub_self, abs_zero] at h₁
      norm_num at h₁
  have hAd : Pairwise fun a b : ι =>
      Disjoint (face (A a) a.1.2 '' tile) (face (A b) b.1.2 '' tile) := fun a b hab =>
    disjoint_endHalf Γ fun h => hab (Subtype.ext h)
  have hTd : Pairwise fun a b : ι =>
      Disjoint (face (T a.1) a.1.2 '' tile) (face (T b.1) b.1.2 '' tile) := fun a b hab => by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    exact hd a.1 b.1 a.2 b.2 (fun h => hab (Subtype.ext h)) _ hq.1 _ hq.2 _ hq'.1 _ hq'.2 h.symm
  obtain ⟨Φ, hΦ, hΦK, hΦT, hΦm⟩ := exists_diffeo_tiles (e := fun a : ι => a.1.2) hA
    (fun a => hT a.1 a.2) (fun a => (hAl a _ _).trans (hm a.1 a.2).symm)
    (fun a => by simpa only [hAl] using hf a.1 a.2) hAd hTd hKc hKb
  have hΦw : ∀ w ∈ K, ∀ᶠ w' in 𝓝 w, Φ w' = w' := fun w hw => hΦK.filter_mono (nhds_le_nhdsSet hw)
  have hKcp : ∀ c, ∀ p ∈ box, Γ.coupon c p ∈ K := fun c p hp =>
    Or.inl (mem_iUnion.2 ⟨c, p, hp, rfl⟩)
  have hKa : ∀ r, ∀ p ∈ box, (∀ e, (∀ c top, (r, e) ∉ Γ.legs c top) → 1 / 4 ≤ |p.2.1 - level e|) →
      Γ.arc r p ∈ K := fun r p hp h => Or.inr (mem_iUnion.2 ⟨r, p, ⟨hp, h⟩, rfl⟩)
  obtain ⟨Γ', h, h₁, h₂, h₃, h₄⟩ := exists_image_sameStrata Γ Φ hΦ
    (fun c p hp => hΦw _ (hKcp c p hp)) fun r t ht => by
      by_cases H : ∀ e, (∀ c top, (r, e) ∉ Γ.legs c top) → 1 / 4 ≤ |t - level e|
      · have h := hΦw _ (hKa r (mid t) (mid_mem_box ht) H)
        exact ⟨h.self_of_nhds, by rw [speed_congr (Γ.isThick_arc r) (mid_mem_box ht) h]⟩
      · push Not at H
        obtain ⟨e, he, H⟩ := H
        have hA' : ∀ z, A ⟨(r, e), he⟩ (1 / 2, 2 * t - level e, z) = Γ.arc r (1 / 2, t, z) :=
          fun z => congrArg (Γ.arc r) (Prod.ext (by simp [endHalf, subBox])
            (Prod.ext (by simp only [endHalf, subBox]; ring) rfl))
        have h := hΦm ⟨(r, e), he⟩ (2 * t - level e) (by
          obtain ⟨h₁, h₂⟩ := abs_lt.1 H
          obtain ⟨h₃, h₄⟩ := ht
          cases e <;> simp only [level_false, level_true] at h₁ h₂ ⊢ <;> constructor <;> linarith)
        simpa only [mid, hA'] using h
  refine ⟨Γ', h, h₁, h₂, fun c p hp => ?_, fun r p hp H => ?_, fun r e he => ?_⟩
  · rw [h₃]
    exact (hΦw _ (hKcp c p hp)).self_of_nhds
  · rw [h₄]
    exact (hΦw _ (hKa r p hp H)).self_of_nhds
  · have hc : Continuous fun q : ℝ × ℝ => !₂[q.1, q.2] := by fun_prop
    rw [h₄]
    have ht : MapsTo (fun q : ℝ × ℝ => !₂[q.1, q.2]) (Icc 0 1 ×ˢ Icc (-1) 1) tile := fun q hq => hq
    exact ((hc.tendsto_nhdsSet ht).eventually (hΦT ⟨(r, e), he⟩)).mono fun q hq =>
      (congrArg Φ (hAl ⟨(r, e), he⟩ q.1 q.2).symm).trans hq

end FurtherTheorems.GraphHQFT.Thickening

end
