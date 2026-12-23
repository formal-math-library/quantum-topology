/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Edge
import Canon.Lemmas.FurtherProofs.Exterior.BodyFrontier

/-!
# The belt of a box

The belt runs around the standard box at half its height.  Without the middle of its right or its
left side it is simply connected.

## Main definitions

* `FurtherTheory.GraphHQFT.belt`

## Main results

* `FurtherTheory.GraphHQFT.isSimplyConnected_image_belt`
-/

open Set Topology RibbonGraphB
open HQFTExterior (arcOuter)
open FieldTheoryResults.SurgeryHQFT (box)

noncomputable section

/-- **An arc without its ends** is simply connected, also if the ends are one point. -/
theorem isSimplyConnected_image_Ioo {E : Type*} [TopologicalSpace E] [T2Space E] {f : ℝ → E}
    {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hi : ∀ s ∈ Ioo a b, ∀ t ∈ Icc a b, f s = f t → s = t) : IsSimplyConnected (f '' Ioo a b) := by
  let S := f '' Ioo a b
  let F : Icc a b → E := fun t => f t
  have hF : Continuous F := hf.domRestrict
  have hm : ∀ t : Icc a b, F t ∈ S ↔ t.1 ∈ Ioo a b := fun t =>
    ⟨fun ⟨s, hs, e⟩ => hi s hs t t.2 e ▸ hs, mem_image_of_mem f⟩
  have hc : IsClosedEmbedding (S.restrictPreimage F) := .of_continuous_injective_isClosedMap
    hF.restrictPreimage (fun s t e => Subtype.ext (Subtype.ext
      (hi _ ((hm _).1 s.2) _ t.1.2 (congrArg Subtype.val e)))) (hF.isClosedMap.restrictPreimage S)
  have hs : IsSimplyConnected (F ⁻¹' S) := by
    have : Subtype.val '' (F ⁻¹' S) = Ioo a b := Subset.antisymm
      (image_subset_iff.2 fun t ht => (hm t).1 ht)
        fun t ht => ⟨⟨t, Ioo_subset_Icc_self ht⟩, (hm _).2 ht, rfl⟩
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, this]
    have := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
    exact inferInstanceAs (SimplyConnectedSpace (Ioo a b))
  have := hs.simplyConnectedSpace
  have hr : Function.Surjective (S.restrictPreimage F) := by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨⟨t, Ioo_subset_Icc_self ht⟩, mem_image_of_mem f ht⟩, rfl⟩
  exact (hc.isEmbedding.toHomeomorphOfSurjective hr).symm.toHomotopyEquiv.simplyConnectedSpace

namespace FurtherTheory.GraphHQFT

/-- **The belt** of the standard box at half its height, without the middle of its right (`true`) or
its left side. -/
def belt (right : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ arcOuter ∧ p.2.1 = 1 / 2 ∧ (p.2.2 ≠ 0 ∨ p.1 ≠ level right)}

/-- The ends of the edge of the square are the middle of its opposite side. -/
theorem edgePoint_ends (top : Bool) : edgePoint top (-3 / 2) = (1 / 2, level !top) ∧
    edgePoint top (5 / 2) = (1 / 2, level !top) := by
  rw [edgePoint_of_le_neg_one top (by norm_num), edgePoint_of_two_le top (by norm_num)]
  norm_num

theorem edgePoint_mem_arcOuter {top : Bool} {t : ℝ} (ht : t ∈ Icc (-3 / 2 : ℝ) (5 / 2)) :
    (((edgePoint top t).2, 1 / 2, 2 * (edgePoint top t).1 - 1) : ℝ × ℝ × ℝ) ∈ arcOuter := by
  have hd := dist_edgePoint top ht
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  have hm : ∀ {a : ℝ}, |a - 1 / 2| = 1 / 2 → a = 0 ∨ a = 1 := fun h =>
    ((abs_eq (by norm_num)).1 h).symm.imp (fun h => by linarith) fun h => by linarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 ((le_max_left _ _).trans_eq hd)
  obtain ⟨h₃, h₄⟩ := abs_le.1 ((le_max_right _ _).trans_eq hd)
  refine ⟨⟨⟨by linarith, by linarith⟩, by norm_num, by linarith, by linarith⟩, ?_⟩
  rcases max_choice |(edgePoint top t).1 - 1 / 2| |(edgePoint top t).2 - 1 / 2| with h | h
  · rcases hm (h.symm.trans hd) with h | h
    · exact .inr (.inr (.inl (by norm_num [h])))
    · exact .inr (.inr (.inr (by norm_num [h])))
  · exact (hm (h.symm.trans hd)).imp_right .inl

/-- The belt as a curve. -/
theorem image_edgePoint (right : Bool) : (fun t => (((edgePoint (!right) t).2, 1 / 2,
    2 * (edgePoint (!right) t).1 - 1) : ℝ × ℝ × ℝ)) '' Ioo (-3 / 2) (5 / 2) = belt right := by
  obtain ⟨e₀, e₁⟩ := edgePoint_ends (!right)
  rw [Bool.not_not] at e₀ e₁
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨edgePoint_mem_arcOuter (Ioo_subset_Icc_self ht), rfl, ?_⟩
    by_contra! h
    have e : edgePoint (!right) t = edgePoint (!right) (-3 / 2) :=
      (Prod.ext (by linarith [h.1]) h.2).trans e₀.symm
    rcases edgePoint_injective (Ioo_subset_Icc_self ht) (by norm_num) e with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [ht.1.ne' h, ht.1.ne' h, ht.2.ne h]
  · rintro ⟨x, _, z⟩ ⟨⟨⟨hx, -, hz⟩, ho⟩, rfl, hm⟩
    have hq : dist (((z + 1) / 2, x) : ℝ × ℝ) (1 / 2, 1 / 2) = 1 / 2 := by
      have hx' : |x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hz' : |(z + 1) / 2 - 1 / 2| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine le_antisymm (max_le hz' hx') ?_
      rcases ho with rfl | rfl | rfl | rfl
      · exact le_max_of_le_right (by norm_num)
      · exact le_max_of_le_right (by norm_num)
      · exact le_max_of_le_left (by norm_num)
      · exact le_max_of_le_left (by norm_num)
    obtain ⟨u, hu, e, -⟩ := exists_edgePoint (!right) hq
    have hne : edgePoint (!right) u ≠ (1 / 2, level right) := by
      rw [e]
      intro h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact hm.elim (fun h => h (by linarith)) fun h => h h₂
    refine ⟨u, ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩, ?_⟩
    · rintro rfl
      exact hne e₀
    · rintro rfl
      exact hne e₁
    · simp only [e]
      ring_nf

/-- **The belt is simply connected** in the image of the box. -/
theorem isSimplyConnected_image_belt {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : ℝ × ℝ × ℝ → Y} (hf : ContinuousOn f box) (hi : InjOn f box) (right : Bool) :
    IsSimplyConnected (f '' belt right) := by
  rw [← image_edgePoint, image_image]
  refine isSimplyConnected_image_Ioo (by norm_num) ?_ fun s hs t ht e => ?_
  · have := continuous_edgePoint !right
    exact hf.comp (Continuous.continuousOn (by fun_prop)) fun t ht => (edgePoint_mem_arcOuter ht).1
  · have e := hi (edgePoint_mem_arcOuter (Ioo_subset_Icc_self hs)).1 (edgePoint_mem_arcOuter ht).1 e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg (fun p => p.2.2) e
    rcases edgePoint_injective (Ioo_subset_Icc_self hs) ht
      (Prod.ext (by simpa using e₂) e₁) with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, (hs.1.ne' h).elim, (hs.2.ne h).elim]

end FurtherTheory.GraphHQFT

end
