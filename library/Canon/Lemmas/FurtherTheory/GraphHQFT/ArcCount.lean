/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Upright

/-!
# The number of arcs of a ribbon graph

Every end of an arc is on the boundary or has one place on a base of a coupon.  So the number of
arcs is given by the numbers of these places and of the points on the boundary.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.sum_ends`: sums over the ends of arcs.
* `FurtherTheory.GraphHQFT.RibbonGraph.two_mul_arcs`: the number of arcs.
* `FurtherTheory.GraphHQFT.RibbonGraph.sum_signs`: in a closed manifold as many arcs begin at the
  coupons as end there.
-/

open Set
open RibbonGraphB (level)
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

theorem end_injective :
    Function.Injective fun a : Fin Γ.arcs × Bool => Γ.arc a.1 (1 / 2, level a.2, 0) := by
  rintro ⟨r, e⟩ ⟨r', e'⟩ h
  have hb : ∀ e : Bool, ((1 / 2, level e, 0) : ℝ × ℝ × ℝ) ∈ box := fun e =>
    ⟨by norm_num, level_mem e, by norm_num⟩
  obtain rfl : r = r' := by
    by_contra hr
    exact (Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ (hb e))
      (mem_image_of_mem _ (hb e')) h
  have h' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (Γ.injOn_thick (.inl r) (hb e) (hb e') h)
  cases e <;> cases e' <;> simp [level] at h' ⊢

/-- An arc is on the boundary only in its ends that are on no coupon. -/
theorem exists_level_eq {r : Fin Γ.arcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : Γ.arc r (1 / 2, t, 0) ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    ∃ e, t = level e ∧ ∀ c top, (r, e) ∉ Γ.legs c top := by
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
  obtain ⟨e, he, h'⟩ := (H (1 / 2, t, 0) ⟨hU ⟨by norm_num, ht, by norm_num⟩,
    fun _ => ht.1, fun _ => ht.2⟩).2.1.1 h
  exact ⟨e, h', he⟩

/-- The points on the boundary are the ends of arcs that are on no coupon. -/
theorem support_inter_boundary : Γ.support ∩ (𝓡∂ (2 + 1)).boundary W.W =
    (fun a : Fin Γ.arcs × Bool => Γ.arc a.1 (1 / 2, level a.2, 0)) ''
      {a | ∀ c top, a ∉ Γ.legs c top} := by
  ext w
  constructor
  · rintro ⟨h | h, hb⟩ <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, rfl⟩ := h
      obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
      obtain ⟨e, he, -⟩ := (H (s, t, 0) ⟨hU ⟨hs, ht, by norm_num⟩, by simp [within]⟩).2.1.1 hb
      exact he.elim
    · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := h
      obtain ⟨e, rfl, he⟩ := Γ.exists_level_eq ht hb
      exact ⟨(r, e), he, rfl⟩
  · rintro ⟨⟨r, e⟩, he, rfl⟩
    have ht := level_mem e
    obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
    exact ⟨.inr (mem_iUnion.2 ⟨r, (1 / 2, level e, 0), ⟨rfl, ht, rfl⟩, rfl⟩),
      (H (1 / 2, level e, 0) ⟨hU ⟨by norm_num, ht, by norm_num⟩,
        fun _ => ht.1, fun _ => ht.2⟩).2.1.2 ⟨e, he, rfl⟩⟩

open Classical in
/-- **The ends of arcs** are the free ones and those on the bases of coupons. -/
theorem sum_ends {M : Type*} [AddCommMonoid M] (f : Fin Γ.arcs × Bool → M) :
    ∑ a, f a = (∑ a : {a // ∀ c top, a ∉ Γ.legs c top}, f a) +
      ∑ c, ∑ top, ((Γ.legs c top).map f).sum := by
  let F : {a : Fin Γ.arcs × Bool // ∀ c top, a ∉ Γ.legs c top} ⊕
      (Σ c, Σ top, Fin (Γ.legs c top).length) → Fin Γ.arcs × Bool :=
    Sum.elim Subtype.val fun i => (Γ.legs i.1 i.2.1).get i.2.2
  have hF : Function.Bijective F := by
    constructor
    · rintro (a | ⟨c, top, i⟩) (b | ⟨c', top', j⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (a.2 c' top' (List.mem_iff_get.2 ⟨j, Eq.symm h⟩)).elim
      · exact (b.2 c top (List.mem_iff_get.2 ⟨i, h⟩)).elim
      · obtain ⟨rfl, rfl, h⟩ := Γ.leg_unique h
        obtain rfl := Fin.ext h
        rfl
    · intro a
      by_cases h : ∀ c top, a ∉ Γ.legs c top
      · exact ⟨.inl ⟨a, h⟩, rfl⟩
      · push Not at h
        obtain ⟨c, top, h⟩ := h
        obtain ⟨i, rfl⟩ := List.get_of_mem h
        exact ⟨.inr ⟨c, top, i⟩, rfl⟩
  rw [← hF.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  refine Fintype.sum_congr _ _ fun c => ?_
  rw [Fintype.sum_sigma]
  exact Fintype.sum_congr _ _ fun top => Fin.sum_univ_fun_getElem _ f

/-- **The number of arcs.** -/
theorem two_mul_arcs : 2 * Γ.arcs = (Γ.support ∩ (𝓡∂ (2 + 1)).boundary W.W).ncard +
    ∑ c, ∑ top, (Γ.legs c top).length := by
  classical
  have h := Γ.sum_ends fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul, mul_one, List.map_const', List.sum_replicate] at h
  rw [mul_comm, h, support_inter_boundary, ncard_image_of_injective _ Γ.end_injective,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rfl

variable (h : (𝓡∂ (2 + 1)).boundary W.W = ∅)

include h

/-- In a closed manifold every end of an arc is on a coupon. -/
theorem exists_mem_legs (a : Fin Γ.arcs × Bool) : ∃ c top, a ∈ Γ.legs c top := by
  by_contra! ha
  have h' := Γ.support_inter_boundary.superset ⟨a, ha, rfl⟩
  rw [h, inter_empty] at h'
  exact h'

/-- In a closed manifold as many arcs begin at the coupons as end there. -/
theorem sum_signs :
    ∑ c, ∑ top, ((Γ.legs c top).map fun a => if a.2 then (1 : ℤ) else -1).sum = 0 := by
  classical
  have h₁ := Γ.sum_ends fun a => if a.2 then (1 : ℤ) else -1
  have h₂ : IsEmpty {a : Fin Γ.arcs × Bool // ∀ c top, a ∉ Γ.legs c top} := ⟨fun a =>
    let ⟨c, top, ha⟩ := Γ.exists_mem_legs h a
    a.2 c top ha⟩
  rw [Fintype.sum_prod_type] at h₁
  simpa using h₁.symm

end FurtherTheory.GraphHQFT.RibbonGraph
