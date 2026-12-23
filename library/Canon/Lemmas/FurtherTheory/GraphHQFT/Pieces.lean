/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Insertion
import Canon.Lemmas.FurtherTheory.GraphHQFT.ArcCount

/-!
# The pieces of a divided arc

A coupon inserted in an arc divides it in two pieces, and the other arcs are kept.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.arcs_eq`: the new graph has one arc more.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.arc_level_eq`: the other ends of arcs are kept.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.below_ne_above`: the two pieces are different.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.arc_eq_arc_iff`: only they are on one arc.
-/

open Set RibbonGraphB Topology
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.Insertion

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

include J

/-- The new graph has one coupon more. -/
theorem coupons_eq : Γ'.coupons = Γ.coupons + 1 := by
  simpa using (Fintype.card_congr J.coupon).symm

/-- The new graph has the same points on the boundary. -/
theorem support_inter_boundary :
    Γ'.support ∩ (𝓡∂ (2 + 1)).boundary W.W = Γ.support ∩ (𝓡∂ (2 + 1)).boundary W.W := by
  refine subset_antisymm ?_ (inter_subset_inter_left _ J.support_subset)
  rw [Γ'.support_inter_boundary]
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨?_, (Γ'.support_inter_boundary.superset ⟨a, ha, rfl⟩).2⟩
  obtain ⟨t, ht, h⟩ := J.exists_arc_mid a.1 (level_mem a.2) (z := 0) (by norm_num)
  exact .inr (mem_iUnion.2 ⟨J.arc a.1, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, h.symm⟩)

/-- **The number of arcs.**  The new graph has one arc more. -/
theorem arcs_eq : Γ'.arcs = Γ.arcs + 1 := by
  have hc : ∑ c, ∑ top, (Γ'.legs c top).length = 2 + ∑ c, ∑ top, (Γ.legs c top).length := by
    rw [← J.coupon.sum_comp, Fintype.sum_option]
    congr 1
    · simp [J.legs_false, J.legs_true]
    · simp [J.legs_eq]
  have h := Γ.two_mul_arcs
  have h' := Γ'.two_mul_arcs
  rw [J.support_inter_boundary, hc] at h'
  omega

/-- Every arc has a piece. -/
theorem arc_surjective : Function.Surjective J.arc := by
  intro r
  by_cases h : ∃ c top, (r, true) ∈ Γ.legs c top
  · obtain ⟨c, top, h⟩ := h
    rw [J.legs_eq] at h
    obtain ⟨a, -, ha⟩ := List.mem_map.1 h
    exact ⟨a.1, congrArg Prod.fst ha⟩
  · push Not at h
    obtain ⟨hs, hb⟩ := Γ.support_inter_boundary.superset ⟨(r, true), h, rfl⟩
    obtain ⟨a, -, ha⟩ := Γ'.support_inter_boundary.subset ⟨J.support_subset hs, hb⟩
    obtain ⟨t, ht, h'⟩ := J.exists_arc_mid a.1 (level_mem a.2) (z := 0) (by norm_num)
    refine ⟨a.1, ?_⟩
    by_contra hr
    refine (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ ?_) (mem_image_of_mem _ ?_)
      (h'.symm.trans ha)
    · exact ⟨by norm_num, ht, by norm_num⟩
    · exact ⟨by norm_num, level_mem true, by norm_num⟩

/-- **The ends.**  Away from the new coupon every end of an arc is the same end of the old arc. -/
theorem arc_level_eq {a : Fin Γ'.arcs × Bool} (h₀ : a ≠ J.below) (h₁ : a ≠ (J.above, !J.below.2)) :
    Γ'.arc a.1 (1 / 2, level a.2, 0) = Γ.arc (J.arc a.1) (1 / 2, level a.2, 0) := by
  by_cases ha : ∃ c top, a ∈ Γ'.legs c top
  · obtain ⟨c, top, ha⟩ := ha
    obtain ⟨_ | c, rfl⟩ := J.coupon.surjective c
    · cases top
      · exact (h₀ (by simpa [J.legs_false] using ha)).elim
      · exact (h₁ (by simpa [J.legs_true] using ha)).elim
    · obtain ⟨i, rfl⟩ := List.get_of_mem ha
      have hn : (Γ'.legs (J.coupon (some c)) top).length = (Γ.legs c top).length := by
        simp [J.legs_eq]
      have hi : (Γ.legs c top).get (i.cast hn) =
          Prod.map J.arc id ((Γ'.legs (J.coupon (some c)) top).get i) := by simp [J.legs_eq]
      have h := Γ.arc_level c top (i.cast hn) (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
      rw [hi, Fin.val_cast, ← hn] at h
      rw [Γ'.arc_level _ top i (by norm_num) (by norm_num),
        J.coupon_eq c (joint_mem _ _ _ (by norm_num) (by norm_num))]
      exact h.symm
  · push Not at ha
    obtain ⟨f, hf, H⟩ := J.arc_eq a.1
    have hb : ∀ e, ((1 / 2, level e, 0) : ℝ × ℝ × ℝ) ∈ box := fun e =>
      ⟨by norm_num, level_mem e, by norm_num⟩
    obtain ⟨ht, w, -, h⟩ := H _ (hb a.2)
    rw [sub_self, mul_zero, add_zero] at h
    have hw := (Γ'.support_inter_boundary.superset ⟨a, ha, rfl⟩).2
    simp only [h] at hw
    obtain ⟨e, he, -⟩ := Γ.exists_level_eq ht hw
    have hf := hf (level_mem false) (level_mem true) (by simp [level])
    have hm := (H _ (hb !a.2)).1
    have key : e = a.2 := by
      cases ha : a.2 <;> cases e <;> simp only [ha, level, Bool.not_false, Bool.not_true, if_true,
        Bool.false_eq_true, if_false, reduceCtorEq] at he hf hm ⊢ <;> linarith [hm.1, hm.2]
    rw [h, he, key]

omit J in
/-- An arc that is alone on a base of a coupon ends in the middle of the base. -/
theorem arc_eq_of_legs {c : Fin Γ'.coupons} {top : Bool} {a : Fin Γ'.arcs × Bool}
    (h : Γ'.legs c top = [a]) :
    Γ'.arc a.1 (1 / 2, level a.2, 0) = Γ'.coupon c (1 / 2, level top, 0) := by
  have hn : (Γ'.legs c top).length = 1 := by rw [h]; rfl
  let i : Fin (Γ'.legs c top).length := ⟨0, hn ▸ one_pos⟩
  have hi : (Γ'.legs c top).get i = a := List.mem_singleton.1
    ((congrArg ((Γ'.legs c top).get i ∈ ·) h).mp (List.get_mem _ i))
  have hc := Γ'.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  rw [hi] at hc
  refine hc.trans (congrArg (Γ'.coupon c) ?_)
  unfold joint
  split_ifs <;> norm_num [FieldTheoryResults.SurgeryHQFT.portPlace, i, hn]

omit J in
/-- A stratum whose middle line runs along an arc covers an interval of the arc. -/
theorem ordConnected_line {r : Fin Γ.arcs} {e : Γ'.Stratum} (h : ∀ t ∈ Icc (0 : ℝ) 1,
    ∃ t' ∈ Icc (0 : ℝ) 1, Γ'.thick e (1 / 2, t, 0) = Γ.arc r (1 / 2, t', 0)) :
    {t : I | ∃ t' : I, Γ'.thick e (1 / 2, t', 0) = Γ.arc r (1 / 2, t, 0)}.OrdConnected := by
  have hb : ∀ t : I, ((1 / 2, (t : ℝ), 0) : ℝ × ℝ × ℝ) ∈ box := fun t =>
    ⟨by norm_num, t.2, by norm_num⟩
  have hl : IsClosedEmbedding fun t : I => Γ.arc r (1 / 2, t, 0) :=
    ((Γ.continuousOn_thick (.inl r)).comp_continuous (by fun_prop) hb).isClosedEmbedding
      fun t t' h => Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
        (Γ.injOn_thick (.inl r) (hb t) (hb t') h))
  refine ((isPreconnected_range ((Γ'.continuousOn_thick e).comp_continuous (by fun_prop)
    hb)).preimage_of_isClosedMap hl.injective hl.isClosedMap ?_).ordConnected
  rintro _ ⟨t, rfl⟩
  obtain ⟨t', ht', h⟩ := h t t.2
  exact ⟨⟨t', ht'⟩, h.symm⟩

/-- The two pieces of the divided arc are different. -/
theorem below_ne_above : J.below.1 ≠ J.above := by
  intro h
  have hl : ∀ top, Γ'.legs (J.coupon none) top = [(J.below.1, top != J.below.2)] := fun top => by
    cases top
    · simp [J.legs_false]
    · simp [J.legs_true, h]
  choose x hx hX using fun top : Bool => J.inserted (level top) (level_mem top) 0 (by norm_num)
  let X : Bool → I := fun top => ⟨x top, hx top⟩
  let A : Γ'.Stratum → Set I := fun e =>
    {t | ∃ t' : I, Γ'.thick e (1 / 2, t', 0) = Γ.arc (J.arc J.below.1) (1 / 2, t, 0)}
  -- the new coupon and the piece run along the arc between the same points
  have hA : (A (.inr (J.coupon none)) ∩ A (.inl J.below.1)).OrdConnected :=
    (ordConnected_line (e := .inr (J.coupon none)) fun t ht =>
      J.inserted t ht 0 (by norm_num)).inter (ordConnected_line (e := .inl J.below.1) fun t ht =>
        J.exists_arc_mid J.below.1 ht (by norm_num))
  have hm : ∀ top, X top ∈ A (.inr (J.coupon none)) ∩ A (.inl J.below.1) := fun top =>
    ⟨⟨⟨_, level_mem top⟩, hX top⟩,
      ⟨_, level_mem (top != J.below.2)⟩, (arc_eq_of_legs (hl top)).trans (hX top)⟩
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := fun t ht =>
    ⟨by norm_num, ht, by norm_num⟩
  have hne : X false ≠ X true := fun h => by
    have h := Γ'.injOn_thick (.inr (J.coupon none)) (hb _ (level_mem false)) (hb _ (level_mem true))
      ((hX false).trans ((congrArg (fun t : I => Γ.arc _ (1 / 2, t, 0)) h).trans (hX true).symm))
    simp [level] at h
  refine (hne.lt_or_gt.elim (fun h => (Icc_infinite h).mono (hA.out (hm false) (hm true)))
    fun h => (Icc_infinite h).mono (hA.out (hm true) (hm false))) ((finite_range X).subset ?_)
  -- they meet only there
  rintro y ⟨⟨t, ht⟩, t', ht'⟩
  obtain ⟨e, top, he, hte⟩ :=
    Γ'.arc_coupon J.below.1 _ _ (hb _ t'.2) _ (hb _ t.2) (ht'.trans ht.symm)
  rw [hl top] at he
  obtain rfl : e = (top != J.below.2) := congrArg Prod.snd (List.mem_singleton.1 he)
  have h := Γ.injOn_thick (.inl _) (hb _ (hx top)) (hb _ y.2) ((hX top).symm.trans
    ((arc_eq_of_legs (hl top)).symm.trans ((congrArg (fun t => Γ'.arc J.below.1 (1 / 2, t, 0))
      hte).symm.trans ht')))
  exact ⟨top, Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)⟩

/-- The two pieces of the divided arc are the only arcs of the new graph on the same old arc. -/
theorem arc_eq_arc_iff {a b : Fin Γ'.arcs} : J.arc a = J.arc b ↔
    a = b ∨ a = J.below.1 ∧ b = J.above ∨ a = J.above ∧ b = J.below.1 := by
  have hs : Function.Surjective fun a : {a // a ≠ J.above} => J.arc a := fun r => by
    obtain ⟨a, rfl⟩ := J.arc_surjective r
    by_cases ha : a = J.above
    · exact ⟨⟨J.below.1, J.below_ne_above⟩, J.arc_above.symm.trans (congrArg J.arc ha.symm)⟩
    · exact ⟨⟨a, ha⟩, rfl⟩
  have hi : ∀ {a b}, a ≠ J.above → b ≠ J.above → J.arc a = J.arc b → a = b := fun ha hb h =>
    congrArg Subtype.val (((Fintype.bijective_iff_surjective_and_card _).2 ⟨hs, by
      simp [Fintype.card_subtype_compl, J.arcs_eq]⟩).1 (a₁ := ⟨_, ha⟩) (a₂ := ⟨_, hb⟩) h)
  constructor
  · intro h
    by_cases ha : a = J.above
    · by_cases hb : b = J.above
      · exact .inl (ha.trans hb.symm)
      · exact .inr (.inr ⟨ha, hi hb J.below_ne_above (h.symm.trans (ha ▸ J.arc_above))⟩)
    · by_cases hb : b = J.above
      · exact .inr (.inl ⟨hi ha J.below_ne_above (h.trans (hb ▸ J.arc_above)), hb⟩)
      · exact .inl (hi ha hb h)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, J.arc_above.symm, J.arc_above]

end FurtherTheory.GraphHQFT.RibbonGraph.Insertion
