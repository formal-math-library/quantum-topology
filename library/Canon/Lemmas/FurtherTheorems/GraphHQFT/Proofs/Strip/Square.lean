/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Models.InvarianceOfDomain.Final
import Canon.RibbonGraph.Boundary
import Mathlib.Topology.Order.Compact

/-!
# Homeomorphisms of the square that fix its corners

They map every edge of the square to itself.

## Main results

* `FieldTheoryResults.CutOpen.edges_of_corners`
-/

open Set Function RibbonGraphB

namespace FieldTheoryResults.CutOpen

variable {α : ℝ × ℝ → ℝ × ℝ}

theorem isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_Icc.prod isCompact_Icc

/-- A continuous bijection of a set in the plane maps its interior to the interior. -/
theorem mapsTo_interior {S : Set (ℝ × ℝ)} (hα : ContinuousOn α S) (hb : BijOn α S S) :
    MapsTo α (interior S) (interior S) := by
  have h := InvarianceOfDomain.invarianceOfDomain 2 (ℝ × ℝ) (ℝ × ℝ) (by simp) (by simp)
    (interior S) α isOpen_interior (hα.mono interior_subset) (hb.injOn.mono interior_subset)
  exact fun x hx => interior_maximal ((image_mono interior_subset).trans hb.image_eq.subset) h
    (mem_image_of_mem α hx)

/-- A bijection of the square that is continuous has a continuous inverse. -/
theorem exists_inverse (hα : ContinuousOn α unitSquare) (hb : BijOn α unitSquare unitSquare) :
    ∃ β, ContinuousOn β unitSquare ∧ BijOn β unitSquare unitSquare ∧
      InvOn β α unitSquare unitSquare := by
  have hi := hb.invOn_invFunOn
  have hb' : BijOn (invFunOn α unitSquare) unitSquare unitSquare := hb.symm hi.symm
  refine ⟨_, continuousOn_iff_isClosed.2 fun t ht => ⟨α '' (unitSquare ∩ t),
    ((isCompact_unitSquare.inter_right ht).image_of_continuousOn
      (hα.mono inter_subset_left)).isClosed, ?_⟩, hb', hi⟩
  ext x
  constructor
  · exact fun ⟨h, hx⟩ => ⟨⟨_, ⟨hb'.mapsTo hx, h⟩, hi.2 hx⟩, hx⟩
  · rintro ⟨⟨y, ⟨hy, hyt⟩, rfl⟩, hx⟩
    exact ⟨by rwa [mem_preimage, hi.1 hy], hx⟩

theorem mem_interior_iff_of_bijOn (hα : ContinuousOn α unitSquare)
    (hb : BijOn α unitSquare unitSquare) {x : ℝ × ℝ} (hx : x ∈ unitSquare) :
    α x ∈ interior unitSquare ↔ x ∈ interior unitSquare := by
  obtain ⟨β, hβ, hβb, hi⟩ := exists_inverse hα hb
  exact ⟨fun h => hi.1 hx ▸ mapsTo_interior hβ hβb h, fun h => mapsTo_interior hα hb h⟩

theorem interior_unitSquare : interior unitSquare = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [unitSquare, interior_prod_eq, interior_Icc]

/-- A bijection of the square that fixes the corners keeps the lower edge. -/
theorem lower_edge (hα : ContinuousOn α unitSquare) (hb : BijOn α unitSquare unitSquare)
    (hc : ∀ e e', α (level e, level e') = (level e, level e')) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (α (s, 0)).2 = 0 := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ unitSquare := fun s hs => ⟨hs, by norm_num⟩
  -- the edge goes to the edges
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, (α (s, 0)).1 = 0 ∨ (α (s, 0)).1 = 1 ∨ (α (s, 0)).2 = 0 ∨
      (α (s, 0)).2 = 1 := fun s hs => by
    by_contra! h
    have h₁ := hb.mapsTo (hm s hs)
    have h₂ := (mem_interior_iff_of_bijOn hα hb (hm s hs)).1 (by
      rw [interior_unitSquare]
      exact ⟨⟨lt_of_le_of_ne h₁.1.1 (Ne.symm h.1), lt_of_le_of_ne h₁.1.2 h.2.1⟩,
        lt_of_le_of_ne h₁.2.1 (Ne.symm h.2.2.1), lt_of_le_of_ne h₁.2.2 h.2.2.2⟩)
    rw [interior_unitSquare] at h₂
    exact lt_irrefl _ h₂.2.1
  have hγ : ContinuousOn (fun s => α (s, 0)) (Icc (0 : ℝ) 1) := hα.comp (by fun_prop) hm
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, (α (s, 0)).2 < 1 := fun s hs => by
    by_contra h
    have h₁ : ∀ s ∈ Icc (0 : ℝ) 1, (α (s, 0)).2 = 1 → (α (s, 0)).1 ∈ Ioo (0 : ℝ) 1 := by
      intro s hs h
      have hn : ∀ e, (α (s, 0)).1 ≠ level e := fun e he => by
        have h₂ : α (s, 0) = α (level e, level true) := (Prod.ext he h).trans (hc e true).symm
        have := congrArg Prod.snd
          (hb.injOn (hm s hs) (by cases e <;> norm_num [level, unitSquare]) h₂)
        norm_num [level] at this
      have h₃ := hb.mapsTo (hm s hs)
      exact ⟨lt_of_le_of_ne h₃.1.1 (Ne.symm (hn false)), lt_of_le_of_ne h₃.1.2 (hn true)⟩
    have h₂ : (α (s, 0)).2 = 1 := le_antisymm (hb.mapsTo (hm s hs)).2.2 (not_lt.1 h)
    obtain ⟨_, ⟨s', hs', rfl⟩, h₃, h₄, h₅⟩ := isPreconnected_Icc.image _ hγ {p | p.2 < 1}
      {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ 1 / 2 < p.2} (isOpen_lt continuous_snd continuous_const)
      ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd)) (by
        rintro _ ⟨s, hs, rfl⟩
        by_cases h : (α (s, 0)).2 < 1
        · exact Or.inl h
        · have h' : (α (s, 0)).2 = 1 := le_antisymm (hb.mapsTo (hm s hs)).2.2 (not_lt.1 h)
          exact Or.inr ⟨h₁ s hs h', by rw [h']; norm_num⟩)
      ⟨_, ⟨0, by norm_num, rfl⟩, by
        have := hc false false
        simp only [level, Bool.false_eq_true, if_false] at this
        simp [this]⟩ ⟨_, ⟨s, hs, rfl⟩, h₁ s hs h₂, by rw [h₂]; norm_num⟩
    have h₃ : (α (s', 0)).2 < 1 := h₃
    have h₅ : 1 / 2 < (α (s', 0)).2 := h₅
    rcases hf s' hs' with h | h | h | h
    · exact h₄.1.ne' h
    · exact h₄.2.ne h
    · linarith
    · linarith
  have hcorner : ∀ e, α (level e, 0) = (level e, 0) := fun e => by
    simpa [level] using hc e false
  have hU : ∀ s ∈ Icc (0 : ℝ) 1, (α (s, 0)).1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ (α (s, 0)).2 ∧
      (α (s, 0)).2 < 1 ∧ ((α (s, 0)).1 = 0 ∨ (α (s, 0)).1 = 1 ∨ (α (s, 0)).2 = 0) := fun s hs =>
    ⟨(hb.mapsTo (hm s hs)).1, (hb.mapsTo (hm s hs)).2.1, hlt s hs, (hf s hs).imp_right fun h =>
      h.imp_right fun h => h.resolve_right (hlt s hs).ne⟩
  have hφ : Continuous fun p : ℝ × ℝ => p.1 + p.2 * (2 * p.1 - 1) := by fun_prop
  have hg : StrictMonoOn (fun s => (α (s, 0)).1 + (α (s, 0)).2 * (2 * (α (s, 0)).1 - 1))
      (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ (hφ.comp_continuousOn hγ) ?_
    · have h₀ := hcorner false
      have h₁ := hcorner true
      norm_num [level] at h₀ h₁
      norm_num [h₀, h₁]
    · intro s hs s' hs' h
      refine congrArg Prod.fst (hb.injOn (hm s hs) (hm s' hs') (Prod.ext ?_ ?_)) <;>
        obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hU s hs <;>
        obtain ⟨⟨h₁', h₂'⟩, h₃', h₄', h₅'⟩ := hU s' hs' <;>
        rcases h₅ with h₅ | h₅ | h₅ <;> rcases h₅' with h₅' | h₅' | h₅' <;>
        simp only [h₅, h₅'] at h ⊢ <;> linarith
  have h₀ := hg.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1
  have h₁ := hg.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hc₀ := hcorner false
  have hc₁ := hcorner true
  norm_num [level] at hc₀ hc₁
  norm_num [hc₀, hc₁] at h₀ h₁
  obtain ⟨h₂, h₃, -, h₄ | h₄ | h₄⟩ := hU s hs
  · rw [h₄] at h₀ h₁
    linarith
  · rw [h₄] at h₀ h₁
    linarith
  · exact h₄

/-- **A bijection of the square that fixes the corners keeps the edges.** -/
theorem edges_of_corners (hα : ContinuousOn α unitSquare) (hb : BijOn α unitSquare unitSquare)
    (hc : ∀ e e', α (level e, level e') = (level e, level e')) :
    (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (α (s, level e)).2 = level e) ∧
      ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (α (level e, t)).1 = level e := by
  have key : ∀ {α : ℝ × ℝ → ℝ × ℝ}, ContinuousOn α unitSquare → BijOn α unitSquare unitSquare →
      (∀ e e', α (level e, level e') = (level e, level e')) →
        ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (α (s, level e)).2 = level e := by
    intro α hα hb hc e s hs
    cases e
    · simpa [level] using lower_edge hα hb hc hs
    · let r : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, 1 - p.2)
      have hr : InvOn r r unitSquare unitSquare :=
        ⟨fun p _ => Prod.ext rfl (sub_sub_cancel _ _), fun p _ => Prod.ext rfl (sub_sub_cancel _ _)⟩
      have hm : MapsTo r unitSquare unitSquare := fun p hp =>
        ⟨hp.1, sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩
      have hrb := hr.bijOn hm hm
      have hrc : Continuous r := by fun_prop
      have := lower_edge (α := r ∘ α ∘ r) (hrc.comp_continuousOn (hα.comp hrc.continuousOn hm))
        (hrb.comp (hb.comp hrb)) (fun e e' => by
          have h : r (level e, level e') = (level e, level !e') := by cases e' <;> simp [r, level]
          have h' : r (level e, level !e') = (level e, level e') := by cases e' <;> simp [r, level]
          rw [comp_apply, comp_apply, h, hc, h']) hs
      simp only [comp_apply, r, sub_zero] at this
      simp only [level, if_true]
      linarith
  refine ⟨key hα hb hc, fun e t ht => ?_⟩
  have hm : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) unitSquare unitSquare := fun p hp => ⟨hp.2, hp.1⟩
  have hrb := (show InvOn (Prod.swap : ℝ × ℝ → ℝ × ℝ) Prod.swap unitSquare unitSquare from
    ⟨fun p _ => rfl, fun p _ => rfl⟩).bijOn hm hm
  exact key (α := Prod.swap ∘ α ∘ Prod.swap) (continuous_swap.comp_continuousOn
    (hα.comp continuous_swap.continuousOn hm)) (hrb.comp (hb.comp hrb))
      (fun e e' => by simp [hc]) e t ht

end FieldTheoryResults.CutOpen
