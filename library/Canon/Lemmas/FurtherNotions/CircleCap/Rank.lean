/-
The pairing at a boundary circle is acyclic.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Pairing
import Mathlib.Data.Prod.Lex

/-!
# A rank that the pairing lowers

Adding to a ribbon graph an edge other than the missing one of the pairing, and then removing the
edge of the pairing, lowers the rank of the graph.

## Main definitions

* `FurtherNotions.CircleCap.rank`: the rank of a ribbon graph.

## Main results

* `FurtherNotions.CircleCap.IsPivot.rank_lt`: the rank goes down.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization

variable {σ τ σ' τ' σ₁ τ₁ : Perm ℕ} {s p q b c r b₀ c₀ q₁ b₁ c₁ x y e f : ℕ}

open Classical in
/-- The rank of a ribbon graph with a boundary at `s`: first the graphs with a collar at `s`, by the
size of the disc of `s` and the number of corners on the circle, then the others, by the number of
corners on the circle at which an edge follows it. -/
noncomputable def rank (σ τ : Perm ℕ) (s : ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  if IsCollared σ τ s then
    toLex (0, toLex ({x | σ.SameCycle s x}.ncard, (rim σ τ s).ncard))
  else toLex (1, toLex ({x ∈ rim σ τ s | σ x ∈ rim σ τ s}.ncard, 0))

namespace IsChord

variable (h : IsChord σ τ σ' τ' p q b c)

include h

/-- The old slots of the circle. -/
theorem rim_subset (hsp : s ≠ p) (hsq : s ≠ q) : rim σ τ s ⊆ rim σ' τ' s := fun _ hx =>
  (h.mem_rim_iff hsp hsq (fun e => h.p_notMem_rim hsp (e ▸ hx))
    fun e => h.q_notMem_rim hsq (e ▸ hx)).2 hx

/-- A disc without an end of the chord keeps its slots. -/
theorem setOf_sameCycle_eq (hsp : s ≠ p) (hsq : s ≠ q) (hp : ¬ σ'.SameCycle s p)
    (hq : ¬ σ'.SameCycle s q) : {x | σ'.SameCycle s x} = {x | σ.SameCycle s x} :=
  Set.ext fun _ => ⟨fun hx => h.sameCycle_old hsp hsq (fun e => hp (e ▸ hx))
    (fun e => hq (e ▸ hx)) hx, h.sameCycle_of_not hp hq⟩

/-- A disc that the chord does not cut has no end of the chord. -/
theorem not_sameCycle (hsp : s ≠ p) (hsq : s ≠ q) (hb : ¬ σ.SameCycle s b) :
    ¬ σ'.SameCycle s p ∧ ¬ σ'.SameCycle s q := by
  constructor
  · intro h₁
    have := h.sameCycle h₁
    rw [if_neg hsp, if_neg hsq, if_pos rfl] at this
    exact hb (this.trans h.same.symm)
  · intro h₁
    have := h.sameCycle h₁
    rw [if_neg hsp, if_neg hsq, if_neg h.ne'.1.symm, if_pos rfl] at this
    exact hb this

/-- The chord makes the disc that it cuts smaller. -/
theorem ncard_lt (hsp : s ≠ p) (hsq : s ≠ q) (hb : σ.SameCycle s b)
    (hf : {x | σ.SameCycle s x}.Finite) :
    {x | σ'.SameCycle s x}.ncard < {x | σ.SameCycle s x}.ncard := by
  have key {p q b c : ℕ} (h : IsChord σ τ σ' τ' p q b c) (hsp : s ≠ p) (hsq : s ≠ q)
      (hb : σ.SameCycle s b) (hq : ¬ σ'.SameCycle s q) :
      {x | σ'.SameCycle s x}.ncard < {x | σ.SameCycle s x}.ncard := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
    have hbb : σ b ≠ b := fun e => h₆ (h.same.eq_of_left e)
    have hbc : σ b ≠ c := fun e => h.next_b_ne (h.next_eq_q e)
    have hσb : σ' b = σ b := h.next_of_ne h₂.symm h₄.symm hbb hbc
    have hsub : {x | σ'.SameCycle s x} ⊆ insert p ({x | σ.SameCycle s x} \ {b, σ b}) := by
      intro x hx
      by_cases hxp : x = p
      · exact Or.inl hxp
      · have hxq : x ≠ q := fun e => hq (e ▸ hx)
        refine Or.inr ⟨h.sameCycle_old hsp hsq hxp hxq hx, ?_⟩
        rintro (rfl | rfl)
        · exact hq (SameCycle.trans hx h.sameCycle_q.symm)
        · rw [← hσb, Set.mem_ofPred_eq, sameCycle_apply_right] at hx
          exact hq (SameCycle.trans hx h.sameCycle_q.symm)
    have hbσ : ({b, σ b} : Set ℕ) ⊆ {x | σ.SameCycle s x} := by
      rintro x (rfl | rfl)
      · exact hb
      · exact sameCycle_apply_right.2 hb
    have h₇ := Set.ncard_sdiff_add_ncard_of_subset hbσ hf
    rw [Set.ncard_pair hbb.symm] at h₇
    have h₈ := Set.ncard_le_ncard hsub ((hf.sdiff).insert p)
    have h₉ := Set.ncard_insert_le p ({x | σ.SameCycle s x} \ {b, σ b})
    omega
  by_cases hq : σ'.SameCycle s q
  · exact key h.symm hsq hsp (hb.trans h.same) fun hp => h.separate (hp.symm.trans hq)
  · exact key h hsp hsq hb hq

/-- Old slots of the circle are old slots. -/
theorem mem_rim_old (hsp : s ≠ p) (hsq : s ≠ q) (hx : x ∈ rim σ' τ' s) :
    x = p ∧ b ∈ rim σ τ s ∨ x = q ∧ c ∈ rim σ τ s ∨ x ∈ rim σ τ s := by
  by_cases hp : x = p
  · exact Or.inl ⟨hp, (h.p_mem_rim_iff hsp hsq).1 (hp ▸ hx)⟩
  by_cases hq : x = q
  · exact Or.inr (Or.inl ⟨hq, (h.q_mem_rim_iff hsp hsq).1 (hq ▸ hx)⟩)
  exact Or.inr (Or.inr ((h.mem_rim_iff hsp hsq hp hq).1 hx))

/-- An edge along the circle is two more corners followed by edges. -/
theorem ncard_follow (hsp : s ≠ p) (hsq : s ≠ q) (hb : b ∈ rim σ τ s) (hc : c ∈ rim σ τ s)
    (hf : (rim σ τ s).Finite) : {x ∈ rim σ' τ' s | σ' x ∈ rim σ' τ' s}.ncard =
      {x ∈ rim σ τ s | σ x ∈ rim σ τ s}.ncard + 2 := by
  simp only [← rimCorners_const s] at hb hc hf ⊢
  exact (h.ncard_rimCorners (fun _ => ⟨hsp, hsq⟩) hf).1 ⟨hb, hc⟩

/-- Other edges do not follow the circle. -/
theorem ncard_follow_of_not (hsp : s ≠ p) (hsq : s ≠ q) (hf : (rim σ τ s).Finite)
    (hbc : ¬ (b ∈ rim σ τ s ∧ c ∈ rim σ τ s)) :
    {x ∈ rim σ' τ' s | σ' x ∈ rim σ' τ' s} = {x ∈ rim σ τ s | σ x ∈ rim σ τ s} := by
  simp only [← rimCorners_const s] at hbc hf ⊢
  exact (h.ncard_rimCorners (fun _ => ⟨hsp, hsq⟩) hf).2 hbc

end IsChord

/-- A triangle next to that of the pairing: removing the edge of the pairing takes more corners from
the circle than the triangle adds. -/
theorem IsChord.ncard_rim_lt (h : IsChord σ τ σ' τ' p q b c) (hτ : ∀ x, τ (τ x) = x) (hsp : s ≠ p)
    (hsq : s ≠ q) (h' : IsChord σ₁ τ₁ σ' τ' r q₁ b₁ c₁) (hsr : s ≠ r) (hsq₁ : s ≠ q₁)
    (hr : r ∈ rim σ τ s) (hb : σ r = b) (hc : c ∉ rim σ τ s) (hf : (rim σ τ s).Finite) :
    (rim σ₁ τ₁ s).ncard < (rim σ τ s).ncard := by
  have hrp : r ≠ p := fun e => h.p_notMem_rim hsp (e ▸ hr)
  have hrq : r ≠ q := fun e => h.q_notMem_rim hsq (e ▸ hr)
  have hq₁ : q₁ = τ r := h'.opposite_p.symm.trans (h.opposite_of_ne hrp hrq)
  have hsub (x : ℕ) (hx : x ∈ rim σ₁ τ₁ s) : x ≠ r ∧ x ≠ q₁ ∧ (x = p ∧ b ∈ rim σ τ s ∨
      x ∈ rim σ τ s) := by
    refine ⟨fun e => h'.p_notMem_rim hsr (e ▸ hx), fun e => h'.q_notMem_rim hsq₁ (e ▸ hx), ?_⟩
    rcases h.mem_rim_old hsp hsq (h'.rim_subset hsr hsq₁ hx) with h₁ | h₁ | h₁
    · exact Or.inl h₁
    · exact absurd h₁.2 hc
    · exact Or.inr h₁
  by_cases hbS : b ∈ rim σ τ s
  · have h₁ : ({r, q₁} : Set ℕ) ⊆ rim σ τ s := by
      rintro x (rfl | rfl)
      · exact hr
      · rw [hq₁, opposite_mem_rim_iff hτ, hb]
        exact hbS
    have h₂ := Set.ncard_sdiff_add_ncard_of_subset h₁ hf
    rw [Set.ncard_pair h'.ne'.1] at h₂
    have h₃ : rim σ₁ τ₁ s ⊆ insert p (rim σ τ s \ {r, q₁}) := fun x hx => by
      obtain ⟨h₄, h₅, h₆⟩ := hsub x hx
      rcases h₆ with h₆ | h₆
      · exact Or.inl h₆.1
      · exact Or.inr ⟨h₆, by rintro (h₇ | h₇); exacts [h₄ h₇, h₅ h₇]⟩
    have h₄ := Set.ncard_le_ncard h₃ (hf.sdiff.insert p)
    have h₅ := Set.ncard_insert_le p (rim σ τ s \ {r, q₁})
    omega
  · refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun hS => (hsub r (hS hr)).1 rfl⟩ hf
    exact (hsub x hx).2.2.resolve_left fun h₁ => hbS h₁.2

/-- **The pairing is acyclic**: another edge followed by the removal of the edge of the pairing
lowers the rank. -/
theorem IsPivot.rank_lt (hv : IsPivot σ τ s b₀ c₀) (hτ : ∀ x, τ (τ x) = x) (hs : τ s = s)
    (h : IsChord σ τ σ' τ' p q b c) (hsp : s ≠ p) (hsq : s ≠ q) (hbc : ¬ (b = b₀ ∧ c = c₀))
    (hcb : ¬ (c = b₀ ∧ b = c₀)) (hr : IsPresent σ' τ' s r) (h' : IsChord σ₁ τ₁ σ' τ' r q₁ b₁ c₁)
    (hsr : s ≠ r) (hsq₁ : s ≠ q₁) (hv' : IsPivot σ₁ τ₁ s b₁ c₁) (hf : (rim σ' τ' s).Finite)
    (hf' : {x | σ.SameCycle s x}.Finite) : rank σ₁ τ₁ s < rank σ τ s := by
  have hs₁ : τ₁ s = s := by rw [← h'.opposite_of_ne hsr hsq₁, h.opposite_of_ne hsp hsq, hs]
  have hfx : (rim σ τ s).Finite := hf.subset (h.rim_subset hsp hsq)
  by_cases hc : IsCollared σ τ s
  · have hct := h.isCollared hs hsp hsq hc
    obtain ⟨h₁, h₂⟩ := hr.not_sameCycle hct h' hs₁ hsr hsq₁
    have hc₁ := (h'.isCollared_of_not hsr hsq₁ h₁ h₂ hct).1
    rw [rank, rank, if_pos hc₁, if_pos hc, ← h'.setOf_sameCycle_eq hsr hsq₁ h₁ h₂]
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 ?_⟩)
    by_cases hb : σ.SameCycle s b
    · exact Or.inl (h.ncard_lt hsp hsq hb hf')
    obtain ⟨h₃, h₄⟩ := h.not_sameCycle hsp hsq hb
    refine Or.inr ⟨by rw [h.setOf_sameCycle_eq hsp hsq h₃ h₄], ?_⟩
    have h₅ := (h.isCollared_of_not hsp hsq h₃ h₄ hct).2
    cases hv with
    | outer hc' => exact absurd hc hc'
    | inner _ hb₀ hbs ho h₀ =>
      cases hr with
      | outer _ hc' => exact absurd hct hc'
      | inner _ hr hrs h3 hk =>
        obtain ⟨h₆, h₇⟩ := h.next_ne hsp hsq
        obtain ⟨h₈, h₉⟩ := h.opposite_ne h₆ h₇
        rw [h₅, h.opposite_of_ne h₆ h₇] at hr
        have hu : τ (σ s) ∉ rim σ τ s := by rw [opposite_mem_rim_iff hτ]; exact hc.1
        -- the third slot of the triangle
        have third {p q b c : ℕ} (h : IsChord σ τ σ' τ' p q b c) (h₈ : τ (σ s) ≠ p)
            (h₉ : τ (σ s) ≠ q) (h₁₀ : σ' (σ' (σ' p)) = σ' (τ (σ s))) : c = c₀ := by
          rw [h.next_p] at h₁₀
          replace h₁₀ := σ'.injective h₁₀
          rcases h.next_cases h.ne'.2.2.1.symm h.ne'.2.2.2.2.1.symm with ⟨-, h₁₁⟩ | ⟨-, h₁₁⟩ |
            ⟨-, -, h₁₁⟩
          · exact absurd (h₁₀.symm.trans h₁₁) h₈
          · exact absurd (h₁₀.symm.trans h₁₁) h₉
          · exact σ.injective ((h₁₁.symm.trans h₁₀).trans ho.symm)
        rcases h.next_cases h₈ h₉ with ⟨h₁₀, h₁₁⟩ | ⟨h₁₀, h₁₁⟩ | ⟨-, -, h₁₁⟩
        · obtain rfl : p = r := h₁₁.symm.trans hr
          exact absurd ⟨h₁₀.symm.trans hb₀, third h h₈ h₉ (h3.trans hr.symm)⟩ hbc
        · obtain rfl : q = r := h₁₁.symm.trans hr
          exact absurd ⟨h₁₀.symm.trans hb₀, third h.symm h₉ h₈ (h3.trans hr.symm)⟩ hcb
        · obtain rfl : b₀ = r := hb₀.symm.trans (h₁₁.symm.trans hr)
          obtain ⟨h₁₂, h₁₃⟩ : b₀ ≠ p ∧ b₀ ≠ q := hb₀ ▸ h.next_ne h₈ h₉
          have hbS : b₀ ∈ rim σ τ s := hb₀ ▸ next_mem_rim_iff.2 (next_self_mem_rim hs)
          have h₁₄ : σ' (σ' b₀) = τ (σ s) := σ'.injective (h3.trans hr.symm)
          rcases h.next_cases h₁₂ h₁₃ with ⟨h₁₅, h₁₆⟩ | ⟨h₁₅, h₁₆⟩ | ⟨-, -, h₁₆⟩
          · rw [h₁₆, h.next_p] at h₁₄
            exact h.ncard_rim_lt hτ hsp hsq h' hsr hsq₁ hbS h₁₅ (h₁₄ ▸ hu) hfx
          · rw [h₁₆, h.next_q] at h₁₄
            exact h.symm.ncard_rim_lt hτ hsq hsp h' hsr hsq₁ hbS h₁₅ (h₁₄ ▸ hu) hfx
          · obtain ⟨h₁₇, h₁₈⟩ := h.next_ne h₁₂ h₁₃
            rw [h₁₆] at h₁₄
            rcases h.next_cases h₁₇ h₁₈ with ⟨-, h₁₉⟩ | ⟨-, h₁₉⟩ | ⟨-, -, h₁₉⟩
            · exact absurd (h₁₄.symm.trans h₁₉) h₈
            · exact absurd (h₁₄.symm.trans h₁₉) h₉
            · rw [h₁₉] at h₁₄
              exact absurd ((congrArg σ h₁₄).trans hb₀) h₀
  · by_cases hc₁ : IsCollared σ₁ τ₁ s
    · rw [rank, rank, if_pos hc₁, if_neg hc]
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl Nat.zero_lt_one)
    rw [rank, rank, if_neg hc₁, if_neg hc]
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)⟩)
    have hct := hv'.not_isCollared hc₁ h' hs₁ hsr hsq₁
    have h₁ : {x ∈ rim σ' τ' s | σ' x ∈ rim σ' τ' s}.ncard =
        {x ∈ rim σ₁ τ₁ s | σ₁ x ∈ rim σ₁ τ₁ s}.ncard + 2 := by
      cases hv' with
      | outer _ he hb =>
        exact h'.ncard_follow hsr hsq₁ hb.prop he.sameCycle
          (hf.subset (h'.rim_subset hsr hsq₁))
      | inner hc' => exact absurd hc' hc₁
    by_cases hS : b ∈ rim σ τ s ∧ c ∈ rim σ τ s
    · exfalso
      cases hv with
      | inner hc' => exact hc hc'
      | outer _ he hb₀ h₀ =>
        cases hr with
        | inner hc' => exact hct hc'
        | outer e _ he' hr hre =>
          obtain rfl := he'.unique (h.isFirst_leave hsp hsq hS.1 hS.2 he)
          have hep : e ≠ p := fun e' => h.p_notMem_rim hsp (e' ▸ he.sameCycle)
          have heq : e ≠ q := fun e' => h.q_notMem_rim hsq (e' ▸ he.sameCycle)
          rcases h.isFirst_rim hsp hsq hS.1 hS.2 hep heq hb₀ with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ | ⟨h₂, h₃, h₄⟩
          · rw [hr.unique h₃, h.next_p] at hre
            exact hbc ⟨h₂.symm, hre⟩
          · rw [hr.unique h₃, h.next_q] at hre
            exact hcb ⟨h₂.symm, hre⟩
          · rw [hr.unique h₄] at hre
            rcases h.next_cases (fun e' => h.p_notMem_rim hsp (e' ▸ hb₀.prop))
              (fun e' => h.q_notMem_rim hsq (e' ▸ hb₀.prop)) with ⟨-, h₅⟩ | ⟨-, h₅⟩ | ⟨-, -, h₅⟩
            · exact hep (hre.symm.trans h₅)
            · exact heq (hre.symm.trans h₅)
            · exact h₀ (h₅.symm.trans hre)
    · rw [h.ncard_follow_of_not hsp hsq hfx hS] at h₁
      omega

end FurtherNotions.CircleCap
