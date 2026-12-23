/-
The pairing of ribbon graphs that differ by one edge near a boundary circle.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Collar
import Canon.Lemmas.FurtherNotions.CircleCap.Corners

/-!
# The pairing at a boundary circle

Let `s` be a slot with a boundary, alone on its boundary circle.  Ribbon graphs are paired by adding
or removing one edge at the circle.

* If the circle is not collared, walk from `s` around it to the first slot `e` after which the disc
  leaves the circle.  The edge cuts off the block of `e`, the part of the disc up to the next corner
  on the circle.
* If it is collared, the edge cuts a triangle off the disc behind the slot after `s`.

What is left are the collared circles with at most two discs around them, the second one a
triangle.

## Main definitions

* `FurtherNotions.CircleCap.IsAlone`: a slot alone on its boundary circle.
* `FurtherNotions.CircleCap.IsPresent`: the edge is there, with the end `r` on the circle.
* `FurtherNotions.CircleCap.IsPivot`: the corners between which the missing edge goes.
* `FurtherNotions.CircleCap.IsCritical`: the graphs left over.

## Main results

* `FurtherNotions.CircleCap.IsAlone.cases`: every graph is of one of these kinds.
* `FurtherNotions.CircleCap.IsPivot.isPresent`, `FurtherNotions.CircleCap.IsPresent.isPivot`: the pairing.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization

variable {σ τ σ' τ' : Perm ℕ} {s p q b c r r' x y e f : ℕ}

/-- The slot `s` has the only boundary on its circle, and some disc leaves the circle. -/
structure IsAlone (σ τ : Perm ℕ) (s : ℕ) : Prop where
  opposite_self : τ s = s
  eq_of_opposite : ∀ x ∈ rim σ τ s, τ x = x → x = s
  exists_leave : ∃ x ∈ rim σ τ s, σ x ∉ rim σ τ s

/-- The edge of the pairing is there, and `r` is its end on the circle. -/
inductive IsPresent (σ τ : Perm ℕ) (s r : ℕ) : Prop
  | outer (e : ℕ) (hc : ¬ IsCollared σ τ s)
      (he : IsFirst (σ * τ) (fun x => σ x ∉ rim σ τ s) s e)
      (hr : IsFirst σ (fun x => x ∈ rim σ τ s) e r) (h : σ r = e)
  | inner (hc : IsCollared σ τ s) (hr : σ (τ (σ s)) = r) (hrs : r ≠ s) (h : σ (σ (σ r)) = r)
      (hk : σ (τ r) ≠ s)

/-- The edge of the pairing is missing; it goes from the corner before `b` to the corner before
`c`. -/
inductive IsPivot (σ τ : Perm ℕ) (s b c : ℕ) : Prop
  | outer (hc : ¬ IsCollared σ τ s) (he : IsFirst (σ * τ) (fun x => σ x ∉ rim σ τ s) s c)
      (hb : IsFirst σ (fun x => x ∈ rim σ τ s) c b) (h : σ b ≠ c)
  | inner (hc : IsCollared σ τ s) (hb : σ (τ (σ s)) = b) (hbs : b ≠ s) (ho : σ c = τ (σ s))
      (h : σ (σ (σ b)) ≠ b)

/-- The graphs without partner: one disc around the circle, or two of which the second one is a
triangle. -/
structure IsCritical (σ τ : Perm ℕ) (s : ℕ) : Prop where
  isCollared : IsCollared σ τ s
  eq : σ (τ (σ s)) = s ∨ σ (σ (σ (σ (τ (σ s))))) = σ (τ (σ s)) ∧ σ (τ (σ (τ (σ s)))) = s

/-- The end of the edge is unique. -/
theorem IsPresent.unique (h : IsPresent σ τ s r) (h' : IsPresent σ τ s r') : r = r' := by
  cases h with
  | outer e hc he hr h =>
    cases h' with
    | outer e' hc' he' hr' h' =>
      obtain rfl := he.unique he'
      exact hr.unique hr'
    | inner hc' => exact absurd hc' hc
  | inner hc hr =>
    cases h' with
    | outer e' hc' => exact absurd hc hc'
    | inner hc' hr' => exact hr.symm.trans hr'

/-- The corners of the missing edge are unique. -/
theorem IsPivot.unique {b' c' : ℕ} (h : IsPivot σ τ s b c) (h' : IsPivot σ τ s b' c') :
    b = b' ∧ c = c' := by
  cases h with
  | outer hc he hb h =>
    cases h' with
    | outer hc' he' hb' h' =>
      obtain rfl := he.unique he'
      exact ⟨hb.unique hb', rfl⟩
    | inner hc' => exact absurd hc' hc
  | inner hc hb _ ho =>
    cases h' with
    | outer hc' => exact absurd hc hc'
    | inner hc' hb' _ ho' => exact ⟨hb.symm.trans hb', σ.injective (ho.trans ho'.symm)⟩

/-- If the edge is missing, it is not there. -/
theorem IsPivot.not_isPresent (h : IsPivot σ τ s b c) : ¬ IsPresent σ τ s r := by
  intro h'
  cases h with
  | outer hc he hb h =>
    cases h' with
    | outer e hc' he' hr h' =>
      obtain rfl := he.unique he'
      exact h (by rw [hb.unique hr, h'])
    | inner hc' => exact hc hc'
  | inner hc hb hbs ho h =>
    cases h' with
    | outer e hc' => exact hc' hc
    | inner hc' hr hrs h' => exact h (by rw [← hb, hr, h'])

/-- The graphs without partner do not have the edge. -/
theorem IsCritical.not_isPresent (h : IsCritical σ τ s) : ¬ IsPresent σ τ s r := by
  rintro (⟨e, hc⟩ | ⟨hc, rfl, hrs, h', hk⟩)
  · exact hc h.isCollared
  · exact h.eq.elim hrs fun h => hk h.2

/-- The slot before the first one at which a disc leaves the circle is on the circle. -/
theorem symm_mem_rim (hτ : ∀ x, τ (τ x) = x) (hs : τ s = s)
    (he : IsFirst (σ * τ) (fun x => σ x ∉ rim σ τ s) s e) : ∃ y ∈ rim σ τ s, σ y = e := by
  obtain ⟨n, rfl, -, h⟩ := he
  refine ⟨τ (((σ * τ) ^ n) s), ?_, by rw [pow_succ', Perm.mul_apply, Perm.mul_apply]⟩
  rw [opposite_mem_rim_iff hτ]
  cases n with
  | zero => exact next_self_mem_rim hs
  | succ n => exact not_not.1 (h n n.lt_succ_self)

/-- **Every graph is paired or critical.** -/
theorem IsAlone.cases (h : IsAlone σ τ s) (hτ : ∀ x, τ (τ x) = x)
    (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x) (hg : ∀ x, ∃ n : ℕ, ((σ * τ) ^ (n + 1)) x = x) :
    (∃ r, IsPresent σ τ s r) ∨ IsCritical σ τ s ∨ ∃ b c, IsPivot σ τ s b c := by
  by_cases hc : IsCollared σ τ s
  · by_cases h₁ : σ (τ (σ s)) = s
    · exact Or.inr (Or.inl ⟨hc, Or.inl h₁⟩)
    by_cases h₂ : σ (σ (σ (σ (τ (σ s))))) = σ (τ (σ s))
    · by_cases h₃ : σ (τ (σ (τ (σ s)))) = s
      · exact Or.inr (Or.inl ⟨hc, Or.inr ⟨h₂, h₃⟩⟩)
      · exact Or.inl ⟨_, .inner hc rfl h₁ h₂ h₃⟩
    · exact Or.inr (Or.inr ⟨_, σ.symm (τ (σ s)), .inner hc rfl h₁ (σ.apply_symm_apply _) h₂⟩)
  · obtain ⟨x, hx, hx'⟩ := h.exists_leave
    obtain ⟨e, he⟩ := exists_isFirst (P := fun x => σ x ∉ rim σ τ s) (hg s) hx hx'
    obtain ⟨y, hy, rfl⟩ := symm_mem_rim hτ h.opposite_self he
    obtain ⟨f, hf⟩ := exists_isFirst (P := fun x => x ∈ rim σ τ s) (hσ (σ y))
      (sameCycle_apply_left.2 (.refl σ y)) hy
    by_cases h₁ : σ f = σ y
    · exact Or.inl ⟨f, .outer _ hc he hf h₁⟩
    · exact Or.inr (Or.inr ⟨_, _, .outer hc he hf h₁⟩)

namespace IsChord

variable (h : IsChord σ τ σ' τ' p q b c)

include h

/-- A chord leaves a slot alone on its boundary circle. -/
theorem isAlone (hsp : s ≠ p) (hsq : s ≠ q) (ha : IsAlone σ τ s) : IsAlone σ' τ' s where
  opposite_self := by rw [h.opposite_of_ne hsp hsq, ha.opposite_self]
  eq_of_opposite x hx hx' := by
    have hxp : x ≠ p := fun e => h.ne'.1 (by rw [← h.opposite_p, ← e, hx'])
    have hxq : x ≠ q := fun e => h.ne'.1 (by rw [← h.opposite_q, ← e, hx'])
    exact ha.eq_of_opposite x ((h.mem_rim_iff hsp hsq hxp hxq).1 hx)
      ((h.opposite_of_ne hxp hxq).symm.trans hx')
  exists_leave := by
    obtain ⟨x, hx, hx'⟩ := ha.exists_leave
    have hxp : x ≠ p := fun e => h.p_notMem_rim hsp (e ▸ hx)
    have hxq : x ≠ q := fun e => h.q_notMem_rim hsq (e ▸ hx)
    exact ⟨x, (h.mem_rim_iff hsp hsq hxp hxq).2 hx, by rwa [h.next_mem_rim_iff hsp hsq hxp hxq]⟩

/-- Removing an edge between two discs leaves a slot alone on its boundary circle. -/
theorem isAlone_of (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x) (ha : IsAlone σ' τ' s) :
    IsAlone σ τ s := by
  have hsp : s ≠ p := fun e => h.ne'.1 (by rw [← h.opposite_p, ← e, ha.opposite_self])
  have hsq : s ≠ q := fun e => h.ne'.1 (by rw [← h.opposite_q, ← e, ha.opposite_self])
  refine ⟨(h.opposite_of_ne hsp hsq).symm.trans ha.opposite_self, fun x hx hx' => ?_, ?_⟩
  · have hxp : x ≠ p := fun e => h.p_notMem_rim hsp (e ▸ hx)
    have hxq : x ≠ q := fun e => h.q_notMem_rim hsq (e ▸ hx)
    exact ha.eq_of_opposite x ((h.mem_rim_iff hsp hsq hxp hxq).2 hx)
      ((h.opposite_of_ne hxp hxq).trans hx')
  · -- an end of the chord on the circle whose other side is off it
    have key {b c : ℕ} (hbc : σ.SameCycle b c) (hb : b ∈ rim σ τ s) (hc : c ∉ rim σ τ s) :
        ∃ x ∈ rim σ τ s, σ x ∉ rim σ τ s := by
      by_contra! hx
      obtain ⟨e, he⟩ := exists_isFirst (P := fun x => x ∉ rim σ τ s) (hσ b) hbc hc
      obtain ⟨n, rfl, h₁, -⟩ := he
      have h₂ (m : ℕ) : (σ ^ m) b ∈ rim σ τ s := by
        induction m with
        | zero => exact hb
        | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hx _ ih
      exact h₁ (h₂ _)
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
    obtain ⟨x, hx, hx'⟩ := ha.exists_leave
    by_cases hxp : x = p
    · rw [hxp, h.p_mem_rim_iff hsp hsq] at hx
      rw [hxp, h.next_p, h.mem_rim_iff hsp hsq h₃.symm h₅.symm] at hx'
      exact key h.same hx hx'
    by_cases hxq : x = q
    · rw [hxq, h.q_mem_rim_iff hsp hsq] at hx
      rw [hxq, h.next_q, h.mem_rim_iff hsp hsq h₂.symm h₄.symm] at hx'
      exact key h.same.symm hx hx'
    exact ⟨x, (h.mem_rim_iff hsp hsq hxp hxq).1 hx, by rwa [← h.next_mem_rim_iff hsp hsq hxp hxq]⟩

/-- A chord between two corners on the circle catches the first slot on the circle if it ends
there. -/
theorem isFirst_rim (hsp : s ≠ p) (hsq : s ≠ q) (hb : b ∈ rim σ τ s) (hc : c ∈ rim σ τ s)
    (hep : e ≠ p) (heq : e ≠ q) (hf : IsFirst σ (fun x => x ∈ rim σ τ s) e f) :
    f = b ∧ IsFirst σ' (fun x => x ∈ rim σ' τ' s) e p ∨
      f = c ∧ IsFirst σ' (fun x => x ∈ rim σ' τ' s) e q ∨
        f ≠ b ∧ f ≠ c ∧ IsFirst σ' (fun x => x ∈ rim σ' τ' s) e f :=
  h.isFirst_mem (fun _ => h.mem_rim_iff hsp hsq) hb hc ((h.p_mem_rim_iff hsp hsq).2 hb)
    ((h.q_mem_rim_iff hsp hsq).2 hc) hep heq hf

/-- The first slot at which a disc leaves the circle stays, if both ends of the chord are on the
circle. -/
theorem isFirst_leave (hsp : s ≠ p) (hsq : s ≠ q) (hb : b ∈ rim σ τ s) (hc : c ∈ rim σ τ s)
    (he : IsFirst (σ * τ) (fun x => σ x ∉ rim σ τ s) s e) :
    IsFirst (σ' * τ') (fun x => σ' x ∉ rim σ' τ' s) s e := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  refine h.isFirst hsp hsq ?_ ?_ (fun x hx hx' => not_congr (h.next_mem_rim_iff hsp hsq hx hx')) he
  · rw [h.next_p, h.mem_rim_iff hsp hsq h₃.symm h₅.symm]
    exact not_not.2 hc
  · rw [h.next_q, h.mem_rim_iff hsp hsq h₂.symm h₄.symm]
    exact not_not.2 hb

end IsChord

/-- Adding the missing edge makes no collar. -/
theorem IsPivot.not_isCollared (hv : IsPivot σ τ s b c) (hc : ¬ IsCollared σ τ s)
    (h : IsChord σ τ σ' τ' p q b c) (hs : τ s = s) (hsp : s ≠ p) (hsq : s ≠ q) :
    ¬ IsCollared σ' τ' s := by
  cases hv with
  | outer _ he hb =>
    intro hc'
    have h₁ : IsFirst (σ' * τ') (fun x => σ' x ∉ rim σ' τ' s) s (σ' s) :=
      ⟨0, by simp [(h.opposite_of_ne hsp hsq).trans hs], hc'.1,
        fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    exact hsp (σ'.injective ((h₁.unique (h.isFirst_leave hsp hsq hb.prop he.sameCycle he)).trans
      h.next_p.symm))
  | inner hc' => exact absurd hc' hc

/-- **Adding the missing edge.** -/
theorem IsPivot.isPresent (hv : IsPivot σ τ s b c) (h : IsChord σ τ σ' τ' p q b c)
    (hs : τ s = s) (hsp : s ≠ p) (hsq : s ≠ q) : IsPresent σ' τ' s p := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  cases hv with
  | outer hc he hb hbc =>
    have hcS : c ∈ rim σ τ s := he.sameCycle
    refine .outer c (IsPivot.not_isCollared (.outer hc he hb hbc) hc h hs hsp hsq)
      (h.isFirst_leave hsp hsq hb.prop hcS he) ?_ h.next_p
    rcases h.isFirst_rim hsp hsq hb.prop hcS h₃.symm h₅.symm hb with h₇ | h₇ | h₇
    · exact h₇.2
    · exact absurd h₇.1 h₆
    · exact absurd rfl h₇.1
  | inner hc hb hbs ho hbb =>
    have hS : σ s ∈ rim σ τ s := next_self_mem_rim hs
    have hbS : b ∈ rim σ τ s := hb ▸ next_mem_rim_iff.2 hS
    have hsb : σ s ≠ b := fun e =>
      hbs (e.symm.trans (τ.injective (hs.trans (σ.injective (e.trans hb.symm)))).symm)
    have hsc : σ s ≠ c := fun e => by
      have h₇ : σ.SameCycle s b := ⟨3, by
        rw [show (3 : ℤ) = 1 + 1 + 1 by rfl, zpow_add, zpow_add, zpow_one, Perm.mul_apply,
          Perm.mul_apply, e, ho, hb]⟩
      rcases hc.2 b hbS h₇ with h₈ | h₈
      · exact hbs h₈
      · exact h₆ (h₈.trans e)
    have h₇ : σ' s = σ s := h.next_of_ne hsp hsq hsb hsc
    obtain ⟨h₈, h₉⟩ := h.next_ne hsp hsq
    have h₁₀ : σ' (τ (σ s)) = p := h.next_eq_p hb
    refine .inner (h.isCollared hs hsp hsq hc) (by rw [h₇, h.opposite_of_ne h₈ h₉, h₁₀]) hsp.symm ?_
      (by rwa [h.opposite_p, h.next_q])
    have h₁₁ : σ c ≠ b := fun e => hbb (by
      have : σ b = b := (congrArg σ (e.symm.trans ho)).trans hb
      rw [this, this, this])
    have h₁₂ : σ c ≠ c := fun e => h₆ (h.same.symm.eq_of_left e).symm
    rw [h.next_p, h.next_of_ne h₃.symm h₅.symm h₁₁ h₁₂, ho, h₁₀]

/-- An edge of the pairing at a collared circle does not meet the disc of `s`. -/
theorem IsPresent.not_sameCycle (hr : IsPresent σ' τ' s p) (hc : IsCollared σ' τ' s)
    (h : IsChord σ τ σ' τ' p q b c) (hs : τ s = s) (hsp : s ≠ p) (hsq : s ≠ q) :
    ¬ σ'.SameCycle s p ∧ ¬ σ'.SameCycle s q := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  have hs' : τ' s = s := (h.opposite_of_ne hsp hsq).trans hs
  cases hr with
  | outer e hc' => exact absurd hc hc'
  | inner _ hr hrs h3 hk =>
    have hbs : b ≠ s := by rwa [h.opposite_p, h.next_q] at hk
    have hpS : p ∈ rim σ' τ' s := hr ▸ next_mem_rim_iff.2 (next_self_mem_rim hs')
    constructor
    · intro h₉
      rcases hc.2 p hpS h₉ with h₁₀ | h₁₀
      · exact hrs h₁₀
      · rw [← h₁₀, h.opposite_p, h.next_q] at hr
        exact h₂ hr.symm
    · intro h₁₀
      have hbS : b ∈ rim σ' τ' s := (h.mem_rim_iff hsp hsq h₂.symm h₄.symm).2
        ((h.p_mem_rim_iff hsp hsq).1 hpS)
      rcases hc.2 b hbS (h₁₀.trans h.sameCycle_q) with h₁₁ | h₁₁
      · exact hbs h₁₁
      · exact hsq (σ'.injective (h₁₁.symm.trans h.next_q.symm))

/-- **Removing the edge.** -/
theorem IsPresent.isPivot (hr : IsPresent σ' τ' s p) (h : IsChord σ τ σ' τ' p q b c)
    (ha : IsAlone σ τ s) (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x)
    (hg : ∀ x, ∃ n : ℕ, ((σ * τ) ^ (n + 1)) x = x) (hsp : s ≠ p) (hsq : s ≠ q) :
    IsPivot σ τ s b c := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  have hs := ha.opposite_self
  have hs' : τ' s = s := (h.opposite_of_ne hsp hsq).trans hs
  cases hr with
  | outer e hc he hr hpe =>
    obtain rfl : c = e := h.next_p.symm.trans hpe
    have hbS : b ∈ rim σ τ s := (h.p_mem_rim_iff hsp hsq).1 hr.prop
    have hcS : c ∈ rim σ τ s := (h.mem_rim_iff hsp hsq h₃.symm h₅.symm).1 he.sameCycle
    refine .outer (fun hc' => hc (h.isCollared hs hsp hsq hc')) ?_ ?_ fun e =>
      h.next_b_ne (h.next_eq_q e)
    · obtain ⟨x, hx, hx'⟩ := ha.exists_leave
      obtain ⟨e, he₁⟩ := exists_isFirst (P := fun x => σ x ∉ rim σ τ s) (hg s) hx hx'
      exact he.unique (h.isFirst_leave hsp hsq hbS hcS he₁) ▸ he₁
    · obtain ⟨f, hf⟩ := exists_isFirst (P := fun x => x ∈ rim σ τ s) (hσ c) h.same.symm hbS
      rcases h.isFirst_rim hsp hsq hbS hcS h₃.symm h₅.symm hf with h₇ | h₇ | h₇
      · exact h₇.1 ▸ hf
      · exact absurd (hr.unique h₇.2) h₁
      · have h₈ : p = f := hr.unique h₇.2.2
        exact absurd (hf.sameCycle.eq_of_right (h₈ ▸ h.next_left)) (h₈ ▸ h₃.symm)
  | inner hc hr hrs h3 hk =>
    have hbs : b ≠ s := by rwa [h.opposite_p, h.next_q] at hk
    obtain ⟨h₉, h₁₀⟩ := IsPresent.not_sameCycle (.inner hc hr hrs h3 hk) hc h hs hsp hsq
    obtain ⟨hc', h₁₁⟩ := h.isCollared_of_not hsp hsq h₉ h₁₀ hc
    obtain ⟨h₁₂, h₁₃⟩ := h.next_ne hsp hsq
    obtain ⟨h₁₄, h₁₅⟩ := h.opposite_ne h₁₂ h₁₃
    rw [h₁₁, h.opposite_of_ne h₁₂ h₁₃] at hr
    have hb : σ (τ (σ s)) = b := by
      rcases h.next_cases h₁₄ h₁₅ with ⟨h₁₆, -⟩ | ⟨-, h₁₆⟩ | ⟨-, -, h₁₆⟩
      · exact h₁₆
      · exact absurd (hr.symm.trans h₁₆) h₁
      · exact absurd (h₁₆.symm.trans hr) (h.next_ne h₁₄ h₁₅).1
    rw [h.next_p] at h3
    have h₁₆ : σ' c = τ (σ s) := σ'.injective (h3.trans hr.symm)
    have ho : σ c = τ (σ s) := by
      rcases h.next_cases h₃.symm h₅.symm with ⟨-, h₁₇⟩ | ⟨-, h₁₇⟩ | ⟨-, -, h₁₇⟩
      · exact absurd (h₁₆.symm.trans h₁₇) h₁₄
      · exact absurd (h₁₆.symm.trans h₁₇) h₁₅
      · exact h₁₇.symm.trans h₁₆
    exact .inner hc' hb hbs ho fun e => h.next_b_ne (h.next_eq_q
      (σ.injective ((σ.injective (e.trans hb.symm)).trans ho.symm)))

end FurtherNotions.CircleCap
