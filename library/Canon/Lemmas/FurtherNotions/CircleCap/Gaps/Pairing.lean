/-
The pairing of ribbon graphs at several boundary circles.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Corners
import Canon.Lemmas.FurtherNotions.CircleCap.Edge
import Canon.Lemmas.FurtherNotions.CircleCap.Rename

/-!
# The pairing at several boundary circles

Let `s i` be slots with boundaries, and `R` the set of the corners on their boundary circles.  A
*gap* is a part of a disc between two corners in `R`, with at least one corner that is not.  Ribbon
graphs are paired by adding or removing the edge that cuts off the first gap.

## Main definitions

* `FurtherNotions.CircleCap.IsGap`: gaps.
* `FurtherNotions.CircleCap.IsHead`: the first point with a property on the circles.
* `FurtherNotions.CircleCap.IsCutOff`, `FurtherNotions.CircleCap.IsUncut`: the edge of the pairing is there,
  or missing.

## Main results

* `FurtherNotions.CircleCap.isUncut_iff`: adding and removing the edge of the pairing.
* `FurtherNotions.CircleCap.IsUncut.ncard_lt`: the pairing is acyclic.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization

variable {ι : Type*} {σ τ σ' τ' σ₁ τ₁ : Perm ℕ} {s : ι → ℕ} {p q b c x y e f r q₁ b₁ c₁ : ℕ}
  {R R' : Set ℕ}

/-- Between the corners before `e` and before `b` a disc leaves the set `R` of corners.  The way
back from `b` to `e` is not along a boundary. -/
structure IsGap (σ τ : Perm ℕ) (R : Set ℕ) (e b : ℕ) : Prop where
  mem : e ∈ R
  next_notMem : σ e ∉ R
  isFirst : IsFirst σ (fun x => x ∈ R) e b
  ne : b ≠ e
  opposite_ne : σ b = e → τ b ≠ b

/-- The end of a gap is unique. -/
theorem IsGap.unique {b' : ℕ} (h : IsGap σ τ R e b) (h' : IsGap σ τ R e b') : b = b' :=
  h.isFirst.unique h'.isFirst

/-- The only point of a cycle with a property. -/
theorem IsFirst.eq_of_self {g : Perm ℕ} {P : ℕ → Prop} (h : IsFirst g P e e)
    (hx : g.SameCycle e x) (hP : P x) : x = e := by
  obtain ⟨n, hn, -, h₂⟩ := h
  obtain ⟨m, hm, rfl⟩ := exists_pow_of_sameCycle hn hx
  cases m with
  | zero => rfl
  | succ m => exact absurd hP (h₂ m (by omega))

namespace IsChord

variable (h : IsChord σ τ σ' τ' p q b c)

variable (hs : ∀ i, s i ≠ p ∧ s i ≠ q)

include h hs

/-- A chord between two corners on the circles keeps the beginnings of gaps. -/
theorem exists_isGap_iff (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x) (hb : b ∈ rimCorners σ τ s)
    (hc : c ∈ rimCorners σ τ s) (hp : x ≠ p) (hq : x ≠ q) :
    (∃ f, IsGap σ' τ' (rimCorners σ' τ' s) x f) ↔ ∃ f, IsGap σ τ (rimCorners σ τ s) x f := by
  have hn := h.next_mem_rimCorners_iff hs hp hq
  have hm := h.mem_rimCorners_iff hs hp hq
  -- the first corner on the circles is an end of the chord
  have key {p q b c : ℕ} (h : IsChord σ τ σ' τ' p q b c) (hc : c ∈ rimCorners σ τ s)
      (hf : IsFirst σ (fun x => x ∈ rimCorners σ τ s) x b) : b ≠ x ∧ σ b ≠ x := by
    obtain ⟨-, -, -, -, -, h₆⟩ := h.ne'
    refine ⟨?_, fun e => ?_⟩
    · rintro rfl
      exact h₆ (hf.eq_of_self h.same hc).symm
    · rcases hf.eq_or_eq e (hf.sameCycle.trans h.same) hc with rfl | h₇
      · exact h.next_b_ne (h.next_eq_q e)
      · exact h₆ h₇.symm
  constructor
  · rintro ⟨f', hf'⟩
    obtain ⟨f, hf⟩ := exists_isFirst (P := fun x => x ∈ rimCorners σ τ s) (hσ x) (.refl σ x)
      (hm.1 hf'.mem)
    obtain ⟨hfp, hfq⟩ := h.ne_of_mem_rimCorners hs hf.prop
    obtain ⟨h₁, h₂⟩ : f ≠ x ∧ (σ f = x → τ f ≠ f) := by
      rcases h.isFirst_rimCorners hs hb hc hp hq hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h₁, h₂, h₃⟩
      · exact ⟨(key h hc hf).1, fun e => absurd e (key h hc hf).2⟩
      · exact ⟨(key h.symm hb hf).1, fun e => absurd e (key h.symm hb hf).2⟩
      · obtain rfl := hf'.isFirst.unique h₃
        refine ⟨hf'.ne, fun e he => ?_⟩
        rcases h.next_cases hfp hfq with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨-, -, h₄⟩
        · obtain rfl := e.symm.trans h₄
          exact (hf.eq_or_eq e h.same hc).elim (fun e => h.ne'.2.2.2.2.2 e.symm)
            fun e => h₂ e.symm
        · obtain rfl := e.symm.trans h₄
          exact (hf.eq_or_eq e h.same.symm hb).elim h.ne'.2.2.2.2.2 fun e => h₁ e.symm
        · exact hf'.opposite_ne (h₄.trans e) ((h.opposite_of_ne hfp hfq).trans he)
    exact ⟨f, hm.1 hf'.mem, mt hn.2 hf'.next_notMem, hf, h₁, h₂⟩
  · rintro ⟨f, hf⟩
    obtain ⟨hfp, hfq⟩ := h.ne_of_mem_rimCorners hs hf.isFirst.prop
    rcases h.isFirst_rimCorners hs hb hc hp hq hf.isFirst with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ | ⟨-, -, h₁⟩
    · exact ⟨p, hm.2 hf.mem, mt hn.1 hf.next_notMem, h₁, hp.symm,
        fun _ => h.opposite_p.trans_ne h.ne'.1.symm⟩
    · exact ⟨q, hm.2 hf.mem, mt hn.1 hf.next_notMem, h₁, hq.symm,
        fun _ => h.opposite_q.trans_ne h.ne'.1⟩
    · refine ⟨f, hm.2 hf.mem, mt hn.1 hf.next_notMem, h₁, hf.ne, fun e => ?_⟩
      rw [h.opposite_of_ne hfp hfq]
      refine hf.opposite_ne ?_
      rcases h.next_cases hfp hfq with ⟨-, h₂⟩ | ⟨-, h₂⟩ | ⟨-, -, h₂⟩
      · exact absurd (e.symm.trans h₂) hp
      · exact absurd (e.symm.trans h₂) hq
      · exact h₂.symm.trans e

end IsChord

variable [LinearOrder ι]

/-- The first point with the property `P` on the walks round the circles, one after the other. -/
def IsHead (σ τ : Perm ℕ) (s : ι → ℕ) (P : ℕ → Prop) (e : ℕ) : Prop :=
  ∃ i, IsFirst (σ * τ) P (s i) e ∧ ∀ j < i, ∀ x ∈ rim σ τ (s j), ¬ P x

namespace IsHead

variable {P P' : ℕ → Prop}

/-- The first point has the property. -/
theorem prop (h : IsHead σ τ s P e) : P e := by
  obtain ⟨i, h, -⟩ := h
  exact h.prop

/-- The first point is unique. -/
theorem unique (h : IsHead σ τ s P e) (h' : IsHead σ τ s P f) : e = f := by
  obtain ⟨i, h₁, h₂⟩ := h
  obtain ⟨j, h₃, h₄⟩ := h'
  obtain h | rfl | h := lt_trichotomy i j
  · exact absurd h₁.prop (h₄ i h e h₁.sameCycle)
  · exact h₁.unique h₃
  · exact absurd h₃.prop (h₂ j h f h₃.sameCycle)

/-- There is a first point if there is one. -/
theorem exists_of_mem [WellFoundedLT ι] (hg : ∀ x, ∃ n : ℕ, ((σ * τ) ^ (n + 1)) x = x)
    (hx : x ∈ rimCorners σ τ s) (hP : P x) : ∃ e, IsHead σ τ s P e := by
  obtain ⟨i, ⟨x, hx, hP⟩, hi⟩ := wellFounded_lt.has_min {i | ∃ x ∈ rim σ τ (s i), P x}
    (hx.imp fun i hi => ⟨x, hi, hP⟩)
  obtain ⟨e, he⟩ := exists_isFirst (hg (s i)) hx hP
  exact ⟨e, i, he, fun j hj y hy hPy => hi j ⟨y, hy, hPy⟩ hj⟩

/-- A chord keeps the first point with a property that its ends do not have. -/
theorem of_isChord (he : IsHead σ τ s P e) (h : IsChord σ τ σ' τ' p q b c)
    (hs : ∀ i, s i ≠ p ∧ s i ≠ q) (hp : ¬ P' p) (hq : ¬ P' q)
    (hP : ∀ x, x ≠ p → x ≠ q → (P' x ↔ P x)) : IsHead σ' τ' s P' e := by
  obtain ⟨i, he, hi⟩ := he
  refine ⟨i, h.isFirst (hs i).1 (hs i).2 hp hq hP he, fun j hj x hx hPx => ?_⟩
  have hxp : x ≠ p := fun e => hp (e ▸ hPx)
  have hxq : x ≠ q := fun e => hq (e ▸ hPx)
  exact hi j hj x ((h.mem_rim_iff (hs j).1 (hs j).2 hxp hxq).1 hx) ((hP x hxp hxq).1 hPx)

end IsHead

/-- The first gap begins at the corner before `e`. -/
abbrev IsFirstGap (σ τ : Perm ℕ) (s : ι → ℕ) (e : ℕ) : Prop :=
  IsHead σ τ s (fun x => ∃ b, IsGap σ τ (rimCorners σ τ s) x b) e

/-- The first gap is cut off by the edge with the end `r`. -/
def IsCutOff (σ τ : Perm ℕ) (s : ι → ℕ) (r : ℕ) : Prop :=
  IsFirstGap σ τ s (σ r) ∧ IsGap σ τ (rimCorners σ τ s) (σ r) r

/-- The first gap is not cut off.  It goes from the corner before `c` to the corner before `b`. -/
def IsUncut (σ τ : Perm ℕ) (s : ι → ℕ) (b c : ℕ) : Prop :=
  IsFirstGap σ τ s c ∧ IsGap σ τ (rimCorners σ τ s) c b ∧ σ b ≠ c

/-- The edge that cuts off the first gap is unique. -/
theorem IsCutOff.unique {r' : ℕ} (h : IsCutOff σ τ s r) (h' : IsCutOff σ τ s r') : r = r' :=
  σ.injective (h.1.unique h'.1)

/-- **The edge of the pairing joins two discs.** -/
theorem IsCutOff.not_sameCycle (h : IsCutOff σ τ s r) (hτ : ∀ x, τ (τ x) = x)
    (hs : ∀ i, τ (s i) = s i) : ¬ σ.SameCycle r (τ r) := by
  intro hc
  obtain ⟨-, hr⟩ := h
  obtain ⟨i, hi⟩ := hr.mem
  have h₁ := hr.opposite_ne rfl
  rw [← sameCycle_apply_left] at hc
  have h₂ := (hr.isFirst.eq_or_eq rfl hc ⟨i, (opposite_mem_rim_iff hτ).2 hi⟩).resolve_right h₁
  have h₃ : s i = σ r := SameCycle.eq_of_right hi (by
    rw [Function.IsFixedPt, Perm.mul_apply, ← h₂, hτ, h₂])
  exact hr.ne (by rw [← h₃, ← hs, h₃, ← h₂, hτ])

/-- The corners of the missing edge lie on one disc and are no neighbours. -/
theorem IsUncut.sameCycle (h : IsUncut σ τ s b c) :
    σ.SameCycle b c ∧ b ≠ c ∧ σ b ≠ c ∧ σ c ≠ b :=
  ⟨h.2.1.isFirst.sameCycle.symm, h.2.1.ne, h.2.2, fun e =>
    h.2.1.next_notMem (e ▸ h.2.1.isFirst.prop)⟩

/-- A chord between two corners on the circles keeps the beginning of the first gap. -/
theorem IsFirstGap.of_isChord (he : IsFirstGap σ τ s e) (h : IsChord σ τ σ' τ' p q b c)
    (hs : ∀ i, s i ≠ p ∧ s i ≠ q) (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x)
    (hb : b ∈ rimCorners σ τ s) (hc : c ∈ rimCorners σ τ s) : IsFirstGap σ' τ' s e := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  refine IsHead.of_isChord he h hs ?_ ?_ fun x => h.exists_isGap_iff hs hσ hb hc
  · exact fun ⟨f, hf⟩ => hf.next_notMem
      (h.next_p ▸ (h.mem_rimCorners_iff hs h₃.symm h₅.symm).2 hc)
  · exact fun ⟨f, hf⟩ => hf.next_notMem
      (h.next_q ▸ (h.mem_rimCorners_iff hs h₂.symm h₄.symm).2 hb)

/-- **Adding and removing the edge of the pairing.** -/
theorem isUncut_iff [WellFoundedLT ι] (h : IsChord σ τ σ' τ' p q b c)
    (hs : ∀ i, s i ≠ p ∧ s i ≠ q) (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x)
    (hg : ∀ x, ∃ n : ℕ, ((σ * τ) ^ (n + 1)) x = x) : IsUncut σ τ s b c ↔ IsCutOff σ' τ' s p := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  have hm := h.mem_rimCorners_iff hs h₃.symm h₅.symm
  have hb := h.p_mem_rimCorners_iff hs
  rw [IsCutOff, h.next_p]
  constructor
  · rintro ⟨hv, hcb, -⟩
    refine ⟨hv.of_isChord h hs hσ hcb.isFirst.prop hcb.mem, hm.2 hcb.mem, ?_, ?_, h₃,
      fun _ => h.opposite_p.trans_ne h₁.symm⟩
    · exact mt (h.next_mem_rimCorners_iff hs h₃.symm h₅.symm).1 hcb.next_notMem
    · rcases h.isFirst_rimCorners hs hcb.isFirst.prop hcb.mem h₃.symm h₅.symm hcb.isFirst with
        h₇ | h₇ | h₇
      · exact h₇.2
      · exact absurd h₇.1 h₆
      · exact absurd rfl h₇.1
  · rintro ⟨he, hr⟩
    have hbR := hb.1 hr.isFirst.prop
    have hcR := hm.1 hr.mem
    have hP := (h.exists_isGap_iff hs hσ hbR hcR h₃.symm h₅.symm).1 ⟨p, hr⟩
    obtain ⟨e, he'⟩ : ∃ e, IsFirstGap σ τ s e := IsHead.exists_of_mem hg hcR hP
    obtain rfl := (he'.of_isChord h hs hσ hbR hcR).unique he
    obtain ⟨f, hf⟩ := hP
    refine ⟨he', ?_, fun e => h.next_b_ne (h.next_eq_q e)⟩
    rcases h.isFirst_rimCorners hs hbR hcR h₃.symm h₅.symm hf.isFirst with h₇ | h₇ | h₇
    · exact h₇.1 ▸ hf
    · exact absurd (hr.isFirst.unique h₇.2) h₁
    · exact absurd (hr.isFirst.unique h₇.2.2).symm (h.ne_of_mem_rimCorners hs hf.isFirst.prop).1

/-- **The pairing is acyclic**: another edge followed by the removal of the edge of the pairing
lowers the number of corners on the circles that are followed by another one. -/
theorem IsUncut.ncard_lt {b' c' : ℕ} (hv : IsUncut σ τ s b c) (h : IsChord σ τ σ' τ' p q b' c')
    (hs : ∀ i, s i ≠ p ∧ s i ≠ q) (hσ : ∀ x, ∃ n : ℕ, (σ ^ (n + 1)) x = x)
    (hbc : ¬ (b' = b ∧ c' = c)) (hcb : ¬ (c' = b ∧ b' = c)) (hr : IsCutOff σ' τ' s r)
    (h' : IsChord σ₁ τ₁ σ' τ' r q₁ b₁ c₁) (hs' : ∀ i, s i ≠ r ∧ s i ≠ q₁)
    (hv' : IsUncut σ₁ τ₁ s b₁ c₁) (hf : (rimCorners σ τ s).Finite)
    (hf' : (rimCorners σ₁ τ₁ s).Finite) :
    {x ∈ rimCorners σ₁ τ₁ s | σ₁ x ∈ rimCorners σ₁ τ₁ s}.ncard <
      {x ∈ rimCorners σ τ s | σ x ∈ rimCorners σ τ s}.ncard := by
  have h₁ := (h'.ncard_rimCorners hs' hf').1 ⟨hv'.2.1.isFirst.prop, hv'.2.1.mem⟩
  by_cases hR : b' ∈ rimCorners σ τ s ∧ c' ∈ rimCorners σ τ s
  · exfalso
    have he := (hv.1.of_isChord h hs hσ hR.1 hR.2).unique hr.1
    obtain ⟨h₂, h₃⟩ := h.ne_of_mem_rimCorners hs hv.2.1.mem
    rw [IsCutOff, ← he] at hr
    rcases h.isFirst_rimCorners hs hR.1 hR.2 h₂ h₃ hv.2.1.isFirst with ⟨rfl, h₄⟩ | ⟨rfl, h₄⟩ |
      ⟨-, -, h₄⟩
    · obtain rfl := hr.2.isFirst.unique h₄
      exact hbc ⟨rfl, h.next_p.symm.trans he.symm⟩
    · obtain rfl := hr.2.isFirst.unique h₄
      exact hcb ⟨rfl, h.next_q.symm.trans he.symm⟩
    · obtain rfl := hr.2.isFirst.unique h₄
      obtain ⟨h₅, h₆⟩ := h.ne_of_mem_rimCorners hs hv.2.1.isFirst.prop
      rcases h.next_cases h₅ h₆ with ⟨-, h₇⟩ | ⟨-, h₇⟩ | ⟨-, -, h₇⟩
      · exact h₂ (he.trans h₇)
      · exact h₃ (he.trans h₇)
      · exact hv.2.2 (h₇.symm.trans he.symm)
  · rw [← (h.ncard_rimCorners hs hf).2 hR, h₁]
    omega

/-- Renaming keeps gaps. -/
theorem IsGap.rename {g : Perm ℕ} (hσ : ∀ a, σ' (g a) = g (σ a)) (hτ : ∀ a, τ' (g a) = g (τ a))
    (hR : ∀ a, g a ∈ R' ↔ a ∈ R) (h : IsGap σ τ R e b) : IsGap σ' τ' R' (g e) (g b) where
  mem := (hR e).2 h.mem
  next_notMem := by rw [hσ, hR]; exact h.next_notMem
  isFirst := h.isFirst.rename hσ hR
  ne := g.injective.ne h.ne
  opposite_ne he := by
    rw [hτ]
    exact g.injective.ne (h.opposite_ne (g.injective ((hσ b).symm.trans he)))

/-- **Renaming** keeps the edge of the pairing. -/
theorem IsCutOff.rename {g : Perm ℕ} (hσ : ∀ a, σ' (g a) = g (σ a)) (hτ : ∀ a, τ' (g a) = g (τ a))
    (h : IsCutOff σ τ s r) : IsCutOff σ' τ' (g • s) (g r) := by
  have hR (x : ℕ) : g x ∈ rimCorners σ' τ' (g • s) ↔ x ∈ rimCorners σ τ s :=
    exists_congr fun i => mem_rim_rename_iff hσ hτ
  have hP (x : ℕ) : (∃ b, IsGap σ' τ' (rimCorners σ' τ' (g • s)) (g x) b) ↔
      ∃ b, IsGap σ τ (rimCorners σ τ s) x b := by
    refine ⟨fun ⟨b, hb⟩ => ⟨g.symm b, ?_⟩, fun ⟨b, hb⟩ => ⟨g b, hb.rename hσ hτ hR⟩⟩
    have := hb.rename (σ' := σ) (τ' := τ) (R' := rimCorners σ τ s) (g := g.symm) (fun a => ?_)
      (fun a => ?_) fun a => ?_
    · simpa using this
    · rw [eq_symm_apply, ← hσ, apply_symm_apply]
    · rw [eq_symm_apply, ← hτ, apply_symm_apply]
    · rw [← hR, apply_symm_apply]
  obtain ⟨⟨i, h₁, h₂⟩, h₃⟩ := h
  rw [IsCutOff, hσ]
  refine ⟨⟨i, h₁.rename (fun a => ?_) hP, fun j hj => g.surjective.forall.2 fun x hx => ?_⟩,
    h₃.rename hσ hτ hR⟩
  · rw [Perm.mul_apply, Perm.mul_apply, hτ, hσ]
  · exact mt (hP x).1 (h₂ j hj x ((mem_rim_rename_iff hσ hτ).1 hx))

end FurtherNotions.CircleCap
