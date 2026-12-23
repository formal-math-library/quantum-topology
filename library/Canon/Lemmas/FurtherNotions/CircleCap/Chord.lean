/-
Cutting a disc of a ribbon graph along a chord, in terms of permutations.
-/
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface

/-!
# Chords

A cell made of discs is given by two permutations of its slots: `σ` goes to the next slot of a disc
and `τ` to the other end of an edge.  The rim of a slot `s` is the set of the slots for which the
corner before them lies on the same boundary circle as the corner before `s`; it is a cycle of
`σ * τ`.  A chord from the corner before `b` to the corner before `c` of one disc cuts the disc in
two; its ends are a new slot `p` before `c` and a new slot `q` before `b`.

## Main definitions

* `FurtherNotions.CircleCap.rim`: the slots after the corners of a boundary circle.
* `FurtherNotions.CircleCap.IsFirst`: the first point of an orbit with a property.
* `FurtherNotions.CircleCap.IsChord`: cutting along a chord.

## Main results

* `FurtherNotions.CircleCap.IsChord.mem_rim_iff`: a chord does not change the boundary circles.
* `FurtherNotions.CircleCap.IsChord.isFirst`: nor the order of the old slots on them.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization

variable {σ τ σ' τ' : Perm ℕ} {s p q b c x y e e' : ℕ} {P P' : ℕ → Prop}

/-- The slots for which the corner before them lies on the boundary circle of the corner before
`s`. -/
def rim (σ τ : Perm ℕ) (s : ℕ) : Set ℕ := {x | (σ * τ).SameCycle s x}

/-- The slot itself. -/
theorem self_mem_rim : s ∈ rim σ τ s := SameCycle.refl _ _

/-- The next slot after a corner of the circle. -/
theorem next_mem_rim_iff : σ (τ x) ∈ rim σ τ s ↔ x ∈ rim σ τ s := sameCycle_apply_right

/-- `e` is the first point with the property `P` on the way of `g` from `s`, not counting `s`. -/
def IsFirst (g : Perm ℕ) (P : ℕ → Prop) (s e : ℕ) : Prop :=
  ∃ n : ℕ, (g ^ (n + 1)) s = e ∧ P e ∧ ∀ m < n, ¬ P ((g ^ (m + 1)) s)

/-- The first point has the property. -/
theorem IsFirst.prop {g : Perm ℕ} (h : IsFirst g P s e) : P e := by
  obtain ⟨n, rfl, h, -⟩ := h
  exact h

/-- The first point is on the cycle. -/
theorem IsFirst.sameCycle {g : Perm ℕ} (h : IsFirst g P s e) : g.SameCycle s e := by
  obtain ⟨n, rfl, -⟩ := h
  exact ⟨(n + 1 : ℕ), by rw [zpow_natCast]⟩

/-- The first point is unique. -/
theorem IsFirst.unique {g : Perm ℕ} (h : IsFirst g P s e) (h' : IsFirst g P s e') : e = e' := by
  obtain ⟨n, rfl, h₁, h₂⟩ := h
  obtain ⟨n', rfl, h₁', h₂'⟩ := h'
  obtain h | rfl | h := lt_trichotomy n n'
  · exact absurd h₁ (h₂' n h)
  · rfl
  · exact absurd h₁' (h₂ n' h)

/-- There is a first point if there is one on the cycle and the orbit is finite. -/
theorem exists_isFirst {g : Perm ℕ} (hs : ∃ n : ℕ, (g ^ (n + 1)) s = s) (h : g.SameCycle s e)
    (he : P e) : ∃ e, IsFirst g P s e := by
  classical
  obtain ⟨k, hk⟩ := hs
  have h₁ : ∃ n : ℕ, P ((g ^ (n + 1)) s) := by
    obtain ⟨i, rfl⟩ := h
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = i + (k + 1) * (|i| + 1) :=
      ⟨(i + (k + 1) * (|i| + 1) - 1).toNat, by
        have := neg_abs_le i
        have : 0 ≤ (k : ℤ) * (|i| + 1) := by positivity
        rw [Int.toNat_of_nonneg] <;> nlinarith⟩
    refine ⟨m, ?_⟩
    have h₂ : ((g ^ (k + 1)) ^ (|i| + 1)) s = s := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = |i| + 1 := ⟨(|i| + 1).toNat, by
        rw [Int.toNat_of_nonneg]; positivity⟩
      rw [← hn, zpow_natCast]
      exact pow_apply_eq_self_of_apply_eq_self hk n
    have h₃ : (g ^ (m + 1)) s = (g ^ i) s := by
      have : (g ^ (m + 1)) = g ^ i * (g ^ (k + 1)) ^ (|i| + 1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1
      rw [this, Perm.mul_apply, h₂]
    rwa [h₃]
  exact ⟨_, Nat.find h₁, rfl, Nat.find_spec h₁, fun m hm => Nat.find_min h₁ hm⟩

/-- The permutation `g'` visits the points of `g` in the same order, with new points in between
that do not have the property. -/
theorem IsFirst.of_insert {g g' : Perm ℕ} {S : Set ℕ} (hs : s ∈ S) (hS : ∀ x ∈ S, g x ∈ S)
    (hg : ∀ x ∈ S, g' x = g x ∨ ¬ P' (g' x) ∧ g' (g' x) = g x) (hP : ∀ x ∈ S, P' x ↔ P x)
    (h : IsFirst g P s e) : IsFirst g' P' s e := by
  obtain ⟨n, rfl, h₁, h₂⟩ := h
  have mem (n : ℕ) : (g ^ n) s ∈ S := by
    induction n with
    | zero => exact hs
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hS _ ih
  have key (n : ℕ) : (∀ m < n, ¬ P ((g ^ (m + 1)) s)) →
      ∃ N : ℕ, (g' ^ N) s = (g ^ n) s ∧ ∀ m < N, ¬ P' ((g' ^ (m + 1)) s) := by
    induction n with
    | zero => exact fun _ => ⟨0, rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    | succ n ih =>
      intro h
      obtain ⟨N, hN, hN'⟩ := ih fun m hm => h m (hm.trans n.lt_succ_self)
      have h₃ : ¬ P' (g ((g ^ n) s)) := by
        rw [hP _ (hS _ (mem n)), ← Perm.mul_apply, ← pow_succ']
        exact h n n.lt_succ_self
      have h₄ : (g' ^ (N + 1)) s = g' ((g ^ n) s) := by rw [pow_succ', Perm.mul_apply, hN]
      rcases hg _ (mem n) with h₅ | ⟨h₅, h₆⟩
      · refine ⟨N + 1, by rw [h₄, h₅, pow_succ' g, Perm.mul_apply], fun m hm => ?_⟩
        obtain hm | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
        · exact hN' m hm
        · rwa [h₄, h₅]
      · have h₇ : (g' ^ (N + 2)) s = g ((g ^ n) s) := by
          rw [pow_succ', Perm.mul_apply, h₄, h₆]
        refine ⟨N + 2, by rw [h₇, pow_succ' g, Perm.mul_apply], fun m hm => ?_⟩
        obtain hm | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
        · obtain hm | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
          · exact hN' m hm
          · rwa [h₄]
        · rwa [h₇]
  obtain ⟨N, hN, hN'⟩ := key n h₂
  have h₃ : (g ^ (n + 1)) s = g ((g ^ n) s) := by rw [pow_succ', Perm.mul_apply]
  have h₄ : (g' ^ (N + 1)) s = g' ((g ^ n) s) := by rw [pow_succ', Perm.mul_apply, hN]
  have h₅ : P' ((g ^ (n + 1)) s) := (hP _ (mem _)).2 h₁
  rcases hg _ (mem n) with h₆ | ⟨h₆, h₇⟩
  · exact ⟨N, by rw [h₄, h₆, h₃], h₅, hN'⟩
  · have h₈ : (g' ^ (N + 2)) s = (g ^ (n + 1)) s := by
      rw [pow_succ', Perm.mul_apply, h₄, h₇, h₃]
    refine ⟨N + 1, h₈, h₅, fun m hm => ?_⟩
    obtain hm | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
    · exact hN' m hm
    · rwa [h₄]

/-- The permutations `σ'` and `τ'` come from `σ` and `τ` by cutting a disc along a chord from the
corner before `b` to the corner before `c`, with the new slot `p` before `c` and the new slot `q`
before `b`.  Both new discs have at least three slots. -/
structure IsChord (σ τ σ' τ' : Perm ℕ) (p q b c : ℕ) : Prop where
  next_left : σ p = p
  next_right : σ q = q
  opposite_left : τ p = p
  opposite_right : τ q = q
  ne : [p, q, b, c].Nodup
  next_eq : σ' = swap p b * swap q c * swap p q * σ
  opposite_eq : τ' = τ * swap p q
  same : σ.SameCycle b c
  separate : ¬ σ'.SameCycle p q
  next_c_ne : σ' c ≠ p
  next_b_ne : σ' b ≠ q

namespace IsChord

variable (h : IsChord σ τ σ' τ' p q b c)

include h

/-- The two ends of a chord are alike. -/
theorem symm : IsChord σ τ σ' τ' q p c b where
  next_left := h.next_right
  next_right := h.next_left
  opposite_left := h.opposite_right
  opposite_right := h.opposite_left
  ne := by have := h.ne; simp at this ⊢; tauto
  next_eq := by
    have := h.ne
    have e : swap p b * swap q c = swap q c * swap p b := by
      refine Perm.Disjoint.commute fun x => ?_
      simp only [List.nodup_cons, List.mem_cons, not_or] at this
      by_cases hp : x = p
      · subst hp; exact Or.inr (swap_apply_of_ne_of_ne this.1.1 this.1.2.2.1)
      · by_cases hb : x = b
        · subst hb
          exact Or.inr (swap_apply_of_ne_of_ne (Ne.symm this.2.1.1) this.2.2.1.1)
        · exact Or.inl (swap_apply_of_ne_of_ne hp hb)
    rw [h.next_eq, e, swap_comm p q]
  opposite_eq := by rw [h.opposite_eq, swap_comm]
  same := h.same.symm
  separate := fun h' => h.separate h'.symm
  next_c_ne := h.next_b_ne
  next_b_ne := h.next_c_ne

/-- The slots of a chord are different. -/
theorem ne' : p ≠ q ∧ p ≠ b ∧ p ≠ c ∧ q ≠ b ∧ q ≠ c ∧ b ≠ c := by
  have := h.ne
  simp at this
  tauto

/-- The next slot after the left end. -/
theorem next_p : σ' p = c := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  rw [h.next_eq]
  simp only [Perm.mul_apply, h.next_left, swap_apply_left]
  exact swap_apply_of_ne_of_ne h₃.symm h₆.symm

/-- The next slot after the right end. -/
theorem next_q : σ' q = b := h.symm.next_p

/-- The slot before the left end of the chord. -/
theorem next_eq_p (hx : σ x = b) : σ' x = p := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  rw [h.next_eq]
  simp only [Perm.mul_apply, hx]
  rw [swap_apply_of_ne_of_ne h₂.symm h₄.symm, swap_apply_of_ne_of_ne h₄.symm h₆, swap_apply_right]

/-- The slot before the right end of the chord. -/
theorem next_eq_q (hx : σ x = c) : σ' x = q := h.symm.next_eq_p hx

/-- The old slots off the chord. -/
theorem next_of_ne (hp : x ≠ p) (hq : x ≠ q) (hb : σ x ≠ b) (hc : σ x ≠ c) : σ' x = σ x := by
  have hp' : σ x ≠ p := fun e => hp (σ.injective (e.trans h.next_left.symm))
  have hq' : σ x ≠ q := fun e => hq (σ.injective (e.trans h.next_right.symm))
  rw [h.next_eq]
  simp only [Perm.mul_apply]
  rw [swap_apply_of_ne_of_ne hp' hq', swap_apply_of_ne_of_ne hq' hc, swap_apply_of_ne_of_ne hp' hb]

/-- The next slot after an old slot is the old one or one end of the chord. -/
theorem next_cases (hp : x ≠ p) (hq : x ≠ q) :
    σ x = b ∧ σ' x = p ∨ σ x = c ∧ σ' x = q ∨ σ x ≠ b ∧ σ x ≠ c ∧ σ' x = σ x := by
  by_cases hb : σ x = b
  · exact Or.inl ⟨hb, h.next_eq_p hb⟩
  · by_cases hc : σ x = c
    · exact Or.inr (Or.inl ⟨hc, h.next_eq_q hc⟩)
    · exact Or.inr (Or.inr ⟨hb, hc, h.next_of_ne hp hq hb hc⟩)

/-- The other end of the chord. -/
theorem opposite_p : τ' p = q := by
  rw [h.opposite_eq, Perm.mul_apply, swap_apply_left, h.opposite_right]

/-- The other end of the chord. -/
theorem opposite_q : τ' q = p := h.symm.opposite_p

/-- The other ends of the old edges. -/
theorem opposite_of_ne (hp : x ≠ p) (hq : x ≠ q) : τ' x = τ x := by
  rw [h.opposite_eq, Perm.mul_apply, swap_apply_of_ne_of_ne hp hq]

/-- Old slots have old slots opposite. -/
theorem opposite_ne (hp : x ≠ p) (hq : x ≠ q) : τ x ≠ p ∧ τ x ≠ q :=
  ⟨fun e => hp (τ.injective (e.trans h.opposite_left.symm)),
    fun e => hq (τ.injective (e.trans h.opposite_right.symm))⟩

/-- Old slots are followed by old slots. -/
theorem next_ne (hp : x ≠ p) (hq : x ≠ q) : σ x ≠ p ∧ σ x ≠ q :=
  ⟨fun e => hp (σ.injective (e.trans h.next_left.symm)),
    fun e => hq (σ.injective (e.trans h.next_right.symm))⟩

/-- The walk around the boundary circles passes the new slots between old ones. -/
theorem walk_cases (hp : x ≠ p) (hq : x ≠ q) :
    (σ' * τ') x = (σ * τ) x ∨
      ((σ' * τ') x = p ∨ (σ' * τ') x = q) ∧ (σ' * τ') ((σ' * τ') x) = (σ * τ) x := by
  obtain ⟨h₁, h₂⟩ := h.opposite_ne hp hq
  simp only [Perm.mul_apply]
  rw [h.opposite_of_ne hp hq]
  rcases h.next_cases h₁ h₂ with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨-, -, h₄⟩
  · exact Or.inr ⟨Or.inl h₄, by rw [h₄, h.opposite_p, h.next_q, h₃]⟩
  · exact Or.inr ⟨Or.inr h₄, by rw [h₄, h.opposite_q, h.next_p, h₃]⟩
  · exact Or.inl h₄

/-- **A chord does not change the boundary circles.** -/
theorem mem_rim_iff (hsp : s ≠ p) (hsq : s ≠ q) (hp : x ≠ p) (hq : x ≠ q) :
    x ∈ rim σ' τ' s ↔ x ∈ rim σ τ s := by
  refine (sameCycle_iff_of_firstReturn (f := σ' * τ') (f' := σ * τ) (S := {x | x ≠ p ∧ x ≠ q})
    (fun x hx => ?_) (x := s) (z := x) ⟨hsp, hsq⟩ ⟨hp, hq⟩).symm
  have h₁ := h.opposite_ne hx.1 hx.2
  have h₂ := h.next_ne h₁.1 h₁.2
  refine ⟨h₂, ?_⟩
  rcases h.walk_cases hx.1 hx.2 with h₃ | ⟨h₃, h₄⟩
  · exact ⟨1, one_pos, by rw [pow_one, h₃], fun i hi hi' => by omega⟩
  · refine ⟨2, two_pos, by rw [pow_two, Perm.mul_apply, h₄], fun i hi hi' => ?_⟩
    obtain rfl : i = 1 := by omega
    rw [pow_one]
    rintro ⟨h₅, h₆⟩
    exact h₃.elim h₅ h₆

/-- The new slots are not on the old circles. -/
theorem p_notMem_rim (hsp : s ≠ p) : p ∉ rim σ τ s := fun hp =>
  hsp (SameCycle.eq_of_right hp (by simp [Function.IsFixedPt, h.opposite_left, h.next_left]))

/-- The new slots are not on the old circles. -/
theorem q_notMem_rim (hsq : s ≠ q) : q ∉ rim σ τ s := h.symm.p_notMem_rim hsq

/-- The left end of the chord is on the circle of the slot at its other end. -/
theorem p_mem_rim_iff (hsp : s ≠ p) (hsq : s ≠ q) : p ∈ rim σ' τ' s ↔ b ∈ rim σ τ s := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  rw [← next_mem_rim_iff, h.opposite_p, h.next_q, h.mem_rim_iff hsp hsq h₂.symm h₄.symm]

/-- The right end of the chord is on the circle of the slot at its other end. -/
theorem q_mem_rim_iff (hsp : s ≠ p) (hsq : s ≠ q) : q ∈ rim σ' τ' s ↔ c ∈ rim σ τ s :=
  h.symm.p_mem_rim_iff hsq hsp

/-- The corner after an old slot stays on its circle. -/
theorem next_mem_rim_iff (hsp : s ≠ p) (hsq : s ≠ q) (hp : x ≠ p) (hq : x ≠ q) :
    σ' x ∈ rim σ' τ' s ↔ σ x ∈ rim σ τ s := by
  have h₁ := h.next_ne hp hq
  rcases h.next_cases hp hq with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ | ⟨-, -, h₃⟩
  · rw [h₃, h₂, h.p_mem_rim_iff hsp hsq]
  · rw [h₃, h₂, h.q_mem_rim_iff hsp hsq]
  · rw [h₃, h.mem_rim_iff hsp hsq h₁.1 h₁.2]

/-- **A chord does not change the order of the old slots on a boundary circle.** -/
theorem isFirst (hsp : s ≠ p) (hsq : s ≠ q) (hp : ¬ P' p) (hq : ¬ P' q)
    (hP : ∀ x, x ≠ p → x ≠ q → (P' x ↔ P x)) (he : IsFirst (σ * τ) P s e) :
    IsFirst (σ' * τ') P' s e := by
  refine he.of_insert (S := {x | x ≠ p ∧ x ≠ q}) ⟨hsp, hsq⟩ (fun x hx => ?_) (fun x hx => ?_)
    fun x hx => hP x hx.1 hx.2
  · have h₁ := h.opposite_ne hx.1 hx.2
    exact h.next_ne h₁.1 h₁.2
  · refine (h.walk_cases hx.1 hx.2).imp_right fun ⟨h₁, h₂⟩ => ⟨?_, h₂⟩
    rcases h₁ with h₁ | h₁ <;> rwa [h₁]

end IsChord

end FurtherNotions.CircleCap
