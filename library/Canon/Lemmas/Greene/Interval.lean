import Canon.Lemmas.Greene.LinearLatticeIrreducible
import Mathlib.Data.Nat.Periodic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The relations between intervals of a sum of linear lattices

Two distinct intervals are consecutive, share an end, cross or are distant; the pairing of their
classes is read off from the case.  An interval is recorded by its two cut points, so that
abutting intervals are those with a common cut point and linearly independent classes form a
forest on the cut points.

## Main definitions

* `Greene.LinearLatticeData.Interval`: an interval with its cut points.
* `Greene.LinearLatticeData.Interval.Abuts`, `Consecutive`, `SharesEnd`, `Crosses`, `Distant`.

## Main statements

* `Greene.LinearLatticeData.Interval.relation_cases`: the four cases with their pairings.
* `Greene.LinearLatticeData.Interval.exists_common_end`: a cycle of abutting intervals with
  linearly independent classes has a common cut point.
-/

namespace Greene

open Finset

namespace LinearLatticeData

/-- An interval, given by its two cut points. -/
structure Interval (D : LinearLatticeData) where
  /-- The first vertex. -/
  left : ℕ
  /-- One past the last vertex. -/
  right : ℕ
  isInterval : D.IsInterval left right

namespace Interval

variable {D : LinearLatticeData}

/-- The class of an interval in the lattice. -/
def vec (T : D.Interval) : D.lattice := T.isInterval.vec

/-- The cut point `p` is an end of `T`. -/
def HasEnd (T : D.Interval) (p : ℕ) : Prop := T.left = p ∨ T.right = p

/-- Two intervals are consecutive: one begins where the other ends. -/
def Consecutive (T T' : D.Interval) : Prop := T.right = T'.left ∨ T'.right = T.left

/-- Two intervals share their first or their last vertex. -/
def SharesEnd (T T' : D.Interval) : Prop := T.left = T'.left ∨ T.right = T'.right

/-- Two intervals abut: they are distinct and have a cut point in common. -/
def Abuts (T T' : D.Interval) : Prop := T ≠ T' ∧ (T.Consecutive T' ∨ T.SharesEnd T')

/-- Two intervals meet and share no end. -/
def Crosses (T T' : D.Interval) : Prop :=
  max T.left T'.left < min T.right T'.right ∧ ¬ T.SharesEnd T'

/-- Some cut point lies strictly between two intervals. -/
def Distant (T T' : D.Interval) : Prop := T.right < T'.left ∨ T'.right < T.left

/-- The sum of the excesses of the common vertices of two intervals. -/
def commonExcess (T T' : D.Interval) : ℤ :=
  ∑ m ∈ Ico (max T.left T'.left) (min T.right T'.right), (D.excess m : ℤ)

/-- An interval is non-empty. -/
theorem left_lt_right (T : D.Interval) : T.left < T.right := T.isInterval.1

/-- Two intervals with the same cut points are equal. -/
theorem ext {T T' : D.Interval} (hl : T.left = T'.left) (hr : T.right = T'.right) : T = T' := by
  cases T; cases T'; subst hl; subst hr; rfl

/-- The common excess is non-negative. -/
theorem commonExcess_nonneg (T T' : D.Interval) : 0 ≤ T.commonExcess T' :=
  sum_nonneg fun _ _ => Int.natCast_nonneg _

/-- The common excess is symmetric. -/
theorem commonExcess_comm (T T' : D.Interval) : T.commonExcess T' = T'.commonExcess T := by
  rw [commonExcess, commonExcess, max_comm, min_comm]

/-- The norm of an interval is two more than its excess. -/
theorem form_self (T : D.Interval) : D.form T.vec T.vec = T.commonExcess T + 2 := by
  rw [vec, T.isInterval.form_self, commonExcess, max_self, min_self]

/-- An interval with the excesses of a shorter one inside it has at least its common excess. -/
theorem commonExcess_le_self (T T' : D.Interval) : T.commonExcess T' ≤ T.commonExcess T := by
  simp only [commonExcess, max_self, min_self]
  refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Int.natCast_nonneg _
  simp only [mem_Ico] at hm ⊢
  omega

/-- **The four relations of two distinct intervals, with the pairing of their classes.** -/
theorem relation_cases {T T' : D.Interval} (hne : T ≠ T') :
    (T.Consecutive T' ∧ ¬ T.SharesEnd T' ∧ D.form T.vec T'.vec = -1) ∨
      (T.SharesEnd T' ∧ ¬ T.Consecutive T' ∧ D.form T.vec T'.vec = T.commonExcess T' + 1) ∨
      (T.Crosses T' ∧ ¬ T.Consecutive T' ∧ D.form T.vec T'.vec = T.commonExcess T') ∨
      (T.Distant T' ∧ ¬ T.Consecutive T' ∧ ¬ T.SharesEnd T' ∧ D.form T.vec T'.vec = 0) := by
  have hne' : T.left ≠ T'.left ∨ T.right ≠ T'.right := by
    by_contra hc
    simp only [not_or, not_not] at hc
    exact hne (ext hc.1 hc.2)
  have hT := T.left_lt_right
  have hT' := T'.left_lt_right
  have hform : D.form T.vec T'.vec = _ := T.isInterval.form_vec T'.isInterval
  simp only [Consecutive, SharesEnd, Crosses, Distant, commonExcess]
  have hempty : min T.right T'.right ≤ max T.left T'.left →
      ∑ m ∈ Ico (max T.left T'.left) (min T.right T'.right), (D.excess m : ℤ) = 0 :=
    fun h => by rw [Ico_eq_empty (not_lt.2 h), sum_empty]
  rw [hform]
  by_cases hc : T.right = T'.left ∨ T'.right = T.left
  · refine Or.inl ⟨hc, by omega, ?_⟩
    rw [hempty (by omega)]
    split_ifs <;> omega
  by_cases hs : T.left = T'.left ∨ T.right = T'.right
  · refine Or.inr (Or.inl ⟨hs, hc, ?_⟩)
    split_ifs <;> omega
  by_cases hx : max T.left T'.left < min T.right T'.right
  · refine Or.inr (Or.inr (Or.inl ⟨⟨hx, hs⟩, hc, ?_⟩))
    split_ifs <;> omega
  · refine Or.inr (Or.inr (Or.inr ⟨by omega, hc, hs, ?_⟩))
    rw [hempty (by omega)]
    split_ifs <;> omega

/-- Distinct intervals pair to at least `-1`. -/
theorem neg_one_le_form {T T' : D.Interval} (hne : T ≠ T') : -1 ≤ D.form T.vec T'.vec := by
  have := T.commonExcess_nonneg T'
  rcases relation_cases hne with h | h | h | h
  · omega
  · omega
  · omega
  · obtain ⟨_, _, _, h⟩ := h; omega

/-- The vertices of norm at least three of an interval. -/
def heavy (T : D.Interval) : Finset ℕ := (Ico T.left T.right).filter fun m => 0 < D.excess m

/-- An interval is unbreakable exactly when it has at most one vertex of norm at least three. -/
theorem not_isBreakable_iff (T : D.Interval) :
    ¬ IsBreakable D.form T.vec ↔ ∀ p ∈ T.heavy, ∀ q ∈ T.heavy, p = q := by
  rw [vec, T.isInterval.isBreakable_iff]
  constructor
  · intro h p hp q hq
    simp only [heavy, mem_filter, mem_Ico] at hp hq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h ⟨p, q, hp.1.1, hlt, hq.1.2, hp.2, hq.2⟩
    · exact h ⟨q, p, hq.1.1, hlt, hp.1.2, hq.2, hp.2⟩
  · rintro h ⟨p, q, h1, h2, h3, h4, h5⟩
    refine h2.ne (h p ?_ q ?_) <;> simp only [heavy, mem_filter, mem_Ico] <;> omega

/-- An interval of norm at least three has a vertex of norm at least three. -/
theorem exists_mem_heavy {T : D.Interval} (hT : 3 ≤ D.form T.vec T.vec) : ∃ z, z ∈ T.heavy := by
  rw [form_self] at hT
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ m ∈ Ico (max T.left T.left) (min T.right T.right), (D.excess m : ℤ)) ≠ 0 by
      simp only [commonExcess] at hT; omega)
  rw [max_self, min_self] at hz
  exact ⟨z, mem_filter.2 ⟨hz, by omega⟩⟩

/-- The common excess of an interval with a unique heavy vertex `z` and another one is the
excess of `z` if the other contains `z`, and zero otherwise. -/
theorem commonExcess_eq_ite {T : D.Interval} {z : ℕ} (hz : T.heavy = {z}) (T' : D.Interval) :
    T.commonExcess T' = if T'.left ≤ z ∧ z < T'.right then (D.excess z : ℤ) else 0 := by
  have hzT : z ∈ T.heavy := by rw [hz]; exact mem_singleton_self z
  simp only [heavy, mem_filter, mem_Ico] at hzT
  have hzero : ∀ m, T.left ≤ m → m < T.right → m ≠ z → D.excess m = 0 := fun m h1 h2 h3 => by
    by_contra h0
    have : m ∈ T.heavy := mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, Nat.pos_of_ne_zero h0⟩
    rw [hz, mem_singleton] at this
    exact h3 this
  simp only [commonExcess]
  split_ifs with h
  · rw [sum_eq_single z]
    · intro m hm hmz
      rw [mem_Ico] at hm
      simp [hzero m (by omega) (by omega) hmz]
    · intro hc; rw [mem_Ico] at hc; omega
  · refine sum_eq_zero fun m hm => ?_
    rw [mem_Ico] at hm
    simp [hzero m (by omega) (by omega) (by omega)]

/-- An unbreakable interval of norm at least three has exactly one vertex of norm at least
three, and its excess is the norm less two. -/
theorem exists_heavy_eq_singleton {T : D.Interval} (hu : ¬ IsBreakable D.form T.vec)
    (hT : 3 ≤ D.form T.vec T.vec) :
    ∃ z, T.heavy = {z} ∧ D.form T.vec T.vec = (D.excess z : ℤ) + 2 := by
  obtain ⟨z, hz⟩ := exists_mem_heavy hT
  have hz' : T.heavy = {z} :=
    eq_singleton_iff_unique_mem.2 ⟨hz, fun p hp => (not_isBreakable_iff T).1 hu p hp z hz⟩
  refine ⟨z, hz', ?_⟩
  simp only [heavy, mem_filter, mem_Ico] at hz
  rw [form_self, commonExcess_eq_ite hz', if_pos hz.1]

/-- Two unbreakable intervals of norm at least three that pair positively have the same vertex of
norm at least three, and the pairing is the norm less one or two as they share an end or cross. -/
theorem heavy_eq_of_form_pos {T T' : D.Interval} (hne : T ≠ T') {z z' : ℕ} (hz : T.heavy = {z})
    (hz' : T'.heavy = {z'}) (hpos : 0 < D.form T.vec T'.vec) :
    z = z' ∧ ((T.SharesEnd T' ∧ D.form T.vec T'.vec = (D.excess z : ℤ) + 1) ∨
      (T.Crosses T' ∧ D.form T.vec T'.vec = (D.excess z : ℤ))) := by
  have hzT : z ∈ T.heavy := by rw [hz]; exact mem_singleton_self z
  have hzT' : z' ∈ T'.heavy := by rw [hz']; exact mem_singleton_self z'
  simp only [heavy, mem_filter, mem_Ico] at hzT hzT'
  have h1 := commonExcess_eq_ite hz T'
  have h2 := commonExcess_eq_ite hz' T
  rw [commonExcess_comm] at h2
  have key : T'.left ≤ z ∧ z < T'.right → z = z' := fun hin => by
    have : z ∈ T'.heavy := mem_filter.2 ⟨mem_Ico.2 hin, hzT.2⟩
    rwa [hz', mem_singleton] at this
  rcases relation_cases hne with h | h | h | h
  · omega
  · by_cases hin : T'.left ≤ z ∧ z < T'.right
    · rw [if_pos hin] at h1
      exact ⟨key hin, Or.inl ⟨h.1, by omega⟩⟩
    · exfalso
      rw [if_neg hin] at h1
      rw [h1] at h2
      have hs : T.left = T'.left ∨ T.right = T'.right := h.1
      have hin' : T.left ≤ z' ∧ z' < T.right := by omega
      rw [if_pos hin'] at h2
      omega
  · by_cases hin : T'.left ≤ z ∧ z < T'.right
    · rw [if_pos hin] at h1
      exact ⟨key hin, Or.inr ⟨h.1, by omega⟩⟩
    · rw [if_neg hin] at h1; omega
  · obtain ⟨_, _, _, h⟩ := h; omega

/-- **Two crossing intervals differ by a reducible vector.** -/
theorem Crosses.isReducible_sub {T T' : D.Interval} (h : T.Crosses T') :
    IsReducible D.form (T.vec - T'.vec) := by
  obtain ⟨hlt, hs⟩ := h
  simp only [SharesEnd, not_or] at hs
  set a := min T.left T'.left with ha
  set b := max T.left T'.left with hb
  set c := min T.right T'.right with hc
  set d := max T.right T'.right with hd
  have hab : a < b := by omega
  have hcd : c < d := by omega
  have hI₁ : D.IsInterval a b := by
    rcases le_total T.left T'.left with h | h
    · exact T.isInterval.mono (by omega) (by omega) (by omega)
    · exact T'.isInterval.mono (by omega) (by omega) (by omega)
  have hI₂ : D.IsInterval c d := by
    rcases le_total T.right T'.right with h | h
    · exact T'.isInterval.mono (by omega) (by omega) (by omega)
    · exact T.isInterval.mono (by omega) (by omega) (by omega)
  have horth : D.form hI₁.vec hI₂.vec = 0 := by
    rw [hI₁.form_vec hI₂, Ico_eq_empty (by omega), sum_empty]
    split_ifs <;> omega
  refine ⟨(if T.left < T'.left then 1 else -1 : ℤ) • hI₁.vec,
    (if T'.right < T.right then 1 else -1 : ℤ) • hI₂.vec, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> simp [hI₁.vec_ne_zero]
  · split_ifs <;> simp [hI₂.vec_ne_zero]
  · ext m
    simp only [vec, IsInterval.vec, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, indicator]
    split_ifs <;> omega
  · split_ifs <;> simp [horth]

/-- The sequence that is one strictly before the cut point `p` and zero from `p` on. -/
def cutVec (p : ℕ) : ℕ → ℤ := fun m => if m < p then 1 else 0

/-- Two distinct intervals with two given cut points in common are impossible. -/
theorem eq_of_hasEnd {T T' : D.Interval} {p q : ℕ} (hpq : p ≠ q) (h1 : T.HasEnd p)
    (h2 : T.HasEnd q) (h3 : T'.HasEnd p) (h4 : T'.HasEnd q) : T = T' := by
  have := T.left_lt_right
  have := T'.left_lt_right
  simp only [HasEnd] at h1 h2 h3 h4
  exact ext (by omega) (by omega)

/-- Abutting intervals have a cut point in common. -/
theorem Abuts.exists_end {T T' : D.Interval} (h : T.Abuts T') :
    ∃ p, T.HasEnd p ∧ T'.HasEnd p := by
  rcases h.2 with (h | h) | (h | h)
  · exact ⟨T.right, Or.inr rfl, Or.inl h.symm⟩
  · exact ⟨T.left, Or.inl rfl, Or.inr h⟩
  · exact ⟨T.left, Or.inl rfl, Or.inl h.symm⟩
  · exact ⟨T.right, Or.inr rfl, Or.inr h.symm⟩

/-- Distinct intervals with a cut point in common abut. -/
theorem abuts_of_hasEnd {T T' : D.Interval} (hne : T ≠ T') {p : ℕ} (h : T.HasEnd p)
    (h' : T'.HasEnd p) : T.Abuts T' := by
  refine ⟨hne, ?_⟩
  simp only [HasEnd] at h h'
  simp only [Consecutive, SharesEnd]
  omega

/-- Abutting is symmetric. -/
theorem Abuts.symm {T T' : D.Interval} (h : T.Abuts T') : T'.Abuts T := by
  obtain ⟨p, h1, h2⟩ := h.exists_end
  exact abuts_of_hasEnd h.1.symm h2 h1

/-- Of three intervals that abut a fourth, two abut each other. -/
theorem abuts_of_abuts_three {T T₁ T₂ T₃ : D.Interval} (h₁ : T.Abuts T₁) (h₂ : T.Abuts T₂)
    (h₃ : T.Abuts T₃) (h12 : T₁ ≠ T₂) (h13 : T₁ ≠ T₃) (h23 : T₂ ≠ T₃) :
    T₁.Abuts T₂ ∨ T₁.Abuts T₃ ∨ T₂.Abuts T₃ := by
  obtain ⟨p, hp, hp'⟩ := h₁.exists_end
  obtain ⟨q, hq, hq'⟩ := h₂.exists_end
  obtain ⟨r, hr, hr'⟩ := h₃.exists_end
  have : p = q ∨ p = r ∨ q = r := by
    simp only [HasEnd] at hp hq hr
    omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl (abuts_of_hasEnd h12 hp' hq')
  · exact Or.inr (Or.inl (abuts_of_hasEnd h13 hp' hr'))
  · exact Or.inr (Or.inr (abuts_of_hasEnd h23 hq' hr'))

/-- **A cycle of abutting intervals with linearly independent classes has a common cut point**:
on the cut points such intervals are the edges of a forest. -/
theorem exists_common_end : ∀ (k : ℕ) (T : ℕ → D.Interval), 2 ≤ k → (∀ i, T (i + k) = T i) →
    (∀ i, (T i).Abuts (T (i + 1))) → LinearIndependent ℤ (fun i : Fin k => (T i).vec) →
    ∃ p, ∀ i, (T i).HasEnd p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk hper habut hind
    have hmod : ∀ i, T i = T (i % k) := fun i =>
      (Function.Periodic.map_mod_nat (f := T) hper i).symm
    have hinj : ∀ a b, T a = T b → a % k = b % k := fun a b h => by
      have := hind.injective (a₁ := ⟨a % k, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨b % k, Nat.mod_lt _ (by omega)⟩) (by simp only [← hmod, h])
      simpa using this
    choose v hv hv' using fun i => (habut i).exists_end
    have huniq : ∀ i p, (T i).HasEnd p → (T (i + 1)).HasEnd p → p = v i := fun i p h h' => by
      by_contra hne
      exact (habut i).1 (eq_of_hasEnd hne h (hv i) h' (hv' i))
    have hvper : ∀ i, v (i + k) = v i := fun i => huniq i _ (hper i ▸ hv (i + k))
      (by rw [← hper (i + 1), show i + 1 + k = i + k + 1 by omega]; exact hv' (i + k))
    by_cases hall : ∀ i, v i ≠ v (i + 1)
    · exfalso
      let ε : Fin k → ℤ := fun i => if (T i).right = v i then 1 else -1
      have hedge : ∀ i : Fin k, ε i • ((T i).vec : ℕ → ℤ) =
          cutVec (v i) - cutVec (v (i + k - 1)) := fun i => by
        have hk1 : (i : ℕ) + k - 1 + 1 = i + k := by omega
        have h1 := hv i
        have h2 : (T i).HasEnd (v (i + k - 1)) := by
          have := hv' (i + k - 1)
          rwa [hk1, hper] at this
        have h3 : v (i + k - 1) ≠ v i := by
          have := hall (i + k - 1)
          rwa [hk1, hvper] at this
        have := (T i).left_lt_right
        simp only [HasEnd] at h1 h2
        ext m
        simp only [ε, vec, IsInterval.vec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, indicator,
          cutVec]
        split_ifs <;> omega
      have hsum : ∑ i, ε i • (T i).vec = 0 := by
        refine Subtype.ext ?_
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simp only [Submodule.coe_smul]
        rw [sum_congr rfl fun i _ => hedge i, Fin.sum_univ_eq_sum_range
          (fun i => cutVec (v i) - cutVec (v (i + k - 1))) k]
        have hshift : ∀ i, cutVec (v (i + 1 + k - 1)) = cutVec (v i) := fun i => by
          rw [show i + 1 + k - 1 = i + k by omega, hvper]
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        rw [sum_sub_distrib, sum_range_succ, sum_range_succ' (fun i => cutVec (v (i + (l + 1) - 1)))]
        simp only [hshift]
        simp
      have := Fintype.linearIndependent_iff.1 hind ε hsum ⟨0, by omega⟩
      simp only [ε] at this
      split_ifs at this <;> omega
    · simp only [not_forall, not_not] at hall
      obtain ⟨i, hi⟩ := hall
      set p := v i with hp
      rcases Nat.lt_or_ge k 3 with hk2 | hk3
      · obtain rfl : k = 2 := by omega
        refine ⟨v 0, fun j => ?_⟩
        rw [hmod j]
        rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h]
        exacts [hv 0, hv' 0]
      let T' : ℕ → D.Interval := fun j => T (i + 2 + j % (k - 1))
      have hskip : (T i).Abuts (T (i + 2)) := by
        refine abuts_of_hasEnd (fun he => ?_) (hv i) ?_ (p := p)
        · have := hinj _ _ he
          have := Nat.sub_mod_eq_zero_of_mod_eq this.symm
          rw [show i + 2 - i = 2 by omega, Nat.mod_eq_of_lt (by omega)] at this
          omega
        · rw [hi]; exact hv' (i + 1)
      obtain ⟨q, hq⟩ := ih (k - 1) (by omega) T' (by omega)
        (fun j => by simp only [T', Nat.add_mod_right])
        (fun j => by
          have hlt : j % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
          simp only [T']
          rcases Nat.lt_or_ge (j % (k - 1) + 1) (k - 1) with h | h
          · rw [Nat.add_mod j 1, Nat.mod_eq_of_lt (show 1 < k - 1 by omega), Nat.mod_eq_of_lt h,
              ← add_assoc]
            exact habut _
          · rw [Nat.add_mod j 1, Nat.mod_eq_of_lt (show 1 < k - 1 by omega),
              show j % (k - 1) + 1 = k - 1 by omega, Nat.mod_self, add_zero,
              show i + 2 + j % (k - 1) = i + k by omega, hper]
            exact hskip)
        (by
          have hf : ∀ j : Fin (k - 1), (i + 2 + (j : ℕ)) % k < k :=
            fun j => Nat.mod_lt _ (by omega)
          have := hind.comp (fun j : Fin (k - 1) => (⟨_, hf j⟩ : Fin k)) (fun a b hab => by
            simp only [Fin.mk.injEq] at hab
            have : (a : ℕ) % k = (b : ℕ) % k := Nat.ModEq.add_left_cancel' (i + 2) hab
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
            exact Fin.ext this)
          convert this using 1
          ext1 j
          simp only [Function.comp_apply, T', ← hmod, Nat.mod_eq_of_lt j.2])
      have hqi : (T i).HasEnd q := by
        have := hq (k - 2)
        simp only [T', Nat.mod_eq_of_lt (show k - 2 < k - 1 by omega),
          show i + 2 + (k - 2) = i + k by omega, hper] at this
        exact this
      have hqi2 : (T (i + 2)).HasEnd q := by simpa [T'] using hq 0
      have hqp : q = p := by
        by_contra hne
        exact hskip.1 (eq_of_hasEnd hne hqi (hv i) hqi2 (by rw [hi]; exact hv' (i + 1)))
      refine ⟨p, fun j => ?_⟩
      have hcover : ∃ r, r < k ∧ T j = T (i + 1 + r) := by
        refine ⟨(j + (k - (i + 1) % k)) % k, Nat.mod_lt _ (by omega), ?_⟩
        rw [hmod j, hmod (i + 1 + _)]
        congr 1
        have h1 := Nat.mod_lt (i + 1) (show 0 < k by omega)
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_comm, ← Nat.add_mod,
          show j + (k - (i + 1) % k) + (i + 1) = j + k * (1 + (i + 1) / k) by
            have := Nat.div_add_mod (i + 1) k
            rw [Nat.mul_add, Nat.mul_one]; omega,
          Nat.add_mul_mod_self_left]
      obtain ⟨r, hr, hjr⟩ := hcover
      rw [hjr]
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simpa [hp] using hv' i
      · have := hq (r - 1)
        simp only [T', Nat.mod_eq_of_lt (show r - 1 < k - 1 by omega),
          show i + 2 + (r - 1) = i + 1 + r by omega] at this
        exact hqp ▸ this

end Interval

end LinearLatticeData

end Greene
