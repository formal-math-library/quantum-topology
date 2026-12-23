/-
Blobs in an interval with cuts.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WithBot

/-!
# Blobs in an interval

The blobs in an interval are given by their ends, which are cuts or ends of the interval.

## Main definitions

* `FurtherNotions.LocalHocolim.Blob C`: the blobs with ends in `C` or at the ends of the interval.
* `FurtherNotions.LocalHocolim.gap S s`: the blob between two successive elements of `S`.

## Main results

* `FurtherNotions.LocalHocolim.exists_visible`: if no blob is the whole interval, then some cut is not
  interior to any blob.
-/

namespace FurtherNotions.LocalHocolim

/-- A **blob** in an interval, given by its ends: these are cuts or ends of the interval. -/
@[ext] structure Blob (C : Type) where
  /-- The lower end, `⊥` for the first end of the interval. -/
  lower : WithBot C
  /-- The upper end, `⊤` for the last end of the interval. -/
  upper : WithTop C

namespace Blob

variable {C : Type}

/-- The cuts at the ends of a blob. -/
def ends (B : Blob C) : Set C := {t | B.lower = t ∨ B.upper = t}

variable [LinearOrder C]

/-- Blobs are ordered by their lower, then by their upper ends. -/
noncomputable instance : LinearOrder (Blob C) :=
  LinearOrder.lift' (fun B => toLex (B.lower, B.upper)) fun B B' h => by
    have h := toLex_inj.1 h
    exact Blob.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The cuts in the interior of a blob. -/
def interior (B : Blob C) : Set C := {t | B.lower < t ∧ t < B.upper}

/-- Two blobs are compatible if one lies in the other or their interiors are disjoint. -/
def Compatible (B B' : Blob C) : Prop :=
  B.interior ⊆ B'.interior ∨ B'.interior ⊆ B.interior ∨ Disjoint B.interior B'.interior

variable {B : Blob C}

theorem Compatible.symm {B' : Blob C} (h : B.Compatible B') : B'.Compatible B :=
  h.elim (fun h => .inr (.inl h)) fun h => h.elim .inl fun h => .inr (.inr h.symm)

theorem notMem_interior_of_mem_ends {t : C} (h : t ∈ B.ends) : t ∉ B.interior := by
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact h1.ne h
  · exact h2.ne' h

theorem ordConnected {a b c : C} (ha : a ∈ B.interior) (hc : c ∈ B.interior) (hab : a ≤ b)
    (hbc : b ≤ c) : b ∈ B.interior :=
  ⟨ha.1.trans_le (WithBot.coe_le_coe.2 hab), (WithTop.coe_le_coe.2 hbc).trans_lt hc.2⟩

end Blob

open Blob

variable {C : Type} [LinearOrder C] {S : Finset C} {s : WithBot C} {B : Blob C}

/-- The blob from `s` to the next element of `S`. -/
def gap (S : Finset C) (s : WithBot C) : Blob C := ⟨s, (S.filter fun t : C => s < t).min⟩

theorem mem_gap {t : C} : t ∈ (gap S s).interior ↔ s < t ∧ ∀ u ∈ S, s < u → t < u := by
  refine and_congr_right fun _ => (Finset.lt_inf_iff (WithTop.coe_lt_top t)).trans ?_
  simp

theorem disjoint_gap : Disjoint (gap S s).interior S :=
  Set.disjoint_left.2 fun _ ht htS => lt_irrefl _ ((mem_gap.1 ht).2 _ htS (mem_gap.1 ht).1)

variable (S) in
/-- The lower ends of the gaps: the elements of `S` and the first end of the interval. -/
def starts : Finset (WithBot C) := insert ⊥ (S.image WithBot.some)

theorem mem_starts : s ∈ starts S ↔ s = ⊥ ∨ ∃ t ∈ S, (t : WithBot C) = s := by
  simp [starts]

/-- Every cut outside `S` lies between two successive elements of `S`. -/
theorem exists_mem_gap {t : C} (ht : t ∉ S) : ∃ s ∈ starts S, t ∈ (gap S s).interior := by
  refine ⟨(S.filter fun u => u < t).max, mem_starts.2 ?_, mem_gap.2 ⟨?_, fun u hu h => ?_⟩⟩
  · cases h : (S.filter fun u => u < t).max with
    | bot => exact .inl rfl
    | coe u => exact .inr ⟨u, (Finset.mem_filter.1 (Finset.mem_of_max h)).1, rfl⟩
  · exact (Finset.sup_lt_iff (WithBot.bot_lt_coe t)).2 fun u hu =>
      WithBot.coe_lt_coe.2 (Finset.mem_filter.1 hu).2
  · by_contra hut
    exact h.not_ge (Finset.le_max (Finset.mem_filter.2
      ⟨hu, (not_lt.1 hut).lt_of_ne fun e => ht (e ▸ hu)⟩))

theorem ends_gap_subset (hs : s ∈ starts S) : (gap S s).ends ⊆ S := by
  rintro t (h | h)
  · obtain rfl : s = t := h
    simpa using mem_starts.1 hs
  · exact (Finset.mem_filter.1 (Finset.mem_of_min h)).1

theorem ends_gap_nonempty (hS : S.Nonempty) (s : WithBot C) : (gap S s).ends.Nonempty := by
  cases s with
  | coe t => exact ⟨t, .inl rfl⟩
  | bot =>
    have h : (S.filter fun t : C => ⊥ < (t : WithBot C)) = S :=
      Finset.filter_true_of_mem fun t _ => WithBot.bot_lt_coe t
    obtain ⟨t, ht⟩ := Finset.min_of_nonempty hS
    exact ⟨t, .inr ((congrArg Finset.min h).trans ht)⟩

/-- A blob without elements of `S` in its interior lies between two successive elements. -/
theorem interior_subset_gap (hs : s ∈ starts S) (hB : Disjoint B.interior S) {t : C}
    (ht : t ∈ B.interior) (ht' : t ∈ (gap S s).interior) : B.interior ⊆ (gap S s).interior := by
  intro u hu
  rw [mem_gap] at ht' ⊢
  refine ⟨?_, fun v hv h => ?_⟩
  · obtain rfl | ⟨v, hv, rfl⟩ := mem_starts.1 hs
    · exact WithBot.bot_lt_coe u
    · refine WithBot.coe_lt_coe.2 (not_le.1 fun h => Set.disjoint_left.1 hB ?_ hv)
      exact ordConnected hu ht h (WithBot.coe_lt_coe.1 ht'.1).le
  · exact not_le.1 fun h' => Set.disjoint_left.1 hB (ordConnected ht hu (ht'.2 v hv h).le h') hv

theorem compatible_gap (hs : s ∈ starts S) (hB : Disjoint B.interior S) :
    (gap S s).Compatible B := by
  by_cases h : Disjoint (gap S s).interior B.interior
  · exact .inr (.inr h)
  · obtain ⟨t, ht, ht'⟩ := Set.not_disjoint_iff.1 h
    exact .inr (.inl (interior_subset_gap hs hB ht' ht))

/-- The ends of a blob that lies outside a gap do not lie in the gap. -/
theorem notMem_gap_of_mem_ends (hs : s ∈ starts S) (hB : Disjoint B.interior S) {c : C}
    (hc : c ∈ B.interior) (hc' : c ∉ (gap S s).interior) {t : C} (ht : t ∈ B.ends) :
    t ∉ (gap S s).interior := by
  intro h
  rw [mem_gap] at h hc'
  push Not at hc'
  rcases ht with ht | ht
  · -- a lower end
    have htc : t < c := WithBot.coe_lt_coe.1 (ht ▸ hc.1)
    obtain ⟨u, hu, hsu, huc⟩ := hc' (h.1.trans (WithBot.coe_lt_coe.2 htc))
    have huB : u ∈ B.interior := ⟨ht ▸ WithBot.coe_lt_coe.2 (h.2 u hu hsu),
      (WithTop.coe_le_coe.2 huc).trans_lt hc.2⟩
    exact Set.disjoint_left.1 hB huB hu
  · -- an upper end
    have hct : c < t := WithTop.coe_lt_coe.1 (ht ▸ hc.2)
    have hsc : ¬s < c := fun hsc => by
      obtain ⟨u, hu, hsu, huc⟩ := hc' hsc
      exact (huc.trans_lt hct).not_gt (h.2 u hu hsu)
    obtain rfl | ⟨v, hv, rfl⟩ := mem_starts.1 hs
    · exact hsc (WithBot.bot_lt_coe c)
    · have hvB : v ∈ B.interior := ⟨hc.1.trans_le (not_lt.1 hsc),
        ht ▸ WithTop.coe_lt_coe.2 (WithBot.coe_lt_coe.1 h.1)⟩
      exact Set.disjoint_left.1 hB hvB hv

theorem exists_lt_of_lower [DenselyOrdered C] {a b : C} (h : a < b) (hb : B.lower < b) :
    ∃ r : C, a < r ∧ r < b ∧ B.lower < r := by
  cases hl : B.lower with
  | bot =>
    obtain ⟨r, h1, h2⟩ := exists_between h
    exact ⟨r, h1, h2, WithBot.bot_lt_coe r⟩
  | coe c =>
    obtain ⟨r, h1, h2⟩ := exists_between (max_lt h (WithBot.coe_lt_coe.1 (hl ▸ hb)))
    exact ⟨r, (le_max_left _ _).trans_lt h1, h2,
      WithBot.coe_lt_coe.2 ((le_max_right _ _).trans_lt h1)⟩

theorem exists_lt_of_upper [DenselyOrdered C] {a b : C} (h : a < b) (ha : a < B.upper) :
    ∃ r : C, a < r ∧ r < b ∧ r < B.upper := by
  cases hl : B.upper with
  | top =>
    obtain ⟨r, h1, h2⟩ := exists_between h
    exact ⟨r, h1, h2, WithTop.coe_lt_top r⟩
  | coe c =>
    obtain ⟨r, h1, h2⟩ := exists_between (lt_min h (WithTop.coe_lt_coe.1 (hl ▸ ha)))
    exact ⟨r, h1, h2.trans_le (min_le_left _ _),
      WithTop.coe_lt_coe.2 (h2.trans_le (min_le_right _ _))⟩

/-- A blob with an end in the interior of a compatible blob lies in it. -/
theorem interior_subset_of_mem_ends [DenselyOrdered C] {B' : Blob C} (h : B.Compatible B') {c e : C}
    (hc : c ∈ B.interior) (he : e ∈ B.ends) (he' : e ∈ B'.interior) : B.interior ⊆ B'.interior := by
  rcases h with h | h | h
  · exact h
  · exact absurd (h he') (notMem_interior_of_mem_ends he)
  · exfalso
    rcases he with he | he
    · obtain ⟨r, hr, hrc, hr'⟩ := exists_lt_of_upper (B := B') (a := e) (b := c)
        (WithBot.coe_lt_coe.1 (he ▸ hc.1)) he'.2
      have hB : r ∈ B.interior :=
        ⟨he ▸ WithBot.coe_lt_coe.2 hr, (WithTop.coe_lt_coe.2 hrc).trans hc.2⟩
      exact Set.disjoint_left.1 h hB ⟨he'.1.trans (WithBot.coe_lt_coe.2 hr), hr'⟩
    · obtain ⟨r, hr, hrc, hr'⟩ := exists_lt_of_lower (B := B') (a := c) (b := e)
        (WithTop.coe_lt_coe.1 (he ▸ hc.2)) he'.1
      have hB : r ∈ B.interior :=
        ⟨hc.1.trans (WithBot.coe_lt_coe.2 hr), he ▸ WithTop.coe_lt_coe.2 hrc⟩
      exact Set.disjoint_left.1 h hB ⟨hr', (WithTop.coe_lt_coe.2 hrc).trans he'.2⟩

/-- If no blob is the whole interval, then **some cut is not interior to any blob**. -/
theorem exists_visible [DenselyOrdered C] {x : Finset C} (hx : x.Nonempty) {E : Finset (Blob C)}
    (h1 : ∀ B ∈ E, B.ends.Nonempty) (h2 : ∀ B ∈ E, B.ends ⊆ x)
    (h3 : (E : Set (Blob C)).Pairwise Compatible) : ∃ t ∈ x, ∀ B ∈ E, t ∉ B.interior := by
  by_contra! h
  obtain ⟨t, ht⟩ := hx
  classical
  obtain ⟨B₀, hB₀, ht₀⟩ := h t ht
  -- a largest blob around `t`, and a blob around one of its ends
  obtain ⟨B, hB, hmax⟩ := (E.filter fun B => t ∈ B.interior).exists_maximalFor
    (fun B => B.interior) ⟨B₀, Finset.mem_filter.2 ⟨hB₀, ht₀⟩⟩
  obtain ⟨hBE, htB⟩ := Finset.mem_filter.1 hB
  obtain ⟨e, he⟩ := h1 B hBE
  obtain ⟨B', hB', heB'⟩ := h e (h2 B hBE he)
  have heB := notMem_interior_of_mem_ends he
  have h := interior_subset_of_mem_ends (h3 hBE hB' fun e' => heB (e' ▸ heB')) htB he heB'
  exact heB (hmax (Finset.mem_filter.2 ⟨hB', h htB⟩) h heB')

/-- A blob that does not lie in `B` has a cut outside `B`, if the ends of `B` are cuts. -/
theorem exists_mem_notMem_interior {x : Finset C} {B' : Blob C} (hB : B.ends ⊆ x) {c : C}
    (hc : c ∈ x) (hc' : c ∈ B'.interior) (h : ¬B'.interior ⊆ B.interior) :
    ∃ t ∈ x, t ∈ B'.interior ∧ t ∉ B.interior := by
  by_contra! h0
  have hcB := h0 c hc hc'
  refine h fun u hu => ⟨not_le.1 fun h1 => ?_, not_le.1 fun h1 => ?_⟩
  · obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.1
      (ne_of_gt ((WithBot.bot_lt_coe u).trans_le h1))
    refine notMem_interior_of_mem_ends (.inl ht.symm) (h0 t (hB (.inl ht.symm)) ?_)
    exact ordConnected hu hc' (WithBot.coe_le_coe.1 (ht ▸ h1))
      (WithBot.coe_lt_coe.1 (ht ▸ hcB.1)).le
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt (h1.trans_lt (WithTop.coe_lt_top u)))
    refine notMem_interior_of_mem_ends (.inr ht.symm) (h0 t (hB (.inr ht.symm)) ?_)
    exact ordConnected hc' hu (WithTop.coe_lt_coe.1 (ht ▸ hcB.2)).le
      (WithTop.coe_le_coe.1 (ht ▸ h1))

end FurtherNotions.LocalHocolim
