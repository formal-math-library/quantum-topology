/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.LinkCoupons

/-!
# Coupons inserted in strands of a page

## Main results

* `FurtherTheory.GraphHQFT.firstSlot_apart`: coupons on a page lie side by side.
* `FurtherTheory.GraphHQFT.exists_linkPage`: strands that pass a page can be given coupons.
-/

namespace FurtherTheory.GraphHQFT

variable {α κ κ' : Type*}

/-- Coupons on a page lie side by side. -/
theorem firstSlot_apart [DecidableEq κ] {l : κ → List α} {c c' : κ} (h : c ≠ c') :
    ∀ {page : List (κ ⊕ α)}, .inl c ∈ page → .inl c' ∈ page →
      firstSlot l page c + (l c).length ≤ firstSlot l page c' ∨
        firstSlot l page c' + (l c').length ≤ firstSlot l page c
  | b :: r, hc, hc' => by
    by_cases hb : b = .inl c
    · subst hb
      rw [firstSlot_cons_self, firstSlot_cons (by simpa using h)]
      simp
    by_cases hb' : b = .inl c'
    · subst hb'
      rw [firstSlot_cons_self, firstSlot_cons (by simpa using h.symm)]
      simp
    · rw [firstSlot_cons hb, firstSlot_cons hb']
      have := firstSlot_apart (l := l) h ((List.mem_cons.1 hc).resolve_left (Ne.symm hb))
        ((List.mem_cons.1 hc').resolve_left (Ne.symm hb'))
      omega

variable [DecidableEq κ] [DecidableEq κ'] {a : κ' → α} {l : κ ⊕ κ' → List α}
  (hl : ∀ i, l (.inr i) = [a i])
include hl

/-- The coupons of a page keep their slots without the coupons on the link. -/
theorem firstSlot_passLink (c : κ) : ∀ page : List ((κ ⊕ κ') ⊕ α),
    firstSlot (fun c => l (.inl c)) (page.map (passLink a)) c = firstSlot l page (.inl c)
  | [] => rfl
  | b :: r => by
    have ih := firstSlot_passLink c r
    by_cases hb : b = .inl (.inl c)
    · subst hb
      exact (firstSlot_cons_self _).trans (firstSlot_cons_self _).symm
    · rw [List.map_cons, firstSlot_cons hb, firstSlot_cons, ih]
      · rcases b with (c' | i) | b <;> simp [passLink, hl]
      · rcases b with (c' | i) | b <;> simp_all [passLink]

/-- **Coupons can be inserted in strands** that pass a page, in the slots `s`. -/
theorem exists_linkPage {s : κ' → ℕ} (hs : Function.Injective s) (ha : ∀ i c, a i ∉ l (.inl c)) :
    ∀ (page : List (κ ⊕ α)) (m : ℕ), (page.filterMap Sum.getLeft?).Nodup →
      (∀ i, m ≤ s i → s i < m + (pageLabels (fun c => l (.inl c)) page).length →
        (pageLabels (fun c => l (.inl c)) page)[s i - m]? = some (a i)) →
      ∃ page' : List ((κ ⊕ κ') ⊕ α), page'.map (passLink a) = page ∧
        (page'.filterMap Sum.getLeft?).Nodup ∧
        ∀ i, (.inl (.inr i) ∈ page' ↔
            m ≤ s i ∧ s i < m + (pageLabels (fun c => l (.inl c)) page).length) ∧
          (.inl (.inr i) ∈ page' → m + firstSlot l page' (.inr i) = s i)
  | [], m, _, _ => ⟨[], rfl, List.nodup_nil, fun i => by simp [pageLabels]⟩
  | .inl c :: r, m, hn, h => by
    obtain ⟨hc, hn⟩ : .inl c ∉ r ∧ (r.filterMap Sum.getLeft?).Nodup := by simpa using hn
    have hr : pageLabels (fun c => l (.inl c)) (.inl c :: r) =
        l (.inl c) ++ pageLabels (fun c => l (.inl c)) r := rfl
    rw [hr] at h ⊢
    simp only [List.length_append] at h ⊢
    have hm : ∀ i, m ≤ s i → s i < m + ((l (.inl c)).length + (pageLabels (fun c => l (.inl c))
        r).length) → m + (l (.inl c)).length ≤ s i := fun i h₀ h₁ => by
      by_contra! hi
      have := h i h₀ h₁
      rw [List.getElem?_append_left (by omega)] at this
      exact ha i c (List.mem_of_getElem? this)
    obtain ⟨r', hr', hn', h'⟩ := exists_linkPage hs ha r (m + (l (.inl c)).length) hn
      fun i h₀ h₁ => by
        have := h i (by omega) (by omega)
        rwa [List.getElem?_append_right (by omega), Nat.sub_sub] at this
    refine ⟨.inl (.inl c) :: r', congrArg _ hr', ?_, fun i => ⟨?_, fun hi => ?_⟩⟩
    · refine List.nodup_cons.2 ⟨fun hc' => hc ?_, hn'⟩
      obtain ⟨b, hb, hb'⟩ := List.mem_filterMap.1 hc'
      exact hr' ▸ List.mem_map.2 ⟨b, hb, by rw [Sum.getLeft?_eq_some_iff.1 hb']; rfl⟩
    · have := hm i
      simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or, (h' i).1]
      omega
    · rw [firstSlot_cons (by simp), ← add_assoc]
      exact (h' i).2 (by simpa using hi)
  | .inr b :: r, m, hn, h => by
    have hr : pageLabels (fun c => l (.inl c)) (.inr b :: r) =
        b :: pageLabels (fun c => l (.inl c)) r := rfl
    rw [hr] at h ⊢
    simp only [List.length_cons] at h ⊢
    obtain ⟨r', hr', hn', h'⟩ := exists_linkPage hs ha r (m + 1) hn
      fun i h₀ h₁ => by
        have := h i (by omega) (by omega)
        rwa [show s i - m = s i - (m + 1) + 1 by omega, List.getElem?_cons_succ] at this
    by_cases hi : ∃ i, s i = m
    · obtain ⟨i, rfl⟩ := hi
      have hb : b = a i := by simpa using h i le_rfl (by omega)
      subst hb
      refine ⟨.inl (.inr i) :: r', congrArg _ hr', ?_, fun j => ?_⟩
      · refine List.nodup_cons.2 ⟨fun hc' => ?_, hn'⟩
        obtain ⟨b, hb, hb'⟩ := List.mem_filterMap.1 hc'
        rw [Sum.getLeft?_eq_some_iff.1 hb', (h' i).1] at hb
        omega
      · by_cases hj : j = i
        · subst hj
          exact ⟨by simp, fun _ => by rw [firstSlot_cons_self, add_zero]⟩
        · have := hs.ne hj
          refine ⟨?_, fun hj' => ?_⟩
          · simp only [List.mem_cons, Sum.inl.injEq, Sum.inr.injEq, hj, false_or, (h' j).1]
            omega
          · rw [firstSlot_cons (by simpa using Ne.symm hj), ← (h' j).2 (by simpa [hj] using hj')]
            simp [hl, add_assoc]
    · refine ⟨.inr b :: r', congrArg _ hr', hn', fun j => ⟨?_, fun hj' => ?_⟩⟩
      · have : s j ≠ m := fun hj => hi ⟨j, hj⟩
        simp only [List.mem_cons, reduceCtorEq, false_or, (h' j).1]
        omega
      · rw [firstSlot_cons (by simp), ← (h' j).2 (by simpa using hj')]
        simp [add_assoc]

end FurtherTheory.GraphHQFT
