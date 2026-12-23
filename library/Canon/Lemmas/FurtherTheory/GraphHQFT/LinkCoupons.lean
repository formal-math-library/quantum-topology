/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PageBox

/-!
# Pages with coupons on a link

The coupon on a component of a surgery link can be left out: the strand passes the page.

## Main definitions

* `FurtherTheory.GraphHQFT.passLink`: the page without the coupons on the link.

## Main results

* `FurtherTheory.GraphHQFT.getElem?_firstSlot`: the labels of the slots at a coupon.
-/

open DefectTQFT

universe w' v'

namespace FurtherTheory.GraphHQFT

section Page

variable {α κ κ' : Type*} {a : κ' → α} {l : κ → List α}

/-- The coupons on a page that are on a link, with the labels `a`, become strands that pass. -/
def passLink (a : κ' → α) : (κ ⊕ κ') ⊕ α → κ ⊕ α
  | .inl (.inl c) => .inl c
  | .inl (.inr i) => .inr (a i)
  | .inr b => .inr b

theorem pageLabels_passLink {l : κ ⊕ κ' → List α} (h : ∀ i, l (.inr i) = [a i]) :
    ∀ page, pageLabels (fun c => l (.inl c)) (page.map (passLink a)) = pageLabels l page
  | [] => rfl
  | .inl (.inl c) :: r => congrArg (l (.inl c) ++ ·) (pageLabels_passLink h r)
  | .inl (.inr i) :: r => congrArg₂ (· ++ ·) (h i).symm (pageLabels_passLink h r)
  | .inr b :: r => congrArg ([b] ++ ·) (pageLabels_passLink h r)

variable [DecidableEq κ] {c : κ}

theorem firstSlot_cons_self (r : List (κ ⊕ α)) : firstSlot l (.inl c :: r) c = 0 := by
  simp [firstSlot, leftOf, pageLabels]

theorem firstSlot_cons {b : κ ⊕ α} (h : b ≠ .inl c) (r : List (κ ⊕ α)) :
    firstSlot l (b :: r) c = (Sum.elim l (fun a => [a]) b).length + firstSlot l r c := by
  have h' : b.getLeft? ≠ some c := fun h' => h (by cases b <;> simp_all)
  simp [firstSlot, leftOf, pageLabels, h']

/-- The slots of a coupon are on the page. -/
theorem firstSlot_add_le : ∀ {page : List (κ ⊕ α)}, .inl c ∈ page →
    firstSlot l page c + (l c).length ≤ (pageLabels l page).length
  | b :: r, h => by
    have hl : (pageLabels l (b :: r)).length = (Sum.elim l (fun a => [a]) b).length +
        (pageLabels l r).length := List.length_append
    by_cases hb : b = .inl c
    · subst hb
      rw [firstSlot_cons_self, hl, zero_add]
      exact Nat.le_add_right _ _
    · rw [firstSlot_cons hb, hl, add_assoc]
      exact Nat.add_le_add_left
        (firstSlot_add_le ((List.mem_cons.1 h).resolve_left (Ne.symm hb))) _

/-- The slots at a coupon have the labels of this coupon. -/
theorem getElem?_firstSlot : ∀ {page : List (κ ⊕ α)}, .inl c ∈ page → ∀ {i : ℕ},
    i < (l c).length → (pageLabels l page)[firstSlot l page c + i]? = (l c)[i]?
  | b :: r, h, i, hi => by
    by_cases hb : b = .inl c
    · subst hb
      rw [firstSlot_cons_self, zero_add]
      exact List.getElem?_append_left hi
    · rw [firstSlot_cons hb, add_assoc]
      refine (List.getElem?_append_right (by omega)).trans ?_
      rw [Nat.add_sub_cancel_left]
      exact getElem?_firstSlot ((List.mem_cons.1 h).resolve_left (Ne.symm hb)) hi

end Page

/-- The slot of the coupon on a component of the link. -/
theorem SurgeryPresentation.Drawing.exists_slot {X : Type v'} [TopologicalSpace X] {x : X}
    {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x}
    {Q : SurgeryPresentation P} (D : Q.Drawing φ) (c : Fin Q.components) : ∃ i : Fin D.slots,
      (i : ℕ) = firstSlot (GGraph.labels φ D.tracks D.turn false) D.page (.inr c) := by
  refine ⟨⟨_, Nat.lt_of_succ_le ?_⟩, rfl⟩
  have h := congrArg List.length D.row_eq
  rw [List.length_ofFn] at h
  exact (firstSlot_add_le (D.mem_page (.inr c))).trans_eq h

end FurtherTheory.GraphHQFT
