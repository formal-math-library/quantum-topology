/-
Collared boundary circles of a ribbon graph, and chords.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Chord

/-!
# Collared boundary circles

Let `s` be a slot with a boundary, alone on its boundary circle.  The circle is collared at `s` if
the disc of `s` touches the circle only at the two corners next to `s`, and does not follow it along
an edge.  This is kept by chords.

## Main definitions

* `FurtherNotions.CircleCap.IsCollared`: collared circles.

## Main results

* `FurtherNotions.CircleCap.IsChord.isCollared`: chords keep collars.
* `FurtherNotions.CircleCap.IsChord.isCollared_of_not`: a collar whose disc the chord does not meet was
  there before.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization

variable {σ τ σ' τ' : Perm ℕ} {s p q b c x y e f : ℕ}

/-- The disc of `s` touches the boundary circle at `s` only next to `s`, and leaves it after the
next slot. -/
def IsCollared (σ τ : Perm ℕ) (s : ℕ) : Prop :=
  σ (σ s) ∉ rim σ τ s ∧ ∀ x ∈ rim σ τ s, σ.SameCycle s x → x = s ∨ x = σ s

/-- An equivalence relation between each point and the next holds along cycles. -/
theorem rel_of_sameCycle {g : Perm ℕ} {R : ℕ → ℕ → Prop} (hR : Equivalence R)
    (h : ∀ x, R x (g x)) (hxy : g.SameCycle x y) : R x y := by
  obtain ⟨i, rfl⟩ := hxy
  induction i using Int.induction_on with
  | zero => exact hR.refl _
  | succ i ih =>
    rw [add_comm, zpow_one_add, Perm.mul_apply]
    exact hR.trans ih (h _)
  | pred i ih =>
    refine hR.trans ih (hR.symm ?_)
    have := h ((g ^ (-(i : ℤ) - 1)) x)
    rwa [← Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this

/-- The other end of an edge on the circle. -/
theorem opposite_mem_rim_iff (hτ : ∀ x, τ (τ x) = x) : τ x ∈ rim σ τ s ↔ σ x ∈ rim σ τ s := by
  rw [← next_mem_rim_iff, hτ]

/-- The slot after the boundary is on the circle. -/
theorem next_self_mem_rim (hs : τ s = s) : σ s ∈ rim σ τ s := by
  have := (next_mem_rim_iff (σ := σ) (τ := τ) (s := s) (x := s)).2 self_mem_rim
  rwa [hs] at this

namespace IsChord

variable (h : IsChord σ τ σ' τ' p q b c)

include h

/-- The left end of the chord is in the disc of the slot after it. -/
theorem sameCycle_p : σ'.SameCycle p c := ⟨1, by rw [zpow_one, h.next_p]⟩

/-- The right end of the chord is in the disc of the slot after it. -/
theorem sameCycle_q : σ'.SameCycle q b := ⟨1, by rw [zpow_one, h.next_q]⟩

/-- A chord only cuts discs. -/
theorem sameCycle (hxy : σ'.SameCycle x y) :
    σ.SameCycle (if x = p then c else if x = q then b else x)
      (if y = p then c else if y = q then b else y) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  refine rel_of_sameCycle (R := fun x y => σ.SameCycle (if x = p then c else if x = q then b else x)
      (if y = p then c else if y = q then b else y))
    ⟨fun _ => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun x => ?_) hxy
  by_cases hp : x = p
  · subst hp
    rw [h.next_p, if_pos rfl, if_neg h₃.symm, if_neg h₅.symm]
  · by_cases hq : x = q
    · subst hq
      rw [h.next_q, if_neg hp, if_pos rfl, if_neg h₂.symm, if_neg h₄.symm]
    · rw [if_neg hp, if_neg hq]
      obtain ⟨h₇, h₈⟩ := h.next_ne hp hq
      rcases h.next_cases hp hq with ⟨h₉, h₁₀⟩ | ⟨h₉, h₁₀⟩ | ⟨-, -, h₁₀⟩
      · rw [h₁₀, if_pos rfl, ← sameCycle_apply_left, h₉]
        exact h.same
      · rw [h₁₀, if_neg h₁.symm, if_pos rfl, ← sameCycle_apply_left, h₉]
        exact h.same.symm
      · rw [h₁₀, if_neg h₇, if_neg h₈]
        exact sameCycle_apply_right.2 (.refl _ _)

/-- A chord only cuts discs: old slots. -/
theorem sameCycle_old (hx : x ≠ p) (hx' : x ≠ q) (hy : y ≠ p) (hy' : y ≠ q)
    (hxy : σ'.SameCycle x y) : σ.SameCycle x y := by
  simpa [hx, hx', hy, hy'] using h.sameCycle hxy

/-- A disc without an end of the chord is not cut. -/
theorem sameCycle_of_not (hp : ¬ σ'.SameCycle x p) (hq : ¬ σ'.SameCycle x q)
    (hxy : σ.SameCycle x y) : σ'.SameCycle x y := by
  have hR : Equivalence fun y z => σ'.SameCycle x y ↔ σ'.SameCycle x z :=
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  refine (rel_of_sameCycle hR (fun y => ?_) hxy).1 (.refl _ _)
  by_cases hyp : y = p
  · rw [hyp, h.next_left]
  by_cases hyq : y = q
  · rw [hyq, h.next_right]
  rcases h.next_cases hyp hyq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨-, -, h₂⟩
  · refine iff_of_false (fun h₃ => hp ?_) fun h₃ => hq ?_
    · rwa [← h₂, sameCycle_apply_right]
    · rwa [h₁, ← h.next_q, sameCycle_apply_right] at h₃
  · refine iff_of_false (fun h₃ => hq ?_) fun h₃ => hp ?_
    · rwa [← h₂, sameCycle_apply_right]
    · rwa [h₁, ← h.next_p, sameCycle_apply_right] at h₃
  · rw [← h₂, sameCycle_apply_right]

/-- **A collar whose disc the chord does not meet** was there before. -/
theorem isCollared_of_not (hsp : s ≠ p) (hsq : s ≠ q) (hp : ¬ σ'.SameCycle s p)
    (hq : ¬ σ'.SameCycle s q) (hc : IsCollared σ' τ' s) : IsCollared σ τ s ∧ σ' s = σ s := by
  have h₀ : σ' s = σ s := by
    rcases h.next_cases hsp hsq with ⟨-, h₂⟩ | ⟨-, h₂⟩ | ⟨-, -, h₂⟩
    · exact absurd ⟨1, by rw [zpow_one, h₂]⟩ hp
    · exact absurd ⟨1, by rw [zpow_one, h₂]⟩ hq
    · exact h₂
  obtain ⟨h₁, h₂⟩ := h.next_ne hsp hsq
  refine ⟨⟨?_, fun x hx hsx => ?_⟩, h₀⟩
  · rw [← h.next_mem_rim_iff hsp hsq h₁ h₂, ← h₀]
    exact hc.1
  · have h₃ := h.sameCycle_of_not hp hq hsx
    have hxp : x ≠ p := fun e => hp (e ▸ h₃)
    have hxq : x ≠ q := fun e => hq (e ▸ h₃)
    rw [← h₀]
    exact hc.2 x ((h.mem_rim_iff hsp hsq hxp hxq).2 hx) h₃

/-- **Chords keep collars.** -/
theorem isCollared (hs : τ s = s) (hsp : s ≠ p) (hsq : s ≠ q) (hc : IsCollared σ τ s) :
    IsCollared σ' τ' s := by
  -- an end of the chord on the circle and in the disc of `s` is the slot after `s`
  have key {p q b c : ℕ} (h : IsChord σ τ σ' τ' p q b c) (hsp : s ≠ p) (hsq : s ≠ q)
      (hp : p ∈ rim σ' τ' s) (hp' : σ'.SameCycle s p) : p = σ' s := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
    have h₇ : σ.SameCycle s c := by
      have := h.sameCycle hp'
      rwa [if_neg hsp, if_neg hsq, if_pos rfl] at this
    rcases hc.2 b ((h.p_mem_rim_iff hsp hsq).1 hp) (h₇.trans h.same.symm) with rfl | h₈
    · exact absurd (hp'.symm.trans h.sameCycle_q.symm) h.separate
    · exact (h.next_eq_p h₈.symm).symm
  constructor
  · -- the slot after the next one is off the circle
    have key' {p q b c : ℕ} (h : IsChord σ τ σ' τ' p q b c) (hsp : s ≠ p) (hsq : s ≠ q)
        (h₁ : σ s = b) (h₂ : σ' s = p) : σ' (σ' s) ∉ rim σ' τ' s := by
      obtain ⟨h₃, h₄, h₅, h₆, h₇, h₈⟩ := h.ne'
      rw [h₂, h.next_p, h.mem_rim_iff hsp hsq h₅.symm h₇.symm]
      intro hcS
      rcases hc.2 c hcS (((sameCycle_apply_right (y := s)).2 (.refl _ _)).trans
        (h₁ ▸ h.same)) with h₉ | h₉
      · exact h.next_c_ne (h₉ ▸ h₂)
      · exact h₈ (h₁.symm.trans h₉.symm)
    rcases h.next_cases hsp hsq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨-, -, h₂⟩
    · exact key' h hsp hsq h₁ h₂
    · exact key' h.symm hsq hsp h₁ h₂
    · obtain ⟨h₃, h₄⟩ := h.next_ne hsp hsq
      rw [h₂, h.next_mem_rim_iff hsp hsq h₃ h₄]
      exact hc.1
  · intro x hx hsx
    by_cases hxp : x = p
    · subst hxp
      exact Or.inr (key h hsp hsq hx hsx)
    by_cases hxq : x = q
    · subst hxq
      exact Or.inr (key h.symm hsq hsp hx hsx)
    rw [h.mem_rim_iff hsp hsq hxp hxq] at hx
    rcases hc.2 x hx (h.sameCycle_old hsp hsq hxp hxq hsx) with rfl | h₁
    · exact Or.inl rfl
    · -- the slot after `s` is cut off if the chord starts there
      have h₂ : σ'.SameCycle s (σ' s) := sameCycle_apply_right.2 (.refl _ _)
      rcases h.next_cases hsp hsq with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨-, -, h₄⟩
      · rw [h₄] at h₂
        rw [h₁, h₃] at hsx
        exact absurd (h₂.symm.trans (hsx.trans h.sameCycle_q.symm)) h.separate
      · rw [h₄] at h₂
        rw [h₁, h₃] at hsx
        exact absurd (hsx.symm.trans h₂ |> h.sameCycle_p.trans) h.separate
      · exact Or.inr (h₁.trans h₄.symm)

end IsChord

end FurtherNotions.CircleCap
