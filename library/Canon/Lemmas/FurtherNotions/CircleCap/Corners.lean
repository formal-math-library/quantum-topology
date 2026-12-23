/-
The corners on some boundary circles of a ribbon graph.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Chord
import Mathlib.Data.Set.Card

/-!
# The corners on boundary circles

## Main definitions

* `FurtherNotions.CircleCap.rimCorners`: the corners on the boundary circles of some slots.

## Main results

* `FurtherNotions.CircleCap.IsChord.isFirst_rimCorners`: chords between two of these corners.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization

variable {ι : Type*} {σ τ σ' τ' : Perm ℕ} {s : ι → ℕ} {p q b c x e f : ℕ} {R R' : Set ℕ}

/-- The corners on the boundary circles of the slots `s i`. -/
def rimCorners (σ τ : Perm ℕ) (s : ι → ℕ) : Set ℕ := {x | ∃ i, x ∈ rim σ τ (s i)}

/-- The corners on a single circle. -/
theorem rimCorners_const (s : ℕ) : rimCorners σ τ (fun _ : Unit => s) = rim σ τ s :=
  Set.ext fun _ => exists_const Unit

namespace IsChord

variable (h : IsChord σ τ σ' τ' p q b c)

include h

/-- A chord between two corners in a set catches the first slot in the set if it ends there. -/
theorem isFirst_mem (hR : ∀ x, x ≠ p → x ≠ q → (x ∈ R' ↔ x ∈ R)) (hb : b ∈ R) (hc : c ∈ R)
    (hp : p ∈ R') (hq : q ∈ R') (hep : e ≠ p) (heq : e ≠ q)
    (hf : IsFirst σ (fun x => x ∈ R) e f) :
    f = b ∧ IsFirst σ' (fun x => x ∈ R') e p ∨ f = c ∧ IsFirst σ' (fun x => x ∈ R') e q ∨
      f ≠ b ∧ f ≠ c ∧ IsFirst σ' (fun x => x ∈ R') e f := by
  obtain ⟨n, rfl, h₁, h₂⟩ := hf
  have old (m : ℕ) : (σ ^ m) e ≠ p ∧ (σ ^ m) e ≠ q := by
    induction m with
    | zero => exact ⟨hep, heq⟩
    | succ m ih => rw [pow_succ', Perm.mul_apply]; exact h.next_ne ih.1 ih.2
  have same (m : ℕ) (hm : m ≤ n) : (σ' ^ m) e = (σ ^ m) e := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h₃ : ¬ (σ ^ (m + 1)) e ∈ R := h₂ m hm
      rw [pow_succ', Perm.mul_apply] at h₃
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih (by omega)]
      exact h.next_of_ne (old m).1 (old m).2 (fun e => h₃ (e ▸ hb)) fun e => h₃ (e ▸ hc)
  have off (m : ℕ) (hm : m < n) : ¬ (σ' ^ (m + 1)) e ∈ R' := by
    rw [same _ hm, hR _ (old _).1 (old _).2]
    exact h₂ m hm
  have last : (σ' ^ (n + 1)) e = σ' ((σ ^ n) e) := by
    rw [pow_succ', Perm.mul_apply, same n le_rfl]
  have last' : (σ ^ (n + 1)) e = σ ((σ ^ n) e) := by rw [pow_succ', Perm.mul_apply]
  rcases h.next_cases (old n).1 (old n).2 with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₃', h₄⟩
  · exact Or.inl ⟨last'.trans h₃, n, last.trans h₄, hp, off⟩
  · exact Or.inr (Or.inl ⟨last'.trans h₃, n, last.trans h₄, hq, off⟩)
  · exact Or.inr (Or.inr ⟨last'.trans_ne h₃, last'.trans_ne h₃', n,
      last.trans (h₄.trans last'.symm), (hR _ (old _).1 (old _).2).2 h₁, off⟩)

variable (hs : ∀ i, s i ≠ p ∧ s i ≠ q)

include hs

/-- A chord does not change the corners on the circles. -/
theorem mem_rimCorners_iff (hp : x ≠ p) (hq : x ≠ q) :
    x ∈ rimCorners σ' τ' s ↔ x ∈ rimCorners σ τ s :=
  exists_congr fun i => h.mem_rim_iff (hs i).1 (hs i).2 hp hq

/-- The left end of the chord is on the circles if the slot at its other end is. -/
theorem p_mem_rimCorners_iff : p ∈ rimCorners σ' τ' s ↔ b ∈ rimCorners σ τ s :=
  exists_congr fun i => h.p_mem_rim_iff (hs i).1 (hs i).2

/-- The right end of the chord is on the circles if the slot at its other end is. -/
theorem q_mem_rimCorners_iff : q ∈ rimCorners σ' τ' s ↔ c ∈ rimCorners σ τ s :=
  exists_congr fun i => h.q_mem_rim_iff (hs i).1 (hs i).2

/-- The corner after an old slot. -/
theorem next_mem_rimCorners_iff (hp : x ≠ p) (hq : x ≠ q) :
    σ' x ∈ rimCorners σ' τ' s ↔ σ x ∈ rimCorners σ τ s :=
  exists_congr fun i => h.next_mem_rim_iff (hs i).1 (hs i).2 hp hq

/-- The first slot on the circles after an old one. -/
theorem isFirst_rimCorners (hb : b ∈ rimCorners σ τ s) (hc : c ∈ rimCorners σ τ s) (hep : e ≠ p)
    (heq : e ≠ q) (hf : IsFirst σ (fun x => x ∈ rimCorners σ τ s) e f) :
    f = b ∧ IsFirst σ' (fun x => x ∈ rimCorners σ' τ' s) e p ∨
      f = c ∧ IsFirst σ' (fun x => x ∈ rimCorners σ' τ' s) e q ∨
        f ≠ b ∧ f ≠ c ∧ IsFirst σ' (fun x => x ∈ rimCorners σ' τ' s) e f :=
  h.isFirst_mem (fun _ => h.mem_rimCorners_iff hs) hb hc ((h.p_mem_rimCorners_iff hs).2 hb)
    ((h.q_mem_rimCorners_iff hs).2 hc) hep heq hf

/-- The new slots are not on the old circles. -/
theorem ne_of_mem_rimCorners (hx : x ∈ rimCorners σ τ s) : x ≠ p ∧ x ≠ q := by
  obtain ⟨i, hx⟩ := hx
  exact ⟨fun e => h.p_notMem_rim (hs i).1 (e ▸ hx), fun e => h.q_notMem_rim (hs i).2 (e ▸ hx)⟩

/-- The corners on the circles that are followed by another one. -/
theorem ncard_rimCorners (hf : (rimCorners σ τ s).Finite) :
    (b ∈ rimCorners σ τ s ∧ c ∈ rimCorners σ τ s →
      {x ∈ rimCorners σ' τ' s | σ' x ∈ rimCorners σ' τ' s}.ncard =
        {x ∈ rimCorners σ τ s | σ x ∈ rimCorners σ τ s}.ncard + 2) ∧
      (¬ (b ∈ rimCorners σ τ s ∧ c ∈ rimCorners σ τ s) →
        {x ∈ rimCorners σ' τ' s | σ' x ∈ rimCorners σ' τ' s} =
          {x ∈ rimCorners σ τ s | σ x ∈ rimCorners σ τ s}) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.ne'
  have hp : p ∉ rimCorners σ τ s := fun hp => (h.ne_of_mem_rimCorners hs hp).1 rfl
  have hq : q ∉ rimCorners σ τ s := fun hq => (h.ne_of_mem_rimCorners hs hq).2 rfl
  have hp' : p ∈ rimCorners σ' τ' s ∧ σ' p ∈ rimCorners σ' τ' s ↔
      b ∈ rimCorners σ τ s ∧ c ∈ rimCorners σ τ s := by
    rw [h.next_p, h.p_mem_rimCorners_iff hs, h.mem_rimCorners_iff hs h₃.symm h₅.symm]
  have hq' : q ∈ rimCorners σ' τ' s ∧ σ' q ∈ rimCorners σ' τ' s ↔
      b ∈ rimCorners σ τ s ∧ c ∈ rimCorners σ τ s := by
    rw [h.next_q, h.q_mem_rimCorners_iff hs, h.mem_rimCorners_iff hs h₂.symm h₄.symm, and_comm]
  have old {x : ℕ} (hxp : x ≠ p) (hxq : x ≠ q) :
      x ∈ rimCorners σ' τ' s ∧ σ' x ∈ rimCorners σ' τ' s ↔
        x ∈ rimCorners σ τ s ∧ σ x ∈ rimCorners σ τ s := by
    rw [h.mem_rimCorners_iff hs hxp hxq, h.next_mem_rimCorners_iff hs hxp hxq]
  constructor <;> intro hbc
  · have e : {x ∈ rimCorners σ' τ' s | σ' x ∈ rimCorners σ' τ' s} =
        insert p (insert q {x ∈ rimCorners σ τ s | σ x ∈ rimCorners σ τ s}) := by
      ext x
      by_cases hxp : x = p
      · simp [hxp, hp', hbc]
      by_cases hxq : x = q
      · simp [hxq, hq', hbc]
      simp [hxp, hxq, old hxp hxq]
    have hf' : {x ∈ rimCorners σ τ s | σ x ∈ rimCorners σ τ s}.Finite := hf.subset fun x hx => hx.1
    rw [e, Set.ncard_insert_of_notMem _ (hf'.insert q), Set.ncard_insert_of_notMem _ hf']
    · exact fun hq' => hq hq'.1
    · rintro (hp' | hp')
      · exact h₁ hp'
      · exact hp hp'.1
  · ext x
    by_cases hxp : x = p
    · simp [hxp, hp', hbc, hp]
    by_cases hxq : x = q
    · simp [hxq, hq', hbc, hq]
    simp [old hxp hxq]

end IsChord

end FurtherNotions.CircleCap
