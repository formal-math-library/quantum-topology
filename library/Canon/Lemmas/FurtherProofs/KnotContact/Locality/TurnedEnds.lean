/-
Discs on a link with another puncture at infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedDiscs

/-!
# Discs with another puncture at infinity

Each puncture of a disc on a link can be carried to infinity.

## Main result

* `KnotContact.IsDisc.exists_turn`
-/

noncomputable section

namespace KnotContact

open LinkCoordinates (turnedPoint)

variable {K : SpaceKnot} {p : Space} {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase}

private theorem exists_snoc {α : Type*} {k : ℕ} (e : Fin (k + 1) → α) (a : α) :
    ∃ d : Fin (k + 1) → α, (∀ i : Fin k, d i.castSucc = e i.succ) ∧ d (Fin.last k) = a :=
  ⟨Fin.snoc (α := fun _ => α) (fun i => e i.succ) a, by simp, by simp⟩

/-- The first puncture can be carried to infinity, and then infinity is the last one. -/
private theorem IsDisc.exists_turn_zero (hJ : ∀ y : Phase, y.2 ≠ 0 → ∀ v, J y (J y v) = -v) {k : ℕ}
    {x : Fin (k + 1) → ℝ} {u : ℂ → Phase} {c : LinkChord K p × Bool}
    {e d : Fin (k + 1) → LinkChord K p × Bool}
    (hu : IsDisc L J x u (c.1.cylinder c.2) fun i => (e i).1.cylinder (e i).2)
    (hd : ∀ i : Fin k, d i.castSucc = e i.succ) (hd' : d (Fin.last k) = (c.1, !c.2)) :
    ∃ (y : Fin (k + 1) → ℝ) (v : ℂ → Phase),
      IsDisc L J y v ((e 0).1.cylinder !(e 0).2) (fun j => (d j).1.cylinder (d j).2) ∧
      ∀ s : ℝ, (∀ j, s ≠ x j) → ∃ t : ℝ, (∀ j, t ≠ y j) ∧ v t = u s := by
  refine ⟨turnedPoint x, fun z => u (x 0 - z⁻¹), ?_, fun s hs => ?_⟩
  · convert hu.turn_cylinder hJ using 2 with i
    induction i using Fin.lastCases with
    | last => simp [hd']
    | cast i => simp [hd]
  have h0 : x 0 - s ≠ 0 := sub_ne_zero.2 (hs 0).symm
  refine ⟨(x 0 - s)⁻¹, fun j hj => ?_, ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [turnedPoint, Fin.snoc_last, inv_eq_zero] at hj
      exact h0 hj
    | cast j =>
      simp only [turnedPoint, Fin.snoc_castSucc, inv_inj, sub_right_inj] at hj
      exact hs _ hj
  · push_cast
    rw [inv_inv, sub_sub_cancel]

/-- **Discs with another puncture at infinity**: the other ends are the same, and what was at
infinity is turned about. -/
theorem IsDisc.exists_turn (hJ : ∀ y : Phase, y.2 ≠ 0 → ∀ v, J y (J y v) = -v) {k : ℕ}
    {x : Fin k → ℝ} {u : ℂ → Phase} {c : LinkChord K p × Bool} {e : Fin k → LinkChord K p × Bool}
    (hu : IsDisc L J x u (c.1.cylinder c.2) fun i => (e i).1.cylinder (e i).2) (i : Fin k) :
    ∃ (y : Fin k → ℝ) (v : ℂ → Phase) (d : Fin k → LinkChord K p × Bool),
      IsDisc L J y v ((e i).1.cylinder !(e i).2) (fun j => (d j).1.cylinder (d j).2) ∧
      (∃ j, d j = (c.1, !c.2)) ∧ (∀ l ≠ i, ∃ j, d j = e l) ∧
      (∀ j, d j = (c.1, !c.2) ∨ ∃ l ≠ i, d j = e l) ∧
      ∀ s : ℝ, (∀ j, s ≠ x j) → ∃ t : ℝ, (∀ j, t ≠ y j) ∧ v t = u s := by
  obtain _ | k := k
  · exact i.elim0
  induction i using Fin.induction generalizing x u c e with
  | zero =>
    obtain ⟨d, hd, hd'⟩ := exists_snoc e (c.1, !c.2)
    obtain ⟨y, v, hv, hs⟩ := hu.exists_turn_zero hJ hd hd'
    refine ⟨y, v, d, hv, ⟨_, hd'⟩, fun l hl => ?_, fun j => ?_, hs⟩
    · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hl
      exact ⟨_, hd l⟩
    · induction j using Fin.lastCases with
      | last => exact .inl hd'
      | cast j => exact .inr ⟨_, Fin.succ_ne_zero j, hd j⟩
  | succ i ih =>
    obtain ⟨d, hd, hd'⟩ := exists_snoc e (c.1, !c.2)
    obtain ⟨y, v, hv, hs⟩ := hu.exists_turn_zero hJ hd hd'
    obtain ⟨y', v', d', hv', ⟨j₀, hj₀⟩, h1, h2, hs'⟩ := ih (c := ((e 0).1, !(e 0).2)) hv
    have hi : Fin.last k ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    rw [hd] at hv'
    rw [Bool.not_not] at hj₀ h2
    refine ⟨y', v', d', hv', ?_, fun l hl => ?_, fun j => ?_, fun s h => ?_⟩
    · rw [← hd']
      exact h1 _ hi
    · obtain rfl | ⟨l, rfl⟩ := l.eq_zero_or_eq_succ
      · exact ⟨j₀, hj₀⟩
      · rw [← hd]
        exact h1 _ fun h3 => hl (congrArg Fin.succ (Fin.castSucc_injective k h3))
    · obtain h3 | ⟨l, hl, h3⟩ := h2 j
      · exact .inr ⟨0, (Fin.succ_ne_zero i).symm, h3⟩
      · induction l using Fin.lastCases with
        | last => exact .inl (h3.trans hd')
        | cast l => exact .inr ⟨l.succ, fun h4 =>
            hl (congrArg Fin.castSucc (Fin.succ_injective k h4)), h3.trans (hd l)⟩
    · obtain ⟨t, ht, ht'⟩ := hs s h
      obtain ⟨t', h3, h4⟩ := hs' t ht
      exact ⟨t', h3, h4.trans ht'⟩

end KnotContact
