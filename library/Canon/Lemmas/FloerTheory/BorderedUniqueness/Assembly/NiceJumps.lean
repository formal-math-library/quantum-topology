/-
The jumps of non-negative periodic domains of codes with small faces.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic
import Canon.Lemmas.FloerAnalysis.HAT.CodeGrading

/-!
# Periodic domains of codes with small faces

In a code with small faces the β-sides of a face end at the ends of each of its α-sides, so the
jumps across them are those across the β-sides of the face beyond any α-side.  The face of the
base point jumps only upwards, so if it reaches every face across α-sides, a non-negative periodic
domain does not jump across the β-circles, and vanishes when the α-curves do not separate.

## Main results

* `FloerTheory.BorderedUniqueness.eq_zero_of_hasSmallFaces`: the domain vanishes.
-/

namespace FloerTheory.BorderedUniqueness

open Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing FloerAnalysis.CodeDarts

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P : Finset (Fin m × ZMod 4)}

/-- Beside an end of a β-circle the corners are at a crossing, on either side of it. -/
theorem isAlphaEnd_sub_one {d : Fin m × ZMod 4} (hd : d.1 ≠ p₀) :
    IsAlphaEnd p₀ (d.1, d.2 - 1) ↔ ¬IsAlphaEnd p₀ d := by
  have h := (by decide : ∀ k : ZMod 4, (k - 1 = 0 ∨ k - 1 = 2) ↔ ¬(k = 0 ∨ k = 2)) d.2
  simp only [IsAlphaEnd, hd, false_or]
  exact h

/-- An end of a β-circle is followed along its face by one of an α-curve. -/
theorem isAlphaEnd_faceNext (hedge : ∀ d, edge (edge d) = d)
    (hα : ∀ d, IsAlphaEnd p₀ d → IsAlphaEnd p₀ (edge d)) {d : Fin m × ZMod 4}
    (hd : ¬IsAlphaEnd p₀ d) : IsAlphaEnd p₀ (faceNext edge d) ∧ (faceNext edge d).1 ≠ p₀ := by
  have he : ¬IsAlphaEnd p₀ (edge d) := fun h => hd (hedge d ▸ hα _ h)
  have hne : (edge d).1 ≠ p₀ := fun h => he (Or.inl h)
  exact ⟨(isAlphaEnd_sub_one hne).2 he, hne⟩

/-- **A non-negative periodic domain of a code with small faces vanishes** when complements of
both families are connected. -/
theorem eq_zero_of_hasSmallFaces (hedge : ∀ d, edge (edge d) = d)
    (hα : ∀ d, IsAlphaEnd p₀ d → IsAlphaEnd p₀ (edge d))
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (hsmall : HasSmallFaces p₀ edge P)
    (halpha : ∀ g : Fin m × ZMod 4 → ℤ, (∀ d, g (faceNext edge d) = g d) → (∀ d ∈ P, g d = 0) →
      (∀ d, ¬IsAlphaEnd p₀ d → g (edge d) = g d) → g = 0)
    (hbeta : ∀ g : Fin m × ZMod 4 → ℤ, (∀ d, g (faceNext edge d) = g d) → (∀ d ∈ P, g d = 0) →
      (∀ d, IsAlphaEnd p₀ d → g (edge d) = g d) → g = 0)
    {f : Fin m × ZMod 4 → ℤ} (hf : ∀ d, f (faceNext edge d) = f d) (hf0 : ∀ d ∈ P, f d = 0)
    (hper : ∀ p, p ≠ p₀ → f (p, 1) + f (p, 3) = f (p, 0) + f (p, 2)) (hpos : ∀ d, 0 ≤ f d) :
    f = 0 := by
  classical
  set F := faceNext edge with hF
  have hinj : Injective F := faceNext_injective hedge
  -- through a crossing the jump across a β-circle only changes its sign
  have hopp : ∀ p, p ≠ p₀ → ∀ k : ZMod 4, (k = 1 ∨ k = 3) →
      jump f (p, k + 2) = -jump f (p, k) := fun p hp k hk => by
    have h := hper p hp
    rcases hk with rfl | rfl
    · show f (p, 3) - f (p, 2) = -(f (p, 1) - f (p, 0))
      linarith
    · show f (p, 1) - f (p, 0) = -(f (p, 3) - f (p, 2))
      linarith
  -- the face of a corner jumps upwards across its β-sides
  let Good : Fin m × ZMod 4 → Prop := fun c =>
    ∀ i, ¬IsAlphaEnd p₀ (F^[i] c) → jump f (F^[i] c) ≤ 0
  have hperiod : ∀ c, c ∈ periodicPts F := fun c => hinj.mem_periodicPts c
  have hgood_iff : ∀ c, Good (F c) ↔ Good c := fun c => by
    refine ⟨fun h i => ?_, fun h i => by rw [← iterate_succ_apply]; exact h _⟩
    have h1 := h (i + (minimalPeriod F c - 1))
    have hN := minimalPeriod_pos_of_mem_periodicPts (hperiod c)
    rwa [← iterate_succ_apply, show (i + (minimalPeriod F c - 1)).succ = i + minimalPeriod F c by
      omega, iterate_add_apply, iterate_minimalPeriod] at h1
  have hgood_mem : ∀ c ∈ P, Good c := fun c hc i _ => by
    rw [jump, hf0 _ ((iterate_mem_iff hP i c).2 hc), zero_sub, neg_nonpos]
    exact hpos _
  have hgood_step : ∀ c, IsAlphaEnd p₀ c → Good (edge c) → Good c := by
    intro c hc hg i hb
    have hg0 : ∀ j, ¬IsAlphaEnd p₀ (F^[j] (edge c)) → jump f (F^[j] (edge c)) ≤ 0 := hg
    set N := minimalPeriod F c with hN
    have hNpos : 0 < N := minimalPeriod_pos_of_mem_periodicPts (hperiod c)
    by_cases hcP : c ∈ P
    · exact hgood_mem c hcP i hb
    -- the β-side is next to the α-side, on either hand
    have hcases : i % N = 1 ∨ i % N + 1 = N := by
      have hlt : i % N < N := Nat.mod_lt _ hNpos
      have hi0 : i % N ≠ 0 := fun h0 => by
        rw [← iterate_mod_minimalPeriod_eq, ← hN, h0] at hb
        exact hb hc
      have hcard : N = 2 ∨ N = 3 ∨ (N = 4 ∧ ∀ j, (F^[j] c).1 ≠ p₀) := by
        have h := hsmall c hcP
        rw [card_faceOf hedge c, ← hN] at h
        split_ifs at h with hp
        · exact .inr (.inl h.1)
        · refine h.imp id fun h => .inr ⟨h, fun j hj => hp ?_⟩
          exact Finset.mem_image.2 ⟨_, (mem_faceOf_iff hedge).2 ⟨j, rfl⟩, hj⟩
      rcases hcard with h | h | ⟨h, hne⟩
      · omega
      · omega
      · by_contra hno
        have h2 : i % N = 2 := by omega
        rw [← iterate_mod_minimalPeriod_eq, ← hN, h2] at hb
        have h3 := isAlphaEnd_faceNext hedge hα hb
        have h4 : ¬IsAlphaEnd p₀ (F^[N] c) := by
          rw [h]
          intro h4
          have he : IsAlphaEnd p₀ (edge (F^[3] c)) := hα _ (by
            rw [iterate_succ_apply' F 2]; exact h3.1)
          have hq : (edge (F^[3] c)).1 ≠ p₀ := by
            have := hne 4
            rwa [iterate_succ_apply'] at this
          rw [iterate_succ_apply' F 3] at h4
          exact (isAlphaEnd_sub_one hq).1 h4 he
        rw [hN, iterate_minimalPeriod] at h4
        exact h4 hc
    have hb' : ¬IsAlphaEnd p₀ (F^[i % N] c) := by rwa [hN, iterate_mod_minimalPeriod_eq]
    suffices jump f (F^[i % N] c) ≤ 0 by rwa [hN, iterate_mod_minimalPeriod_eq] at this
    rcases hcases with h | h
    · -- the side that follows: the face beyond comes in along its continuation
      rw [h, iterate_one] at hb' ⊢
      have hq : (edge c).1 ≠ p₀ := fun e => hb' (Or.inl e)
      set q := (edge c).1
      set l := (edge c).2
      have hl : l - 1 = 1 ∨ l - 1 = 3 :=
        (by decide : ∀ k : ZMod 4, ¬(k = 0 ∨ k = 2) → k = 1 ∨ k = 3) _ fun e => hb' (Or.inr e)
      have hl' : ¬IsAlphaEnd p₀ (q, l + 1) := by
        have := (by decide : ∀ k : ZMod 4, (k - 1 = 1 ∨ k - 1 = 3) → k + 1 ≠ 0 ∧ k + 1 ≠ 2) l hl
        rintro (e | e | e)
        exacts [hq e, this.1 e, this.2 e]
      set e := edge (q, l + 1) with he
      have hFe : F e = edge c := by
        simp only [hF, he, faceNext, hedge]
        exact Prod.ext rfl (add_sub_cancel_right _ _)
      have he' : ¬IsAlphaEnd p₀ e := fun h => hl' (hedge (q, l + 1) ▸ hα _ h)
      obtain ⟨j, hj⟩ : ∃ j, F^[j] (edge c) = e := by
        refine ⟨minimalPeriod F e - 1, ?_⟩
        rw [← hFe, ← iterate_succ_apply, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (minimalPeriod_pos_of_mem_periodicPts (hperiod e)),
          iterate_minimalPeriod]
      have h1 := hg0 j (by rwa [hj])
      rw [hj, he, jump_edge hedge hf] at h1
      have h2 := hopp q hq (l - 1) hl
      rw [show l - 1 + 2 = l + 1 by ring] at h2
      show jump f (q, l - 1) ≤ 0
      linarith
    · -- the side that precedes: the face beyond goes out along its continuation
      set e := F^[i % N] c
      have hFe : F e = c := by
        rw [← iterate_succ_apply' F, Nat.succ_eq_add_one, h, hN, iterate_minimalPeriod]
      have hp : c.1 ≠ p₀ := fun hp => (isAlphaEnd_faceNext hedge hα hb').2 (by
        show (F e).1 = p₀
        rw [hFe]
        exact hp)
      set k := c.2
      have hk : k = 0 ∨ k = 2 := hc.resolve_left hp
      have hFec : F (edge c) = (c.1, k - 1) := by simp only [hF, faceNext, hedge, k]
      have hk' : ¬IsAlphaEnd p₀ (c.1, k - 1) := by
        rw [isAlphaEnd_sub_one hp]
        exact not_not.2 hc
      have h1 := hg0 1 (by rwa [iterate_one, hFec])
      rw [iterate_one, hFec] at h1
      have hee : edge e = (c.1, k + 1) := by
        have h2 := congrArg Prod.snd hFe
        simp only [hF, faceNext] at h2
        refine Prod.ext (congrArg Prod.fst hFe :) ?_
        show (edge e).2 = c.2 + 1
        rw [← h2, sub_add_cancel]
      have h2 := hopp c.1 hp (k - 1)
        ((by decide : ∀ k : ZMod 4, (k = 0 ∨ k = 2) → k - 1 = 1 ∨ k - 1 = 3) k hk)
      rw [show k - 1 + 2 = k + 1 by ring, ← hee, jump_edge hedge hf] at h2
      linarith
  -- all faces are reached across α-sides
  have hall : ∀ c, Good c := fun c => by
    have h := hbeta (fun c => if Good c then 0 else 1) (fun d => by
      show (if Good (F d) then (0 : ℤ) else 1) = if Good d then 0 else 1
      simp only [hgood_iff d])
      (fun d hd => if_pos (hgood_mem d hd)) (fun d hd => ?_)
    · have := congrFun h c
      simpa using this
    · have : Good (edge d) ↔ Good d :=
        ⟨hgood_step d hd, fun h => hgood_step _ (hα d hd) ((hedge d).symm ▸ h)⟩
      simp only [this]
  refine halpha f hf hf0 fun d hd => ?_
  have h1 := hall d 0 hd
  have he : ¬IsAlphaEnd p₀ (edge d) := fun h => hd (hedge d ▸ hα _ h)
  have h2 := hall (edge d) 0 he
  rw [iterate_zero_apply] at h1 h2
  rw [jump_edge hedge hf] at h2
  have h3 : jump f d = 0 := by linarith
  rw [jump, sub_eq_zero] at h3
  rw [apply_edge hedge hf, ← h3]

end FloerTheory.BorderedUniqueness
