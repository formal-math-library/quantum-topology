/-
Words of letters around the cycle of critical points on the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LocalSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NextSigns
import Mathlib.Data.ZMod.Basic

/-!
# Words around the cycle

Each letter leads from one of four critical points to the next one.  The letters of a word of four
letters start at all of them, and then one comes back from the end of each letter to its start.

## Main definition

* `FurtherProofs.PropertyP.cyclePoint`: the critical points on the neck of genus two.

## Main results

* `FurtherProofs.PropertyP.IsWalk.exists_start_eq`: long words.
* `FurtherProofs.PropertyP.exists_isWalk_back`: the way back.
-/

open Function

namespace FurtherProofs.PropertyP

/-- The critical points on the neck of genus two to which the letters lead in turn. -/
def cyclePoint : ZMod 4 → Fin 3 → ℤˣ := ![![1, 1, 1], ![-1, -1, -1], ![1, 1, -1], ![-1, -1, 1]]

theorem injective_cyclePoint : Injective cyclePoint := by decide

theorem nextSigns_cyclePoint (z : ZMod 4) : nextSigns 1 1 (cyclePoint z) = cyclePoint (z + 1) := by
  revert z
  decide

theorem exists_cyclePoint_eq {p : Fin 3 → ℤˣ} (hp : p 1 = p 0) : ∃ z, cyclePoint z = p := by
  revert p
  decide

variable {C P : Type*} {start stop : C → P} {pt : ZMod 4 → P} (hpt : Injective pt)
  (hC : ∀ c, ∃ z, start c = pt z ∧ stop c = pt (z + 1))

include hpt hC

/-- **The letters of a long word** start at all points of the cycle. -/
theorem IsWalk.exists_start_eq {w : List C} {p q : P} (hw : IsWalk start stop p w q)
    (h : 4 ≤ w.length) (z : ZMod 4) : ∃ c ∈ w, start c = pt z := by
  have key : ∀ (w : List C) (z : ZMod 4), IsWalk start stop (pt z) w q → ∀ i < w.length,
      ∃ c ∈ w, start c = pt (z + i) := fun w => by
    induction w with
    | nil => exact fun z _ i hi => absurd hi (Nat.not_lt_zero i)
    | cons c w ih =>
      rintro z ⟨hc, hw⟩ i hi
      obtain ⟨z', h1, h2⟩ := hC c
      obtain rfl : z' = z := hpt (h1.symm.trans hc)
      rcases i with _ | i
      · exact ⟨c, List.mem_cons_self, by simpa using hc⟩
      · obtain ⟨c', hc', h3⟩ := ih _ (h2 ▸ hw) i (Nat.lt_of_succ_lt_succ hi)
        exact ⟨c', List.mem_cons_of_mem _ hc', by
          rw [h3, Nat.cast_succ, add_comm (i : ZMod 4), add_assoc]⟩
  obtain ⟨z₀, rfl⟩ : ∃ z₀, p = pt z₀ := by
    rcases w with _ | ⟨c, w⟩
    · simp at h
    · obtain ⟨z₀, h1, -⟩ := hC c
      exact ⟨z₀, hw.1.symm.trans h1⟩
  obtain ⟨c, hc, h1⟩ := key w z₀ hw (z - z₀).val ((ZMod.val_lt _).trans_le h)
  exact ⟨c, hc, by rw [h1, ZMod.natCast_zmod_val, add_sub_cancel]⟩

/-- **From the end of each letter** one comes back to its start, if there are letters from all
points. -/
theorem exists_isWalk_back {K : C → Prop} (hK : ∀ z, ∃ c, K c ∧ start c = pt z) (c : C) :
    ∃ w, (∀ c ∈ w, K c) ∧ IsWalk start stop (stop c) w (start c) := by
  have key : ∀ (n : ℕ) (z : ZMod 4), ∃ w, (∀ c ∈ w, K c) ∧
      IsWalk start stop (pt z) w (pt (z + n)) := fun n => by
    induction n with
    | zero => exact fun z => ⟨[], by simp, by simp [IsWalk]⟩
    | succ n ih =>
      intro z
      obtain ⟨c, hc, h1⟩ := hK z
      obtain ⟨z', h2, h3⟩ := hC c
      obtain rfl : z' = z := hpt (h2.symm.trans h1)
      obtain ⟨w, hw, h4⟩ := ih (z' + 1)
      refine ⟨c :: w, List.forall_mem_cons.2 ⟨hc, hw⟩, h1, ?_⟩
      rwa [h3, Nat.cast_succ, add_comm (n : ZMod 4), ← add_assoc]
  obtain ⟨z, h1, h2⟩ := hC c
  obtain ⟨w, hw, h3⟩ := key 3 (z + 1)
  refine ⟨w, hw, ?_⟩
  rw [add_assoc, show (1 : ZMod 4) + (3 : ℕ) = 0 from rfl, add_zero] at h3
  rwa [h1, h2]

end FurtherProofs.PropertyP
