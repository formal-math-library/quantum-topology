/-
The successor of finitely many points on circles.
-/
import Canon.Lemmas.Reidemeister.ReadOffMoves
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The permutation of next points on circles

Finitely many different points on circles are permuted by the map to the next point along the
circle, and two points are in one cycle of this permutation if they are on one circle.

## Main results

* `FloerLinks.GrigsbyNi.Seam.sameCycle_of_fst_eq`: its cycles.
-/

open Reidemeister

namespace FloerLinks.GrigsbyNi.Seam

variable {κ Q : Type*} {T : κ → ℝ} {p : Q → κ × ℝ}

/-- **Points on one circle are in one cycle.** -/
theorem sameCycle_of_fst_eq [Finite Q] (hT : ∀ i, 0 < T i) {σ : Equiv.Perm Q}
    (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q') (hσ : ∀ a, IsNextPassage T p a (σ a))
    {a b : Q} (h : (p b).1 = (p a).1) : σ.SameCycle a b := by
  classical
  cases nonempty_fintype Q
  set P := T (p a).1 with hP
  suffices key : ∀ (N : ℕ) (u : ℝ) (c : Q) (k : ℤ), (p c).1 = (p a).1 →
      (p b).2 + k * P = u → (p c).2 < u → u ≤ (p c).2 + P →
      (Finset.univ.filter fun e => (p e).1 = (p a).1 ∧
        ∃ l : ℤ, (p c).2 < (p e).2 + l * P ∧ (p e).2 + l * P < u).card = N →
      σ.SameCycle c b by
    obtain ⟨k, h1, h2⟩ := exists_int_lt_add_mul_le (hT _) (p a).2 (p b).2
    exact key _ _ a k rfl rfl h1 h2 rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u c k hc hu h1 h2 hN
    obtain ⟨hd, l, hd1, hd2, hd3⟩ := hσ c
    rw [hc] at hd hd1 hd2 hd3
    rw [← hP] at hd1 hd2 hd3
    have hle : (p (σ c)).2 + l * P ≤ u := le_of_not_gt fun hlt =>
      hd3 b k h ⟨hu ▸ h1, hu ▸ hlt⟩
    rcases hle.lt_or_eq with hlt | heq
    · refine (Equiv.Perm.SameCycle.refl σ c).apply_left.symm.trans
        (?_ : σ.SameCycle (σ c) b)
      refine ih _ ?_ (u - l * P) (σ c) (k - l) hd (by rw [← hu]; push_cast; ring) (by linarith)
        (by linarith) rfl
      rw [← hN]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun e he => ?_) |>.2
        ⟨σ c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, l, hd1, hlt⟩, fun he => ?_⟩)
      · obtain ⟨-, he, m, hm1, hm2⟩ := Finset.mem_filter.1 he
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, he, m + l, ?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
      · obtain ⟨-, -, m, hm1, hm2⟩ := Finset.mem_filter.1 he
        have hpos : (0 : ℝ) < (m : ℝ) * P := by linarith
        have hm : (1 : ℝ) ≤ m := by
          exact_mod_cast (show (0 : ℤ) < m from by
            exact_mod_cast (pos_of_mul_pos_left hpos (hT _).le : (0 : ℝ) < m))
        have := mul_le_mul_of_nonneg_right hm (hT (p a).1).le
        rw [← hP] at this
        linarith
    · have : σ c = b := hinj _ _ ⟨hd.trans h.symm, l - k, by
        rw [hd, ← hP]; push_cast; linarith⟩
      exact this ▸ (Equiv.Perm.SameCycle.refl σ c).apply_right

end FloerLinks.GrigsbyNi.Seam
