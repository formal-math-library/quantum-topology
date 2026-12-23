/-
In a ladybug configuration the ends of the two surgery arcs alternate along one circle.
-/
import Canon.Khovanov.Ladybug
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Lemmas.Perm.CycleCount

/-!
# The ends of the surgery arcs of a ladybug configuration alternate

Lipshitz and Sarkar call two surgery arcs a ladybug configuration if they end on one circle and
their ends alternate along it.  `KhovanovB.IsLadybug` reads this off from the circles after one of
the two surgeries.  Here the circle itself is followed, from one end of the arc at the first
crossing: it passes the second crossing, the first and the second again before it closes up.

## Main results

* `Equiv.Perm.sameCycle_swap_mul_iterate_iff`: the two parts of a cycle that is cut at two points.
* `KhovanovB.isLadybug_iff_alternate`: the ends alternate exactly in a ladybug configuration.
-/

open Equiv Function

namespace Equiv.Perm

variable {α : Type*} [DecidableEq α] [Finite α]

/-- The cycle of `u` is cut at `u` and a later point.  Two of its points stay on one cycle exactly
when both or neither come before that point. -/
theorem sameCycle_swap_mul_iterate_iff (f : Perm α) {u : α} {m p q : ℕ} (h0 : 0 < m)
    (hm : m < minimalPeriod f u) (hp : p < minimalPeriod f u) (hq : q < minimalPeriod f u) :
    (swap u (f^[m] u) * f).SameCycle (f^[p] u) (f^[q] u) ↔ (p < m ↔ q < m) := by
  have hne {i j : ℕ} (hi : i < minimalPeriod f u) (hj : j < minimalPeriod f u)
      (h : f^[i] u = f^[j] u) : i = j := iterate_injOn_Iio_minimalPeriod hi hj h
  have key {i : ℕ} (hi : i < minimalPeriod f u) :
      (swap u (f^[m] u) * f).SameCycle (if i < m then u else f^[m] u) (f^[i] u) := by
    split_ifs with him
    · refine ⟨i, ?_⟩
      rw [zpow_natCast, ← iterate_eq_pow]
      exact iterate_swap_mul_eq f _ _ m (fun j hj hjm => ⟨fun h =>
        hj.ne' (hne (hjm.trans hm) (h0.trans hm) h), fun h => hjm.ne (hne (hjm.trans hm) hm h)⟩)
        i him
    · refine ⟨(i - m : ℕ), ?_⟩
      rw [zpow_natCast, ← iterate_eq_pow, swap_comm]
      refine (iterate_swap_mul_eq f _ _ (minimalPeriod f u - m) (fun j hj hjm => ?_) (i - m)
        (by omega)).trans (by rw [← iterate_add_apply, Nat.sub_add_cancel (not_lt.1 him)])
      rw [← iterate_add_apply]
      exact ⟨fun h => by have := hne (by omega) hm h; omega,
        fun h => by have := hne (j := 0) (by omega) (by omega) h; omega⟩
  have hcut : ¬ (swap u (f^[m] u) * f).SameCycle u (f^[m] u) :=
    not_sameCycle_swap_mul_of_sameCycle f ⟨m, by rw [zpow_natCast, ← iterate_eq_pow]⟩
      fun h => h0.ne (hne (h0.trans hm) hm h)
  have hp' := key hp
  have hq' := key hq
  by_cases h1 : p < m <;> by_cases h2 : q < m <;> simp only [h1, h2, if_true, if_false] at hp' hq' ⊢
  · simpa using hp'.symm.trans hq'
  · simpa using fun h => hcut (hp'.trans (h.trans hq'.symm))
  · simpa using fun h => hcut (hq'.trans (h.symm.trans hp'.symm))
  · simpa using hp'.symm.trans hq'

end Equiv.Perm

namespace KhovanovB

open Diagram

variable {D : PD}

/-- **A ladybug configuration: the ends of the surgery arcs alternate.**  Two crossings of a planar
code with the `0`-smoothing form a ladybug configuration exactly when the circle through the first,
followed from one end of its surgery arc, passes the second crossing, the first and the second again
before it closes up. -/
theorem isLadybug_iff_alternate (h : D.IsPlanar) {s : D.State} {a b : D.Crossing} :
    IsLadybug D s a b ↔ a ≠ b ∧ s a = false ∧ s b = false ∧ ∃ l m n : ℕ,
      0 < l ∧ l < m ∧ m < n ∧ n < minimalPeriod (D.smoothPerm s * D.edgePerm) (a, 0) ∧
        ((D.smoothPerm s * D.edgePerm)^[l] (a, 0)).1 = b ∧
        ((D.smoothPerm s * D.edgePerm)^[m] (a, 0)).1 = a ∧
        ((D.smoothPerm s * D.edgePerm)^[n] (a, 0)).1 = b := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  set f := D.smoothPerm s * D.edgePerm
  have hopp (c : D.Crossing) (k : ZMod 4) : χ (c, k + 2) = χ (c, k) :=
    D.checkerboard_opp h1 h2 (c, k)
  have hsucc (c : D.Crossing) (k : ZMod 4) : χ (c, k + 1) = !χ (c, k) :=
    D.checkerboard_rot h1 h2 (c, k)
  have ha2 : χ (a, 2) = χ (a, 0) := hopp a 0
  have hcol (i : ℕ) : χ (f^[i] (a, 0)) = χ (a, 0) :=
    (InvolutionPair.colour_eq_of_sameCycle h2 (D.checkerboard_smooth h1 h2 s)
      ⟨i, by rw [zpow_natCast, ← Perm.iterate_eq_pow]⟩).symm
  refine and_congr_right fun hab => and_congr_right fun hsa => and_congr_right fun hsb => ?_
  constructor
  · rintro ⟨hZ, hne⟩
    obtain ⟨j, hj⟩ : ∃ j, χ (b, j) = χ (a, 0) := by
      rcases Bool.eq_or_eq_not (χ (b, 0)) (χ (a, 0)) with h0 | h0
      · exact ⟨0, h0⟩
      · exact ⟨0 + 1, by rw [hsucc, h0, Bool.not_not]⟩
    have hj2 : χ (b, j + 2) = χ (a, 0) := (hopp b j).trans hj
    have pos {d : D.Dart} (hd : χ d = χ (a, 0)) (hZd : D.dartCircle s (a, 0) = D.dartCircle s d) :
        ∃ i < minimalPeriod f (a, 0), f^[i] (a, 0) = d := by
      obtain ⟨i, hi⟩ := ((PD.dartCircle_eq_iff_sameCycle h1 h2 s hd.symm).1 hZd).exists_nat_pow_eq
      refine ⟨i % minimalPeriod f (a, 0), Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts
        (f.injective.mem_periodicPts _)), ?_⟩
      rw [iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow, hi]
    obtain ⟨m, hm, hm'⟩ := pos ha2 ((hZ 0 0).trans (hZ 2 0).symm)
    obtain ⟨p, hp, hp'⟩ := pos hj (hZ 0 j)
    obtain ⟨q, hq, hq'⟩ := pos hj2 (hZ 0 (j + 2))
    have hcut := mt (D.dartCircle_opp_iff_zero (update s a true) b j).1 hne
    rw [PD.dartCircle_update_eq_iff_sameCycle h1 h2 s a hsa 0 hj hj2, ← hp', ← hq',
      show ((a, 0 + 2) : D.Dart) = f^[m] (a, 0) from hm'.symm] at hcut
    have h0 {i : ℕ} {d : D.Dart} (hi : f^[i] (a, 0) = d) (hd : d ≠ (a, 0)) : 0 < i :=
      Nat.pos_of_ne_zero fun h => hd (by rw [← hi, h, iterate_zero_apply])
    have hb (k i : ZMod 4) : ((b, k) : D.Dart) ≠ (a, i) := fun h =>
      hab (congrArg Prod.fst h).symm
    have hm0 : 0 < m := h0 hm' fun h =>
      (by decide : (2 : ZMod 4) ≠ 0) (congrArg Prod.snd h)
    have hne {i : ℕ} {k : ZMod 4} (hi : f^[i] (a, 0) = (b, k)) : i ≠ m := fun h =>
      hb k 2 (by rw [← hi, h, hm'])
    rw [Perm.sameCycle_swap_mul_iterate_iff f hm0 hm hp hq] at hcut
    have hp0 := h0 hp' (hb j 0)
    have hq0 := h0 hq' (hb (j + 2) 0)
    have hpm := hne hp'
    have hqm := hne hq'
    rcases lt_or_gt_of_ne hpm with hpm | hpm
    · exact ⟨p, m, q, hp0, hpm, by omega, hq, by rw [hp'], by rw [hm'], by rw [hq']⟩
    · exact ⟨q, m, p, hq0, by omega, hpm, hp, by rw [hq'], by rw [hm'], by rw [hp']⟩
  · rintro ⟨l, m, n, hl, hlm, hmn, hn, hlb, hma, hnb⟩
    have two {x y : D.Dart} (hxy : x ≠ y) (h : x.1 = y.1) (hχ : χ x = χ y) :
        y = (x.1, x.2 + 2) := by
      obtain ⟨c, i⟩ := x
      obtain ⟨c', k⟩ := y
      obtain rfl : c = c' := h
      have key : ∀ i k : ZMod 4, i = k ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 2 + 1 := by decide
      rcases key i k with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · simp [hsucc] at hχ
      · rfl
      · simp [hsucc, hopp] at hχ
    have inj {i j : ℕ} (hi : i < j) (hj : j < minimalPeriod f (a, 0)) :
        f^[i] (a, 0) ≠ f^[j] (a, 0) := fun h =>
      hi.ne (iterate_injOn_Iio_minimalPeriod (hi.trans hj) hj h)
    have circ (i : ℕ) : D.dartCircle s (a, 0) = D.dartCircle s (f^[i] (a, 0)) :=
      (PD.dartCircle_eq_iff_sameCycle h1 h2 s (hcol i).symm).2
        ⟨i, by rw [zpow_natCast, ← Perm.iterate_eq_pow]⟩
    have hm' : f^[m] (a, 0) = (a, 0 + 2) :=
      two (inj (hl.trans hlm) (hmn.trans hn)) hma.symm (hcol m).symm
    obtain ⟨j, hl'⟩ : ∃ j, f^[l] (a, 0) = (b, j) := ⟨_, Prod.ext hlb rfl⟩
    have hn' : f^[n] (a, 0) = (b, j + 2) := by
      have h := two (inj (hlm.trans hmn) hn) (hlb.trans hnb.symm) ((hcol l).trans (hcol n).symm)
      rwa [hl'] at h
    have hla := circ l
    have hna := circ n
    have hma := circ m
    rw [hl'] at hla
    rw [hn'] at hna
    rw [hm'] at hma
    refine ⟨fun i k => (PD.dartCircle_eq_of_opp D hma i 0).trans
      (hla.trans (PD.dartCircle_eq_of_opp D (hla.symm.trans hna) j k)), fun hne => ?_⟩
    have hcut := (D.dartCircle_opp_iff_zero (update s a true) b j).2 hne
    rw [PD.dartCircle_update_eq_iff_sameCycle h1 h2 s a hsa 0 (hl' ▸ hcol l) (hn' ▸ hcol n), ← hl',
      ← hn', ← hm', Perm.sameCycle_swap_mul_iterate_iff f (hl.trans hlm) (hmn.trans hn)
        ((hlm.trans hmn).trans hn) hn] at hcut
    omega

end KhovanovB
