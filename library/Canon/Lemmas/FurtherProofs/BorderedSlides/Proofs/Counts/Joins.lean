/-
Generators joined by a domain with a bigon.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Tips

/-!
# Generators joined by a domain with a bigon

Each generator is joined to at most one other by a domain of index one that contains a given bigon
next to a marked face, and there is at most one such domain.

## Main definitions

* `FurtherProofs.BorderedSlides.Joins`: the generators between which there is such a domain.

## Main results

* `FurtherProofs.BorderedSlides.IsTip.ncard_rigid`: the number of these domains.
* `FurtherProofs.BorderedSlides.IsTip.eq_right`, `eq_left`: each generator determines the other.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {a : M.Dart} {k l n : ℕ} {ι κ : Type} {C : Curves M ι κ}
  {X Y Z : Set M.Dart} {p q p' q' : List M.Dart}

/-! ### Differences -/

/-- The points of two lists. -/
theorem pts_append (p q : List M.Dart) (d : M.Dart) : pts (p ++ q) d = pts p d + pts q d := by
  simp [pts]

namespace Differ

/-- Differences one after the other. -/
theorem trans (h : Differ X Y p q) (h' : Differ Y Z p' q') : Differ X Z (p ++ p') (q ++ q') :=
  fun d => by
    rw [pts_append, pts_append]
    linear_combination h d + h' d

/-- A generator is determined by another one and the difference. -/
theorem eq_right (h : Differ X Y p q) (h' : Differ X Z p q) : Y = Z :=
  Set.indicator_one_inj ℤ (funext fun d => by linear_combination h' d - h d)

/-- A generator is determined by another one and the difference. -/
theorem eq_left (h : Differ X Z p q) (h' : Differ Y Z p q) : X = Y :=
  h.symm.eq_right h'.symm

end Differ

/-! ### Unmarked faces along a side -/

/-- A side that meets a marked face does not close up before it. -/
theorem turn_pow_succ_ne (hm : ∃ i : ℤ, M.marked ((turn M ^ i) a))
    (hu : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) a)) : (turn M ^ (n + 1)) a ≠ a := by
  intro hp
  obtain ⟨N, hN⟩ := (exists_marked_pow hm).1
  have hq : (turn M ^ N) a = (turn M ^ (N % (n + 1))) a := by
    conv_lhs => rw [← Nat.mod_add_div N (n + 1)]
    rw [pow_add, Equiv.Perm.mul_apply, pow_mul, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hp]
  rw [hq] at hN
  exact hu _ (Nat.lt_succ_iff.1 (Nat.mod_lt N n.succ_pos)) hN

/-- Unmarked faces along a side that meets a marked face are different. -/
theorem eq_of_turn_pow_eq (hm : ∃ i : ℤ, M.marked ((turn M ^ i) a))
    (hk : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) a)) (hl : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) a))
    (h : (turn M ^ k) a = (turn M ^ l) a) : k = l := by
  have key : ∀ {k l : ℕ}, (∀ i ≤ l, ¬ M.marked ((turn M ^ i) a)) →
      (turn M ^ k) a = (turn M ^ l) a → ¬ k < l := fun {k l} hl h hkl => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hkl
    refine turn_pow_succ_ne hm (n := n) (fun i hi => hl i (by omega)) ((turn M ^ k).injective ?_)
    rw [h, ← Equiv.Perm.mul_apply, ← pow_add, add_assoc]
  exact le_antisymm (not_lt.1 (key hk h.symm)) (not_lt.1 (key hl h))

/-- A generator has at most one point at the unmarked faces along a side. -/
theorem IsTuple.eq_of_turn_pow_mem (hX : IsTuple C X) (hm : ∃ i : ℤ, M.marked ((turn M ^ i) a))
    (hk : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) a)) (hl : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) a))
    (h : (turn M ^ k) a ∈ X) (h' : (turn M ^ l) a ∈ X) : k = l :=
  eq_of_turn_pow_eq hm hk hl ((hX.eq_of_turn_mem h' k).1 h)

/-- The number of elements of a set with at most one. -/
theorem ncard_eq_ite {α : Type*} {S : Set α} (hS : S.Subsingleton) {p : Prop} [Decidable p]
    (hp : S.Nonempty ↔ p) : S.ncard = if p then 1 else 0 := by
  split_ifs with h
  · obtain ⟨x, hx⟩ := hp.2 h
    exact Set.ncard_eq_one.2 ⟨x, hS.eq_singleton_of_mem hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 (mt hp.1 h), Set.ncard_empty]

/-! ### Domains that contain the bigon -/

/-- Two generators differ at the ends of some squares on both sides of a bigon. -/
def Joins (a : M.Dart) (X Y : Set M.Dart) : Prop :=
  ∃ n : ℕ, (∀ i ≤ n, ¬ M.marked ((turn M ^ i) a)) ∧
    Differ X Y [(turn M ^ n) a] [(turn M ^ n) (M.sB a)]

namespace IsTip

variable (hT : IsTip C a) (hC : IsNiceMap C)
include hT hC

open Classical in
/-- **The number of domains that contain the bigon.** -/
theorem ncard_rigid (hX : IsTuple C X) (hY : IsTuple C Y) {σ : Type} {z : σ → M.Dart}
    (hz : ∀ j, z j ∉ C.free) (f : σ → ℤ) {c : ℤ} (hc : c ≤ 4) :
    {v ∈ rigid C.free z f c X Y | v a ≠ 0}.ncard =
      if (f = 0 ∧ c = 4) ∧ Joins a X Y then 1 else 0 := by
  refine ncard_eq_ite (fun v hv w hw => ?_) ⟨?_, ?_⟩
  · exact hT.eq_of_ne_zero hC hX hY hv.1.1 (hv.1.2.2.trans_le hc) hv.2 hw.1.1
      (hw.1.2.2.trans_le hc) hw.2
  · rintro ⟨v, ⟨hv, hf, hw⟩, hva⟩
    obtain ⟨hw4, n, hn, hXY, rfl⟩ := hT.exists_band hC hX hY hv (hw.trans_le hc) hva
    refine ⟨⟨funext fun j => ?_, hw.symm.trans hw4⟩, n, hn, hXY⟩
    rw [← hf, (hT.isBand hC hn).eq_zero (.inr (hz j))]
    rfl
  · rintro ⟨⟨rfl, rfl⟩, n, hn, hXY⟩
    exact ⟨_, hT.band_mem_rigid hC hX hY hn hXY hz⟩

/-- A generator determines the next one. -/
theorem eq_right (hX : IsTuple C X) (h : Joins a X Y) (h' : Joins a X Z) : Y = Z := by
  obtain ⟨n, hn, hXY⟩ := h
  obtain ⟨m, hm, hXZ⟩ := h'
  obtain rfl := hX.eq_of_turn_pow_mem hT.marked hn hm (hT.mem hC hn hXY).1 (hT.mem hC hm hXZ).1
  exact hXY.eq_right hXZ

/-- A generator determines the one before. -/
theorem eq_left (hZ : IsTuple C Z) (h : Joins a X Z) (h' : Joins a Y Z) : X = Y := by
  obtain ⟨n, hn, hXZ⟩ := h
  obtain ⟨m, hm, hYZ⟩ := h'
  have key : ∀ {n}, (∀ i ≤ n, ¬ M.marked ((turn M ^ i) a)) →
      ∀ i ≤ n, ¬ M.marked ((turn M ^ i) (M.sB a)) := fun hn i hi => by
    rw [← hT.sA_eq, ← hC.sA_turn_pow (n := _) (fun j _ => hn j) hi, M.marked_sA]
    exact hn i hi
  obtain ⟨i, hi⟩ := (exists_marked_pow hT.marked).2
  obtain rfl := hZ.eq_of_turn_pow_mem ⟨i, by rwa [zpow_natCast]⟩ (key hn) (key hm)
    (hT.mem hC hn hXZ).2 (hT.mem hC hm hYZ).2
  exact hXZ.eq_left hYZ

end IsTip

end FurtherProofs.BorderedSlides
