/-
Orders of finitely many points in which each point hangs on a nearest one.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Closest pair orders

Repeatedly deleting one point of a closest pair lists finitely many points in an order in which
each point has, among its predecessors, a partner whose distance from it is the least distance
between two points listed so far.  When some points are marked, the partner of a marked point
can be taken marked and the first point is marked.

## Main results

* `Jacobi.Convergence.exists_closestPair_order`: the order.
-/

namespace Jacobi.Convergence

variable {V : Type*} [DecidableEq V] (d : V → V → ℝ) (P : V → Prop)

/-- A closest pair order of the points of a finite set with a marked point. -/
theorem exists_closestPair_list (hsymm : ∀ a b, d a b = d b a) :
    ∀ (m : ℕ) (s : Finset V), s.card = m → (∃ v ∈ s, P v) →
      ∃ (f : Fin m → V) (par : Fin m → Fin m), Function.Injective f ∧ (∀ k, f k ∈ s) ∧
        (∀ k : Fin m, (k : ℕ) = 0 → P (f k)) ∧ ∀ k : Fin m, (k : ℕ) ≠ 0 → par k < k ∧
          (P (f k) → P (f (par k))) ∧
          ∀ i j, i < j → j ≤ k → d (f k) (f (par k)) ≤ d (f i) (f j) := by
  intro m
  induction m with
  | zero =>
    intro s hs ⟨v, hv, _⟩
    simp [Finset.card_eq_zero.1 hs] at hv
  | succ m ih =>
    intro s hs hP
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨v, hv, hPv⟩ := hP
      refine ⟨fun _ => v, fun k => k, fun a b _ => Fin.ext (by omega), fun _ => hv,
        fun _ _ => hPv, fun k hk => absurd (show (k : ℕ) = 0 by omega) hk⟩
    · have hne : s.offDiag.Nonempty := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < s.card by omega)
        exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩
      obtain ⟨q, hq, hmin⟩ := s.offDiag.exists_min_image (fun q => d q.1 q.2) hne
      rw [Finset.mem_offDiag] at hq
      -- the point to delete is the unmarked one if exactly one is marked
      obtain ⟨a, b, ha, hb, hab, himp, hmin'⟩ : ∃ a b, a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ (P a → P b) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d a b ≤ d x y := by
        have hle : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d q.1 q.2 ≤ d x y := fun x hx y hy hxy =>
          hmin (x, y) (Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩)
        by_cases h : P q.1 → P q.2
        · exact ⟨q.1, q.2, hq.1, hq.2.1, hq.2.2, h, hle⟩
        · refine ⟨q.2, q.1, hq.2.1, hq.1, Ne.symm hq.2.2, ?_, ?_⟩
          · exact fun h2 => absurd (fun _ => h2) h
          · rw [hsymm]
            exact hle
      have hcard : (s.erase a).card = m := by rw [Finset.card_erase_of_mem ha, hs]; rfl
      have hP' : ∃ v ∈ s.erase a, P v := by
        obtain ⟨v, hv, hPv⟩ := hP
        by_cases hva : v = a
        · exact ⟨b, Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩, himp (hva ▸ hPv)⟩
        · exact ⟨v, Finset.mem_erase.2 ⟨hva, hv⟩, hPv⟩
      obtain ⟨f, par, hf, hfs, h0, hpar⟩ := ih (s.erase a) hcard hP'
      obtain ⟨j, hj⟩ : ∃ j, f j = b := by
        have himg : Finset.univ.image f = s.erase a :=
          Finset.eq_of_subset_of_card_le (fun x hx => by
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
            exact hfs k) (by rw [Finset.card_image_of_injective _ hf, hcard, Finset.card_univ,
              Fintype.card_fin])
        have hmem : b ∈ Finset.univ.image f := by
          rw [himg]
          exact Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
        simpa using hmem
      have hfa : ∀ k, f k ≠ a := fun k => (Finset.mem_erase.1 (hfs k)).1
      refine ⟨Fin.snoc f a, Fin.snoc (fun k => (par k).castSucc) j.castSucc, ?_, ?_, ?_, ?_⟩
      · intro x y hxy
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => rfl
          | cast y =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
            exact absurd hxy.symm (hfa y)
        | cast x =>
          induction y using Fin.lastCases with
          | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy; exact absurd hxy (hfa x)
          | cast y => simp only [Fin.snoc_castSucc] at hxy; rw [hf hxy]
      · intro k
        induction k using Fin.lastCases with
        | last => simpa using ha
        | cast k => simpa using (Finset.mem_erase.1 (hfs k)).2
      · intro k hk
        induction k using Fin.lastCases with
        | last => simp at hk; omega
        | cast k => simpa using h0 k (by simpa using hk)
      · intro k hk
        induction k using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hj]
          refine ⟨Fin.castSucc_lt_last j, himp, fun x y hxy _ => hmin' _ ?_ _ ?_ ?_⟩
          · induction x using Fin.lastCases with
            | last => simpa using ha
            | cast x => simpa using (Finset.mem_erase.1 (hfs x)).2
          · induction y using Fin.lastCases with
            | last => simpa using ha
            | cast y => simpa using (Finset.mem_erase.1 (hfs y)).2
          · induction x using Fin.lastCases with
            | last => exact absurd hxy (not_lt.2 (Fin.le_last y))
            | cast x =>
              induction y using Fin.lastCases with
              | last => simpa using hfa x
              | cast y => simpa using fun e => hxy.ne (congrArg Fin.castSucc (hf e))
        | cast k =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨hlt, hP2, hd⟩ := hpar k (by simpa using hk)
          refine ⟨hlt, hP2, fun x y hxy hy => ?_⟩
          induction x using Fin.lastCases with
          | last => exact absurd (hxy.trans_le hy) (not_lt.2 (Fin.le_last _))
          | cast x =>
            induction y using Fin.lastCases with
            | last => exact absurd hy (not_le.2 (Fin.castSucc_lt_last k))
            | cast y => simpa using hd x y (by simpa using hxy) (by simpa using hy)

/-- A closest pair order of all points of a finite type with a marked point. -/
theorem exists_closestPair_order [Fintype V] (hsymm : ∀ a b, d a b = d b a) (hP : ∃ v, P v)
    {n : ℕ} (hn : Fintype.card V = n) :
    ∃ (e : Fin n ≃ V) (par : Fin n → Fin n), (∀ k : Fin n, (k : ℕ) = 0 → P (e k)) ∧
      ∀ k : Fin n, (k : ℕ) ≠ 0 → par k < k ∧ (P (e k) → P (e (par k))) ∧
        ∀ i j, i < j → j ≤ k → d (e k) (e (par k)) ≤ d (e i) (e j) := by
  obtain ⟨v, hv⟩ := hP
  obtain ⟨f, par, hf, -, h0, hpar⟩ :=
    exists_closestPair_list d P hsymm n Finset.univ (by simpa using hn) ⟨v, Finset.mem_univ _, hv⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, by simpa using hn.symm⟩), par, h0, hpar⟩

end Jacobi.Convergence
