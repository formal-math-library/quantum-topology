/-
The Alexander function of the top state of a blown grid.
-/
import Canon.Lemmas.Grid.Weight.Closing
import Canon.Lemmas.Grid.TauFunction

/-!
# The top state of a blown grid

Twice the Alexander function of the top state of a grid of a knot counts the pairs of marks.  For
a grid labelled along its knot it is `1` minus the blown framing, plus the number of edges going
up and minus the number of edges going left.  Counting the same pairs in a blown grid shows that
its value is `n` times that of the companion when the framing is zero.

## Main results

* `Grid.Diagram.two_mul_totalAlexander_topState`: the count of pairs.
* `Grid.two_mul_totalAlexander_topState_add_blownFraming`: the value in a labelling by the knot.
* `Grid.two_mul_totalAlexander_topState_blownGrid`: the value of a blown grid.
* `Grid.mul_totalAlexander_topState_le_of_hasHatCycle`: the bound on the levels with a class.
-/

open Finset

namespace Grid

variable {m n L : ℕ}

/-- One component, as a number. -/
private theorem card_component_eq_one (G : Diagram (m + 1)) (hG : ∀ i j, G.comp i = G.comp j) :
    Fintype.card G.Component = 1 :=
  Fintype.card_eq_one_iff.2 ⟨G.comp 0, fun y => by
    obtain ⟨i, rfl⟩ := G.comp_surjective y
    exact hG i 0⟩

/-- **The Alexander function of the top state** in terms of the pairs of marks. -/
theorem Diagram.two_mul_totalAlexander_topState (G : Diagram (m + 1))
    (hG : ∀ i j, G.comp i = G.comp j) :
    2 * G.totalAlexander G.topState =
      2 * (∑ i, ∑ j, if i ≤ j ∧ G.O i < G.X j then 1 else 0) -
        (∑ i, ∑ j, if i < j ∧ G.O i < G.O j then 1 else 0) -
        (∑ i, ∑ j, if i < j ∧ G.X i < G.X j then 1 else 0) - m := by
  set w := G.O.symm (Fin.last m)
  have hw : G.O w = Fin.last m := G.O.apply_symm_apply _
  have h : ∀ i j, (if i ≤ j ∧ G.topState i ≤ G.X j then 1 else 0 : ℤ) =
      (if i ≤ j ∧ G.O i < G.X j then 1 else 0) + if i = w then if w ≤ j then 1 else 0 else 0 := by
    intro i j
    have ht : G.topState i = G.O i + 1 := by
      rw [Diagram.topState, Equiv.trans_apply, finRotate_apply]
    rcases eq_or_ne i w with rfl | hi
    · rw [ht, hw, Fin.last_add_one]
      simp [not_lt.2 (Fin.le_last _)]
    · have h1 : G.O i ≠ Fin.last m := fun e => hi (G.O.injective (e.trans hw.symm))
      rw [if_neg hi, add_zero, ht]
      refine if_congr (and_congr Iff.rfl ?_) rfl rfl
      rw [Fin.le_def, Fin.lt_def, Fin.val_add_one, if_neg h1]
      omega
  have htX := pairCount_statePoints_markPoints G.topState G.X univ
  have hOO := pairCount_markPoints_markPoints G.O G.O univ univ
  have hXX := pairCount_markPoints_markPoints G.X G.X univ univ
  have hge : (∑ j : Fin (m + 1), if w ≤ j then 1 else 0 : ℤ) = m + 1 - (w : ℕ) := by
    rw [Finset.sum_boole, Finset.filter_le_eq_Ici, Fin.card_Ici]
    omega
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hge] at htX
  have hA := G.totalAlexander_cast G.topState
  rw [G.sum_alexander, card_component_eq_one G hG] at hA
  rw [← hOO, ← hXX]
  obtain ⟨-, htO⟩ := G.pairCount_topState
  apply Int.cast_injective (α := ℚ)
  have htX' := congrArg (fun z : ℤ => (z : ℚ)) htX
  have htO' := congrArg (fun z : ℤ => (z : ℚ)) htO
  push_cast at hA htX' htO' ⊢
  linarith

section Companion

variable (cp rp : Equiv.Perm (Fin (L + 1))) (H : Diagram (L + 1))
  (hO : ∀ i, H.O (cp i) = rp (i - 1)) (hX : ∀ i, H.X (cp i) = rp i)

include hO hX

/-- **The top state in a labelling by the knot**: twice its Alexander function plus the blown
framing is `1`, plus the number of edges going up, minus the number of edges going left. -/
theorem two_mul_totalAlexander_topState_add_blownFraming (hH : ∀ i j, H.comp i = H.comp j) :
    2 * H.totalAlexander H.topState + blownFraming cp rp =
      1 + (∑ i, if rp (i - 1) < rp i then 1 else 0) -
        ∑ i, if cp i < cp (i - 1) then 1 else 0 := by
  have hne : ∀ i, rp (i - 1) ≠ rp i := fun i e => H.O_ne_X (cp i) (by rw [hO, hX, e])
  set sc : Fin (L + 1) → Fin (L + 1) → ℤ := fun i j =>
    (if cp i < cp j then 1 else 0) - if cp j < cp i then 1 else 0
  set sr : Fin (L + 1) → Fin (L + 1) → ℤ := fun i j =>
    (if rp (i - 1) < rp j then 1 else 0) - if rp j < rp (i - 1) then 1 else 0
  have hsc : ∑ i, ∑ j, sc i j = 0 := by
    simp only [sc, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  have hsr : ∑ i, ∑ j, sr i j = 0 := by
    refine (Equiv.sum_comp (Equiv.subRight (1 : Fin (L + 1))) fun i => ∑ j,
      ((if rp i < rp j then 1 else 0) - if rp j < rp i then (1 : ℤ) else 0)).trans ?_
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  have hpt : ∀ i j, 2 * ((if cp i < cp j ∧ rp (i - 1) < rp j then (1 : ℤ) else 0) -
      if cp j < cp i ∧ rp j < rp (i - 1) then 1 else 0) =
      sc i j + sr i j - (if i - 1 = j then sc i j else 0) - if i = j then sr i j else 0 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · have : i - 1 ≠ i := fun e => hne i (by rw [e])
      simp [sc, this]
    rcases eq_or_ne (i - 1) j with rfl | hij'
    · simp [sr, hij]
    rcases lt_or_gt_of_ne (cp.injective.ne hij) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (rp.injective.ne hij') with h2 | h2 <;>
      simp [sc, sr, hij, hij', h1, h2, h1.asymm, h2.asymm]
  have hP : (∑ i, ∑ j, if cp i < cp j ∧ rp (i - 1) < rp j then (1 : ℤ) else 0) -
      (∑ i, ∑ j, if cp j < cp i ∧ rp j < rp (i - 1) then 1 else 0) =
      (L : ℤ) + 1 - (∑ i, if cp i < cp (i - 1) then 1 else 0) -
        ∑ i, if rp (i - 1) < rp i then 1 else 0 := by
    have h := Finset.sum_congr rfl fun i (_ : i ∈ univ) =>
      Finset.sum_congr rfl fun j (_ : j ∈ univ) => hpt i j
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsc, hsr,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h1 : ∀ i, sc i (i - 1) = 2 * (if cp i < cp (i - 1) then 1 else 0) - 1 := fun i => by
      have : cp i ≠ cp (i - 1) := cp.injective.ne fun e => hne i (by rw [← e])
      rcases lt_or_gt_of_ne this with h | h <;> simp [sc, h, h.asymm]
    have h2 : ∀ i, sr i i = 2 * (if rp (i - 1) < rp i then 1 else 0) - 1 := fun i => by
      rcases lt_or_gt_of_ne (hne i) with h | h <;> simp [sr, h, h.asymm]
    simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    push_cast at h
    linarith
  have hk : blownFraming cp rp =
      (∑ i, ∑ j, if cp i < cp j ∧ rp i < rp j then (1 : ℤ) else 0) -
        (∑ i, ∑ j, if cp j < cp i ∧ rp j < rp (i - 1) then 1 else 0) -
        (∑ i, ∑ j, if cp i < cp j ∧ rp (i - 1) < rp j then 1 else 0) +
        ∑ i, ∑ j, if cp i < cp j ∧ rp (i - 1) < rp (j - 1) then 1 else 0 := by
    show ∑ i, ((∑ j, ((if cp i < cp j ∧ rp i < rp j then (1 : ℤ) else 0) -
      if cp i < cp j ∧ rp i < rp (j - 1) then 1 else 0)) -
      ∑ j, ((if cp i < cp j ∧ rp (i - 1) < rp j then (1 : ℤ) else 0) -
        if cp i < cp j ∧ rp (i - 1) < rp (j - 1) then 1 else 0)) = _
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => if cp j < cp i ∧ rp j < rp (i - 1) then (1 : ℤ) else 0)]
    ring
  have hS : ∀ i j, (if cp i ≤ cp j ∧ rp (i - 1) < rp j then (1 : ℤ) else 0) =
      (if cp i < cp j ∧ rp (i - 1) < rp j then 1 else 0) +
        if i = j then if rp (i - 1) < rp i then 1 else 0 else 0 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, le_iff_lt_or_eq, cp.injective.ne hij]
  have hOs : ∀ F : Fin (L + 1) → Fin (L + 1) → ℤ, ∑ c, F c (H.O c) =
      ∑ i, F (cp i) (rp (i - 1)) := fun F =>
    (Equiv.sum_comp cp fun c => F c (H.O c)).symm.trans (by simp only [hO])
  have hXs : ∀ F : Fin (L + 1) → Fin (L + 1) → ℤ, ∑ c, F c (H.X c) = ∑ i, F (cp i) (rp i) :=
    fun F => (Equiv.sum_comp cp fun c => F c (H.X c)).symm.trans (by simp only [hX])
  rw [H.two_mul_totalAlexander_topState hH,
    hOs fun x y => ∑ j, if x ≤ j ∧ y < H.X j then (1 : ℤ) else 0,
    hOs fun x y => ∑ j, if x < j ∧ y < H.O j then (1 : ℤ) else 0,
    hXs fun x y => ∑ j, if x < j ∧ y < H.X j then (1 : ℤ) else 0]
  simp only [fun x y => hXs fun j z => if x ≤ j ∧ y < z then (1 : ℤ) else 0,
    fun x y => hOs fun j z => if x < j ∧ y < z then (1 : ℤ) else 0,
    fun x y => hXs fun j z => if x < j ∧ y < z then (1 : ℤ) else 0,
    hS, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  linarith

variable (b : Fin n) (G : Diagram (n * L + 1))
  (hGO : ∀ k i, G.O (colAt cp k i) = rowAt rp k (i - 1))
  (hGX : ∀ k i, G.X (colAt cp k i) = if i = 0 then rowAt rp (finRotate n b) 0
    else if i = Fin.last L ∧ k ≠ b then rowAt rp (finRotate n k) 0 else rowAt rp k i)

include hGO hGX

/-- **The top state of a blown grid**: with the strands joined by one step up and the marks of
the first and the last line in the lower left corner, its Alexander function is `n` times that
of the companion minus `n (n - 1) / 2` times the blown framing. -/
theorem two_mul_totalAlexander_topState_blownGrid (hb : (b : ℕ) + 1 = n) (hL : 2 ≤ L)
    (hc0 : cp 0 = 1) (hcL : cp (Fin.last L) = 0) (hrL : rp (Fin.last L) = 0)
    (hr : rp (Fin.last L - 1) < rp 0) (hH : ∀ i j, H.comp i = H.comp j)
    (hG : ∀ i j, G.comp i = G.comp j) :
    2 * G.totalAlexander G.topState = 2 * (n : ℤ) * H.totalAlexander H.topState -
      (n : ℤ) * ((n : ℤ) - 1) * blownFraming cp rp := by
  set ℓ := Fin.last L with hℓ
  have hℓ0 : ℓ ≠ 0 := fun e => by
    have := congrArg Fin.val e
    simp [hℓ] at this
    omega
  have hπ : ∀ k : Fin n, (finRotate n k : ℕ) = if k = b then 0 else (k : ℕ) + 1 := by
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨b, hb.symm⟩
    intro k
    rw [finRotate_apply, Fin.val_add_one]
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> intro e <;>
      simp only [Fin.ext_iff, Fin.val_last] at e ⊢ <;>
      omega
  have hkb : ∀ {k : Fin n}, k ≠ b → k < b := fun {k} hk =>
    Fin.lt_def.2 (by have := k.isLt; have := Fin.val_ne_iff.2 hk; omega)
  have hπ0 : ∀ {k : Fin n}, k ≠ b → finRotate n b < finRotate n k := fun {k} hk => by
    rw [Fin.lt_def, hπ, hπ, if_pos rfl, if_neg hk]
    omega
  have hπlt : ∀ {k k' : Fin n}, k ≠ b → k' ≠ b →
      (finRotate n k < finRotate n k' ↔ k < k') := fun {k k'} h h' => by
    rw [Fin.lt_def, Fin.lt_def, hπ, hπ, if_neg h, if_neg h']
    omega
  have hWz : ∀ k i, i ≠ ℓ → rowAt rp b ℓ < rowAt rp k i := fun k i hi =>
    (blowPos_lt_iff rp ℓ _ _ _ _).2 (Or.inl (by
      rw [hrL, Fin.pos_iff_ne_zero, ← hrL]; exact rp.injective.ne hi))
  have hWl : ∀ k, rowAt rp k ℓ = rowAt rp b ℓ := fun k => (rowAt_eq_iff rp _ _ _ _).2
    ⟨rfl, Or.inl rfl⟩
  have h01 : cp ℓ < cp 0 := by
    rw [hcL, hc0, Fin.lt_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    omega
  have hcp : ∀ i : Fin (L + 1), i ≠ 0 → i ≠ ℓ → cp ℓ < cp i ∧ cp 0 < cp i := fun i h0 h1 => by
    have e0 := Fin.val_ne_iff.2 (cp.injective.ne h0)
    have e1 := Fin.val_ne_iff.2 (cp.injective.ne h1)
    rw [hcL, Fin.val_zero] at e1
    rw [hc0] at e0 ⊢
    rw [hcL, Fin.lt_def, Fin.lt_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at e0
    omega
  have hCz : ∀ k i, i ≠ 0 → i ≠ ℓ → colAt cp b 0 < colAt cp k i := fun k i h0 h1 =>
    (blowPos_lt_iff cp 0 _ _ _ _).2 (Or.inl (hcp i h0 h1).2)
  have hCl : ∀ k, colAt cp k ℓ < colAt cp b 0 := fun k =>
    (blowPos_lt_iff cp 0 _ _ _ _).2 (Or.inl h01)
  have hpred : ∀ {i : Fin (L + 1)}, i ≠ 0 → i - 1 ≠ ℓ := fun {i} hi e => hi (by
    rw [← sub_add_cancel i 1, e, hℓ, Fin.last_add_one])
  have hz1 : (0 : Fin (L + 1)) - 1 = ℓ := by
    ext
    simp [hℓ]
  -- sums over the marks
  set Z : Finset (Fin (L + 1)) := univ.erase 0 with hZ
  set R : Finset (Fin (L + 1)) := Z.erase ℓ with hR
  have hℓZ : ℓ ∈ Z := mem_erase.2 ⟨hℓ0, mem_univ _⟩
  have hmemZ : ∀ {i}, i ∈ Z → i ≠ 0 := fun h => (mem_erase.1 h).1
  have hmemR : ∀ {i}, i ∈ R → i ≠ ℓ ∧ i ≠ 0 := fun h =>
    ⟨(mem_erase.1 h).1, hmemZ (mem_erase.1 h).2⟩
  have hGOs : ∀ F : Fin (n * L + 1) → Fin (n * L + 1) → ℤ, ∑ c, F c (G.O c) =
      F (colAt cp b 0) (rowAt rp b ℓ) +
        ∑ i ∈ Z, ∑ k, F (colAt cp k i) (rowAt rp k (i - 1)) := fun F => by
    rw [sum_colAt cp b fun c => F c (G.O c), Finset.sum_comm]
    simp only [hGO, hz1, hZ]
  have hGXs : ∀ F : Fin (n * L + 1) → Fin (n * L + 1) → ℤ, ∑ c, F c (G.X c) =
      F (colAt cp b 0) (rowAt rp (finRotate n b) 0) +
        (∑ k, F (colAt cp k ℓ) (if k = b then rowAt rp b ℓ else rowAt rp (finRotate n k) 0) +
          ∑ i ∈ R, ∑ k, F (colAt cp k i) (rowAt rp k i)) := fun F => by
    rw [sum_colAt cp b fun c => F c (G.X c), Finset.sum_comm, ← Finset.add_sum_erase _ _ hℓZ, hGX,
      if_pos rfl]
    congr 2
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hGX, if_neg hℓ0]
      by_cases hk : k = b <;> simp [-finRotate_apply, hk, hℓ]
    · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => ?_
      rw [hGX, if_neg (hmemR hi).2, if_neg fun h => (hmemR hi).1 h.1]
  have hHOs : ∀ F : Fin (L + 1) → Fin (L + 1) → ℤ, ∑ c, F c (H.O c) =
      F (cp 0) (rp ℓ) + ∑ i ∈ Z, F (cp i) (rp (i - 1)) := fun F => by
    refine (Equiv.sum_comp cp fun c => F c (H.O c)).symm.trans ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (L + 1)))]
    simp only [hO, hz1, hZ]
  have hHXs : ∀ F : Fin (L + 1) → Fin (L + 1) → ℤ, ∑ c, F c (H.X c) =
      F (cp 0) (rp 0) + (F (cp ℓ) (rp ℓ) + ∑ i ∈ R, F (cp i) (rp i)) := fun F => by
    refine (Equiv.sum_comp cp fun c => F c (H.X c)).symm.trans ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (L + 1))),
      ← Finset.add_sum_erase _ _ hℓZ]
    simp only [hX, hR]
  -- pairs of strands
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (∑ k : Fin n, ∑ k', if k < k' then 1 else 0) = c := ⟨_, rfl⟩
  have hn : (∑ _k : Fin n, (1 : ℤ)) = n := by simp
  have hle : (∑ k : Fin n, ∑ k', if k ≤ k' then (1 : ℤ) else 0) = c + n := by
    rw [← hc, ← hn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (1 : ℤ) = ∑ k', if k = k' then 1 else 0 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rcases lt_trichotomy k k' with h | rfl | h
    · simp [h, h.le, h.ne]
    · simp
    · simp [h.ne', h.asymm, not_le.2 h]
  have h2c : 2 * c + n = (n : ℤ) * n := by
    have h : (∑ k : Fin n, ∑ k', if k ≤ k' then (1 : ℤ) else 0) + c =
        ∑ k : Fin n, ∑ _k' : Fin n, 1 := by
      rw [← hc, Finset.sum_comm (f := fun k k' : Fin n => if k < k' then (1 : ℤ) else 0),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases h : k ≤ k'
      · simp [h, h.not_gt]
      · simp [h, not_le.1 h]
    simp [-Finset.sum_boole] at h
    linarith
  have hnb : (∑ k : Fin n, if k = b then 0 else (1 : ℤ)) = n - 1 := by
    rw [← hn, ← Finset.add_sum_erase _ _ (mem_univ b),
      ← Finset.add_sum_erase _ (fun _ => (1 : ℤ)) (mem_univ b), if_pos rfl,
      Finset.sum_congr rfl fun k hk => if_neg (mem_erase.1 hk).1]
    ring
  have hltb : (∑ k : Fin n, if k < b then (1 : ℤ) else 0) = n - 1 := by
    rw [← hnb]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = b
    · simp [hk]
    · simp [-finRotate_apply, hk, hkb hk]
  have hleb : (∑ k : Fin n, if k ≤ b then (1 : ℤ) else 0) = n := by
    rw [← hn]
    refine Finset.sum_congr rfl fun k _ => if_pos ?_
    exact Fin.le_def.2 (by have := k.isLt; omega)
  -- pairs of lines
  have hSZR : ∀ i ∈ Z, ∀ j ∈ R, (∑ k : Fin n, ∑ k' : Fin n,
      if colAt cp k i ≤ colAt cp k' j ∧ rowAt rp k (i - 1) < rowAt rp k' j then (1 : ℤ) else 0) =
      (n : ℤ) * n * (if cp i < cp j ∧ rp (i - 1) < rp j then 1 else 0) +
        (c + n) * (if i = j then if rp (i - 1) < rp i then 1 else 0 else 0) +
        c * (if i = j + 1 then if cp i < cp j then 1 else 0 else 0) := by
    intro i hi j hj
    rcases eq_or_ne i j with rfl | hij
    · have hne : i - 1 ≠ i := fun e => H.O_ne_X (cp i) (by rw [hO, hX, e])
      have hne' : i ≠ i + 1 := fun e => hne (by conv_lhs => rw [e, add_sub_cancel_right])
      by_cases h : rp (i - 1) < rp i
      · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, le_iff_lt_or_eq, blowPos_lt_iff,
          blowPos_eq_iff, hmemZ hi, hne, hne', h]
        simp only [← le_iff_lt_or_eq, hle]
      · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, blowPos_lt_iff, hne, hne', h]
    rcases eq_or_ne i (j + 1) with rfl | hij'
    · by_cases h : cp (j + 1) < cp j
      · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, le_iff_lt_or_eq, blowPos_lt_iff,
          (hmemR hj).1, hij, h, hc]
      · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, le_iff_lt_or_eq, blowPos_lt_iff,
          blowPos_eq_iff, hij, h]
    have hij'' : i - 1 ≠ j := fun e => hij' (by rw [← e, sub_add_cancel])
    by_cases h : cp i < cp j ∧ rp (i - 1) < rp j
    · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, le_iff_lt_or_eq, blowPos_lt_iff, hij, hij',
        hij'', h]
    · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, le_iff_lt_or_eq, blowPos_lt_iff,
        blowPos_eq_iff, hij, hij', hij'', h]
  have hblock : ∀ (f : Fin (L + 1) → Fin (L + 1)) {i j : Fin (L + 1)}, Function.Injective f →
      i ≠ 0 → f i ≠ ℓ → (∑ k : Fin n, ∑ k' : Fin n,
        if colAt cp k i < colAt cp k' j ∧ rowAt rp k (f i) < rowAt rp k' (f j)
          then (1 : ℤ) else 0) =
      (n : ℤ) * n * (if cp i < cp j ∧ rp (f i) < rp (f j) then 1 else 0) +
        c * (if i = j then 1 else 0) := by
    intro f i j hf hi hfi
    rcases eq_or_ne i j with rfl | hij
    · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, blowPos_lt_iff, hi, hfi, hc]
    · by_cases h : cp i < cp j ∧ rp (f i) < rp (f j)
      · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, blowPos_lt_iff, hij, hf.ne hij, h]
      · simp [-Finset.sum_boole, colAt, rowAt, ← hℓ, blowPos_lt_iff, hij, hf.ne hij, h]
  -- the counts in the companion and in the blown grid
  have hHS : (∑ i, ∑ j, if i ≤ j ∧ H.O i < H.X j then (1 : ℤ) else 0) =
      2 + (R.card : ℤ) + (∑ i ∈ Z, ∑ j ∈ R, if cp i < cp j ∧ rp (i - 1) < rp j then 1 else 0) +
        ∑ j ∈ R, if rp (j - 1) < rp j then 1 else 0 := by
    rw [hHOs fun x y => ∑ j, if x ≤ j ∧ y < H.X j then (1 : ℤ) else 0]
    simp only [fun x y => hHXs fun j z => if x ≤ j ∧ y < z then (1 : ℤ) else 0]
    rw [hrL, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∀ j ∈ R, (if cp 0 ≤ cp j ∧ 0 < rp j then (1 : ℤ) else 0) = 1 := fun j hj =>
      if_pos ⟨(hcp j (hmemR hj).2 (hmemR hj).1).2.le,
        Fin.pos_iff_ne_zero.2 (hrL ▸ rp.injective.ne (hmemR hj).1)⟩
    have h2 : ∀ i ∈ Z, (if cp i ≤ cp 0 ∧ rp (i - 1) < rp 0 then (1 : ℤ) else 0) =
        if i = ℓ then 1 else 0 := fun i hi => by
      by_cases h : i = ℓ
      · rw [if_pos h, h, if_pos ⟨h01.le, hr⟩]
      · rw [if_neg h, if_neg fun h' => (hcp i (hmemZ hi) h).2.not_ge h'.1]
    have h3 : ∀ i ∈ Z, ∀ j ∈ R, (if cp i ≤ cp j ∧ rp (i - 1) < rp j then (1 : ℤ) else 0) =
        (if cp i < cp j ∧ rp (i - 1) < rp j then 1 else 0) +
          if i = j then if rp (j - 1) < rp j then 1 else 0 else 0 := by
      intro i hi j hj
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, le_iff_lt_or_eq, cp.injective.ne hij]
    have hpos : 0 < rp 0 := Fin.pos_iff_ne_zero.2 fun e =>
      hℓ0.symm (rp.injective (e.trans hrL.symm))
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h3 i hi)]
    simp only [not_lt_zero, and_false, if_false, Finset.sum_add_distrib, Finset.sum_const_zero,
      zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      hpos, h01.not_ge, le_refl, and_self, if_true, Finset.sum_ite_eq', hℓZ]
    rw [Finset.sum_comm (s := Z) (t := R)
      (f := fun i j => if i = j then if rp (j - 1) < rp j then (1 : ℤ) else 0 else 0)]
    rw [Finset.sum_congr rfl fun j hj => (Finset.sum_ite_eq' Z j
      fun _ => if rp (j - 1) < rp j then (1 : ℤ) else 0).trans (if_pos (mem_erase.1 hj).2)]
    ring
  have hGS : (∑ i, ∑ j, if i ≤ j ∧ G.O i < G.X j then (1 : ℤ) else 0) =
      1 + n + (n : ℤ) * R.card + c +
        (n : ℤ) * n * (∑ i ∈ Z, ∑ j ∈ R, if cp i < cp j ∧ rp (i - 1) < rp j then 1 else 0) +
        (c + n) * (∑ j ∈ R, if rp (j - 1) < rp j then 1 else 0) +
        c * ∑ j ∈ R, if cp (j + 1) < cp j then 1 else 0 := by
    rw [hGOs fun x y => ∑ j, if x ≤ j ∧ y < G.X j then (1 : ℤ) else 0]
    simp only [fun x y => hGXs fun j z => if x ≤ j ∧ y < z then (1 : ℤ) else 0,
        Finset.sum_add_distrib]
    have h1 : ∀ k, (if colAt cp b 0 ≤ colAt cp k ℓ ∧ rowAt rp b ℓ <
        (if k = b then rowAt rp b ℓ else rowAt rp (finRotate n k) 0) then (1 : ℤ) else 0) = 0 :=
      fun k => if_neg fun h => (hCl k).not_ge h.1
    have h2 : ∀ j ∈ R, (∑ k : Fin n, if colAt cp b 0 ≤ colAt cp k j ∧ rowAt rp b ℓ < rowAt rp k j
        then (1 : ℤ) else 0) = n := fun j hj => by
      rw [← hn]
      exact Finset.sum_congr rfl fun k _ =>
        if_pos ⟨(hCz k j (hmemR hj).2 (hmemR hj).1).le, hWz k j (hmemR hj).1⟩
    have h3 : ∀ i ∈ Z, (∑ k : Fin n, if colAt cp k i ≤ colAt cp b 0 ∧ rowAt rp k (i - 1) <
        rowAt rp (finRotate n b) 0 then (1 : ℤ) else 0) = if i = ℓ then (n : ℤ) else 0 :=
      fun i hi => by
      by_cases h : i = ℓ
      · subst h
        rw [if_pos rfl, ← hn]
        exact Finset.sum_congr rfl fun k _ =>
          if_pos ⟨(hCl k).le, (blowPos_lt_iff rp ℓ _ _ _ _).2 (Or.inl hr)⟩
      · rw [if_neg h]
        exact Finset.sum_eq_zero fun k _ =>
          if_neg fun h' => (hCz k i (hmemZ hi) h).not_ge h'.1
    have h4 : ∀ i ∈ Z, (∑ k : Fin n, ∑ k' : Fin n, if colAt cp k i ≤ colAt cp k' ℓ ∧
        rowAt rp k (i - 1) < (if k' = b then rowAt rp b ℓ else rowAt rp (finRotate n k') 0)
        then (1 : ℤ) else 0) = if i = ℓ then c else 0 := fun i hi => by
      by_cases h : i = ℓ
      · subst h
        rw [if_pos rfl, show c = (∑ k : Fin n, ∑ k', if k ≤ k' then (1 : ℤ) else 0) -
          ∑ k : Fin n, if k ≤ b then (1 : ℤ) else 0 by rw [hle, hleb]; ring,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (if k ≤ b then (1 : ℤ) else 0) =
          ∑ k', if k' = b then (if k ≤ k' then (1 : ℤ) else 0) else 0 by simp,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k' _ => ?_
        by_cases hk : k' = b
        · subst hk
          simp [(hWz k (ℓ - 1) (hpred hℓ0)).not_gt]
        · simp [-finRotate_apply, hk, colAt, rowAt, le_iff_lt_or_eq, blowPos_lt_iff,
            blowPos_eq_iff, hℓ0, hr]
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => if_neg fun hh => ?_
        have h5 : colAt cp k' ℓ < colAt cp k i :=
          (blowPos_lt_iff cp 0 _ _ _ _).2 (Or.inl (hcp i (hmemZ hi) h).1)
        exact h5.not_ge hh.1
    rw [if_pos ⟨le_rfl, hWz _ 0 hℓ0.symm⟩, Finset.sum_congr rfl fun k _ => h1 k,
      Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
      Finset.sum_congr rfl h4,
      Finset.sum_congr rfl fun i hi => Finset.sum_comm (s := (univ : Finset (Fin n))) (t := R),
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (hSZR i hi)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const_zero, Finset.sum_const,
      nsmul_eq_mul, Finset.sum_ite_eq', hℓZ, if_true]
    rw [Finset.sum_comm (s := Z) (t := R)
        (f := fun i j => if i = j then if rp (i - 1) < rp i then (1 : ℤ) else 0 else 0),
      Finset.sum_comm (s := Z) (t := R)
        (f := fun i j => if i = j + 1 then if cp i < cp j then (1 : ℤ) else 0 else 0),
      Finset.sum_congr rfl fun j hj => (Finset.sum_ite_eq' Z j
        fun i => if rp (i - 1) < rp i then (1 : ℤ) else 0).trans (if_pos (mem_erase.1 hj).2),
      Finset.sum_congr rfl fun j hj => (Finset.sum_ite_eq' Z (j + 1)
        fun i => if cp i < cp j then (1 : ℤ) else 0).trans (if_pos (mem_erase.2
          ⟨fun e => (hmemR hj).1 (by rw [← hz1, ← e, add_sub_cancel_right]), mem_univ _⟩))]
    ring
  have hHOO : (∑ i, ∑ j, if i < j ∧ H.O i < H.O j then (1 : ℤ) else 0) =
      (R.card : ℤ) + ∑ i ∈ Z, ∑ j ∈ Z, if cp i < cp j ∧ rp (i - 1) < rp (j - 1) then 1 else 0 := by
    rw [hHOs fun x y => ∑ j, if x < j ∧ y < H.O j then (1 : ℤ) else 0]
    simp only [fun x y => hHOs fun j z => if x < j ∧ y < z then (1 : ℤ) else 0]
    rw [hrL, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Z, if cp 0 < cp j ∧ 0 < rp (j - 1) then (1 : ℤ) else 0) = R.card := by
      rw [← Finset.add_sum_erase _ _ hℓZ, if_neg fun h => h01.asymm h.1, zero_add, ← hR,
        Finset.sum_congr rfl fun j hj => if_pos (by
          exact ⟨(hcp j (hmemR hj).2 (hmemR hj).1).2,
            Fin.pos_iff_ne_zero.2 (hrL ▸ rp.injective.ne (hpred (hmemR hj).2))⟩)]
      simp
    rw [h1]
    simp
  have hGOO : (∑ i, ∑ j, if i < j ∧ G.O i < G.O j then (1 : ℤ) else 0) =
      (n : ℤ) * R.card + c * Z.card + (n : ℤ) * n *
        ∑ i ∈ Z, ∑ j ∈ Z, if cp i < cp j ∧ rp (i - 1) < rp (j - 1) then 1 else 0 := by
    rw [hGOs fun x y => ∑ j, if x < j ∧ y < G.O j then (1 : ℤ) else 0]
    simp only [fun x y => hGOs fun j z => if x < j ∧ y < z then (1 : ℤ) else 0,
        Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Z, ∑ k : Fin n, if colAt cp b 0 < colAt cp k j ∧
        rowAt rp b ℓ < rowAt rp k (j - 1) then (1 : ℤ) else 0) = (n : ℤ) * R.card := by
      rw [← Finset.add_sum_erase _ _ hℓZ,
        Finset.sum_eq_zero (s := (univ : Finset (Fin n))) fun k _ => if_neg fun h =>
          (hCl k).asymm h.1, zero_add, ← hR,
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => if_pos (by
          exact ⟨hCz k j (hmemR hj).2 (hmemR hj).1, hWz k _ (hpred (hmemR hj).2)⟩)]
      simp [mul_comm]
    have h3 : ∀ i ∈ Z, ∀ k, (if colAt cp k i < colAt cp b 0 ∧ rowAt rp k (i - 1) < rowAt rp b ℓ
        then (1 : ℤ) else 0) = 0 := fun i hi k =>
      if_neg fun h => (hWz k (i - 1) (hpred (hmemZ hi))).asymm h.2
    rw [h1,
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => h3 i hi k,
      Finset.sum_congr rfl fun i hi => Finset.sum_comm (s := (univ : Finset (Fin n))) (t := Z),
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ =>
        hblock (fun i => i - 1) (j := j) (fun _ _ e => sub_left_inj.1 e) (hmemZ hi)
          (hpred (hmemZ hi))]
    simp only [lt_irrefl, false_and, if_false, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun i hi => (Finset.sum_ite_eq Z i fun _ => (1 : ℤ)).trans (if_pos hi)]
    simp
    ring
  have hHXX : (∑ i, ∑ j, if i < j ∧ H.X i < H.X j then (1 : ℤ) else 0) =
      1 + (∑ j ∈ R, if rp 0 < rp j then 1 else 0) + R.card +
        ∑ i ∈ R, ∑ j ∈ R, if cp i < cp j ∧ rp i < rp j then 1 else 0 := by
    rw [hHXs fun x y => ∑ j, if x < j ∧ y < H.X j then (1 : ℤ) else 0]
    simp only [fun x y => hHXs fun j z => if x < j ∧ y < z then (1 : ℤ) else 0,
        Finset.sum_add_distrib]
    have h1 : ∀ j ∈ R, (if cp 0 < cp j ∧ rp 0 < rp j then (1 : ℤ) else 0) =
        if rp 0 < rp j then 1 else 0 := fun j hj => by simp [(hcp j (hmemR hj).2 (hmemR hj).1).2]
    have h2 : ∀ j ∈ R, (if cp ℓ < cp j ∧ rp ℓ < rp j then (1 : ℤ) else 0) = 1 := fun j hj =>
      if_pos ⟨(hcp j (hmemR hj).2 (hmemR hj).1).1,
        hrL ▸ Fin.pos_iff_ne_zero.2 (hrL ▸ rp.injective.ne (hmemR hj).1)⟩
    have h3 : ∀ i ∈ R, (if cp i < cp 0 ∧ rp i < rp 0 then (1 : ℤ) else 0) = 0 := fun i hi =>
      if_neg fun h => (hcp i (hmemR hi).2 (hmemR hi).1).2.asymm h.1
    have h4 : ∀ i ∈ R, (if cp i < cp ℓ ∧ rp i < rp ℓ then (1 : ℤ) else 0) = 0 := fun i hi =>
      if_neg fun h => (hcp i (hmemR hi).2 (hmemR hi).1).1.asymm h.1
    have h5 : rp ℓ < rp 0 := by
      rw [hrL, Fin.pos_iff_ne_zero]
      exact fun e => hℓ0.symm (rp.injective (e.trans hrL.symm))
    have h6 : ¬ rp 0 < rp ℓ := by rw [hrL]; exact not_lt_zero
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
      Finset.sum_congr rfl h4]
    simp [h5, h6, h01, h01.asymm]
    ring
  have hGXX : (∑ i, ∑ j, if i < j ∧ G.X i < G.X j then (1 : ℤ) else 0) =
      c - n + 2 + (n : ℤ) * n * (∑ j ∈ R, if rp 0 < rp j then 1 else 0) + (n : ℤ) * R.card +
        c * R.card +
        (n : ℤ) * n * ∑ i ∈ R, ∑ j ∈ R, if cp i < cp j ∧ rp i < rp j then 1 else 0 := by
    rw [hGXs fun x y => ∑ j, if x < j ∧ y < G.X j then (1 : ℤ) else 0]
    simp only [fun x y => hGXs fun j z => if x < j ∧ y < z then (1 : ℤ) else 0,
        Finset.sum_add_distrib]
    have hrow : ∀ (k k' : Fin n), ∀ j ∈ R,
        (rowAt rp k 0 < rowAt rp k' j ↔ rp 0 < rp j) := fun k k' j hj => by
      simp [rowAt, blowPos_lt_iff, (hmemR hj).2.symm]
    have hcol : ∀ (k k' : Fin n), ∀ j ∈ R, colAt cp k ℓ < colAt cp k' j := fun k k' j hj =>
      (blowPos_lt_iff cp 0 _ _ _ _).2 (Or.inl (hcp j (hmemR hj).2 (hmemR hj).1).1)
    have h1 : ∀ k, (if colAt cp b 0 < colAt cp k ℓ ∧ rowAt rp (finRotate n b) 0 <
        (if k = b then rowAt rp b ℓ else rowAt rp (finRotate n k) 0) then (1 : ℤ) else 0) = 0 :=
      fun k => if_neg fun h => (hCl k).asymm h.1
    have h2 : ∀ j ∈ R, (∑ k : Fin n, if colAt cp b 0 < colAt cp k j ∧
        rowAt rp (finRotate n b) 0 < rowAt rp k j then (1 : ℤ) else 0) =
        (n : ℤ) * if rp 0 < rp j then 1 else 0 := fun j hj => by
      rw [← hn, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hCz k j (hmemR hj).2 (hmemR hj).1, hrow _ k j hj]
    have h3 : ∀ k, (if colAt cp k ℓ < colAt cp b 0 ∧
        (if k = b then rowAt rp b ℓ else rowAt rp (finRotate n k) 0) <
          rowAt rp (finRotate n b) 0 then (1 : ℤ) else 0) = if k = b then 1 else 0 := fun k => by
      by_cases hk : k = b
      · rw [if_pos hk, if_pos hk, if_pos ⟨hCl k, hWz _ 0 hℓ0.symm⟩]
      · rw [if_neg hk, if_neg hk, if_neg fun h => ?_]
        exact ((blowPos_lt_iff rp ℓ _ _ _ _).2
          (Or.inr ⟨rfl, hℓ0.symm, hπ0 hk⟩)).asymm h.2
    have h4 : (∑ k : Fin n, ∑ k' : Fin n, if colAt cp k ℓ < colAt cp k' ℓ ∧
        (if k = b then rowAt rp b ℓ else rowAt rp (finRotate n k) 0) <
          (if k' = b then rowAt rp b ℓ else rowAt rp (finRotate n k') 0) then (1 : ℤ) else 0) =
        c - (n - 1) := by
      rw [← hc, ← hltb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (if k < b then (1 : ℤ) else 0) =
        ∑ k', if k' = b then (if k < k' then (1 : ℤ) else 0) else 0 by simp,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases hk' : k' = b
      · subst hk'
        by_cases hk : k = k'
        · simp [hk]
        · simp [-finRotate_apply, hk, (hWz (finRotate n k) 0 hℓ0.symm).not_gt]
      · by_cases hk : k = b
        · subst hk
          simp [hk', colAt, blowPos_lt_iff, hℓ0, (hkb hk').asymm]
        · simp [-finRotate_apply, hk, hk', colAt, rowAt, blowPos_lt_iff, ← hℓ, hℓ0, hℓ0.symm,
            hπlt hk hk']
    have h5 : ∀ j ∈ R, (∑ k : Fin n, ∑ k' : Fin n, if colAt cp k ℓ < colAt cp k' j ∧
        (if k = b then rowAt rp b ℓ else rowAt rp (finRotate n k) 0) < rowAt rp k' j
          then (1 : ℤ) else 0) =
        (n : ℤ) * (((n : ℤ) - 1) * (if rp 0 < rp j then 1 else 0) + 1) := fun j hj => by
      have : ∀ k k' : Fin n, (if colAt cp k ℓ < colAt cp k' j ∧
          (if k = b then rowAt rp b ℓ else rowAt rp (finRotate n k) 0) < rowAt rp k' j
            then (1 : ℤ) else 0) = (if k = b then 0 else 1) * (if rp 0 < rp j then 1 else 0) +
          if k = b then 1 else 0 := fun k k' => by
        by_cases hk : k = b
        · simp [-finRotate_apply, hk, hcol b k' j hj, hWz k' j (hmemR hj).1]
        · simp [-finRotate_apply, hk, hcol k k' j hj, hrow _ k' j hj]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hnb, Finset.sum_ite_eq',
        mem_univ, if_true]
    have h6 : ∀ i ∈ R, ∀ k, (if colAt cp k i < colAt cp b 0 ∧ rowAt rp k i <
        rowAt rp (finRotate n b) 0 then (1 : ℤ) else 0) = 0 := fun i hi k =>
      if_neg fun h => (hCz k i (hmemR hi).2 (hmemR hi).1).asymm h.1
    have h7 : ∀ i ∈ R, ∀ k, (∑ k' : Fin n, if colAt cp k i < colAt cp k' ℓ ∧ rowAt rp k i <
        (if k' = b then rowAt rp b ℓ else rowAt rp (finRotate n k') 0) then (1 : ℤ) else 0) = 0 :=
      fun i hi k => Finset.sum_eq_zero fun k' _ => if_neg fun h => (hcol k' k i hi).asymm h.1
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_congr rfl h2,
      Finset.sum_congr rfl fun k _ => h3 k, h4,
      Finset.sum_comm (s := (univ : Finset (Fin n))) (t := R), Finset.sum_congr rfl h5,
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => h6 i hi k,
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => h7 i hi k,
      Finset.sum_congr rfl fun i hi => Finset.sum_comm (s := (univ : Finset (Fin n))) (t := R),
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ =>
        hblock (fun i => i) (j := j) Function.injective_id (hmemR hi).2 (hmemR hi).1]
    simp only [lt_irrefl, false_and, if_false, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun i hi => (Finset.sum_ite_eq R i fun _ => (1 : ℤ)).trans (if_pos hi)]
    simp
    ring
  have hup : (∑ i, if rp (i - 1) < rp i then (1 : ℤ) else 0) =
      1 + ∑ j ∈ R, if rp (j - 1) < rp j then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (L + 1))), ← Finset.add_sum_erase _ _ hℓZ,
      hz1, hrL, if_pos (Fin.pos_iff_ne_zero.2 fun e => hℓ0.symm (rp.injective (e.trans hrL.symm))),
      if_neg not_lt_zero, zero_add]
  have hleft : (∑ i, if cp i < cp (i - 1) then (1 : ℤ) else 0) =
      ∑ j ∈ R, if cp (j + 1) < cp j then 1 else 0 := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L + 1)))
      (fun i => if cp i < cp (i - 1) then (1 : ℤ) else 0)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have h1 : (1 : Fin (L + 1)) ≠ 0 ∧ (1 : Fin (L + 1)) ≠ ℓ := by
      constructor <;> intro e <;> have h := congrArg Fin.val e <;>
        simp [hℓ, Nat.mod_eq_of_lt (show 1 < L + 1 by omega)] at h
      omega
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (L + 1))), ← Finset.add_sum_erase _ _ hℓZ,
      zero_add, if_neg (hcp 1 h1.1 h1.2).2.asymm, zero_add,
      show ℓ + 1 = 0 by rw [hℓ, Fin.last_add_one], if_neg h01.asymm, zero_add]
  have hcard : (Z.card : ℤ) = L := by
    simp [hZ]
  have hcardR : (R.card : ℤ) = L - 1 := by
    rw [hR, Finset.card_erase_of_mem hℓZ, Nat.cast_sub (Finset.card_pos.2 ⟨ℓ, hℓZ⟩), hcard]
    simp
  have hk := two_mul_totalAlexander_topState_add_blownFraming cp rp H hO hX hH
  have hA := H.two_mul_totalAlexander_topState hH
  have hB := G.two_mul_totalAlexander_topState hG
  rw [hup, hleft] at hk
  rw [hHS, hHOO, hHXX, hcardR] at hA
  rw [hGS, hGOO, hGXX, hcard, hcardR] at hB
  push_cast at hB
  linear_combination hB - (n : ℤ) * n * hA + (n : ℤ) * ((n : ℤ) - 1) * hk +
    (1 - (L : ℤ) + (∑ j ∈ R, if rp (j - 1) < rp j then 1 else 0) +
      ∑ j ∈ R, if cp (j + 1) < cp j then 1 else 0) * h2c

/-- **The levels with a class of a blown grid of framing zero**: they are at least `n` times the
Alexander function of the top state of the companion. -/
theorem mul_totalAlexander_topState_le_of_hasHatCycle (hb : (b : ℕ) + 1 = n) (hL : 2 ≤ L)
    (hc0 : cp 0 = 1) (hcL : cp (Fin.last L) = 0) (hrL : rp (Fin.last L) = 0)
    (hr : rp (Fin.last L - 1) < rp 0) (hk : blownFraming cp rp = 0)
    (hH : ∀ i j, H.comp i = H.comp j) (hG : ∀ i j, G.comp i = G.comp j)
    {i : Fin (n * L + 1)} {a : ℤ} (ha : G.HasHatCycle i a) :
    (n : ℤ) * H.totalAlexander H.topState ≤ a := by
  have h := two_mul_totalAlexander_topState_blownGrid cp rp H hO hX b G hGO hGX hb hL hc0 hcL hrL
    hr hH hG
  obtain ⟨p, hp⟩ : ∃ p, n * L + 1 = p + 2 :=
    ⟨n * L - 1, by have : 0 < n * L := Nat.mul_pos (by omega) (by omega); omega⟩
  have hle : G.totalAlexander G.topState ≤ a := by
    clear h hGO hGX
    revert G i hG ha
    rw [hp]
    exact fun G hG i ha => G.totalAlexander_topState_le_of_hasHatCycle hG ha
  rw [hk, mul_zero, sub_zero] at h
  linarith

end Companion

end Grid
