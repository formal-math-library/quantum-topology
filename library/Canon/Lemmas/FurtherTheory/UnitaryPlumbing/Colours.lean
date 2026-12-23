/-
The colours of U(N) against the weights of a chamber.
-/
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Chamber
import Mathlib.Tactic

/-!
# The colours of U(N)

The product with the invertible colour `1^N ⊗ k` moves the first coordinate of a weight up by
`l = k + N` to the last place.  Every orbit of this move has one weight in the chamber, and one with
`⌊∑ a_i / l⌋ = j` for each `j`.  So there are as many colours as weights of the chamber for odd
level, and twice as many for even level.

## Main results

* `FurtherTheory.UnitaryPlumbing.exists_zpow_flow_mem_chamber`,
  `FurtherTheory.UnitaryPlumbing.eq_zero_of_zpow_flow_mem_chamber`: the orbits of the move.
* `FurtherTheory.UnitaryPlumbing.bijOn_orbitColour`: the colours by the weights of the chamber.
-/

noncomputable section

open Finset
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {n k : ℕ}

/-- The product with the colour `1^N ⊗ k`: the first coordinate moves up by `l` to the last
place. -/
def flow (n : ℕ) (l : ℝ) : Equiv.Perm (Fin (n + 1) → ℝ) :=
  (Equiv.addRight (Pi.single 0 l)).trans
    (Equiv.arrowCongr (finRotate (n + 1)).symm (Equiv.refl ℝ))

/-- The move in coordinates. -/
theorem flow_apply (l : ℝ) (a : Fin (n + 1) → ℝ) :
    flow n l a = Function.update a 0 (a 0 + l) ∘ finRotate (n + 1) := by
  have h : a + Pi.single 0 l = Function.update a 0 (a 0 + l) := by
    funext i
    rcases eq_or_ne i 0 with rfl | h <;> simp [*]
  rw [← h]
  rfl

theorem flow_last (l : ℝ) (a : Fin (n + 1) → ℝ) : flow n l a (Fin.last n) = a 0 + l := by
  rw [flow_apply, Function.comp_apply, finRotate_last, Function.update_self]

theorem flow_castSucc (l : ℝ) (a : Fin (n + 1) → ℝ) (j : Fin n) :
    flow n l a j.castSucc = a j.succ := by
  have hj : (finRotate (n + 1)) j.castSucc = j.succ := by
    ext; simp
  rw [flow_apply, Function.comp_apply, hj, Function.update_of_ne (Fin.succ_ne_zero j)]

/-- The move adds `l` to the sum. -/
theorem sum_flow (l : ℝ) (a : Fin (n + 1) → ℝ) : ∑ i, flow n l a i = ∑ i, a i + l := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [flow_castSucc, flow_last]
  ring

/-- The weights of `U(N)` at `l` of degree `s`, all of them. -/
def weights (N k : ℕ) (s : ℤ) : Set (Fin N → ℝ) :=
  {a | StrictMono a ∧ (∀ i j, a j - a i < ((k + N : ℕ) : ℝ)) ∧
    ∀ i, ∃ n : ℤ, a i = weylVector N i + ((((k : ℤ) + 1) * s : ℤ) : ℝ) / 2 + n}

/-- The move permutes the weights of each degree. -/
theorem flow_mem_iff {s : ℤ} {a : Fin (n + 1) → ℝ} :
    flow n ((k + (n + 1) : ℕ) : ℝ) a ∈ weights (n + 1) k s ↔ a ∈ weights (n + 1) k s := by
  set l : ℝ := ((k + (n + 1) : ℕ) : ℝ) with hl
  have hl0 : 0 < l := Nat.cast_pos.2 (by omega)
  constructor
  · rintro ⟨hmono, hspread, hint⟩
    refine ⟨fun i j hij => ?_, fun i j => ?_, fun i => ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      have hj := flow_castSucc l a j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · have h := hspread j.castSucc (Fin.last n)
        rw [flow_last, hj] at h
        linarith
      · rw [← hj, ← flow_castSucc l a i]
        exact hmono (by simpa using hij)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · rwa [sub_self]
      · have h := hmono (Fin.castSucc_lt_last j)
        rw [flow_last, flow_castSucc] at h
        linarith
      · have h := hspread (Fin.last n) i.castSucc
        have h' := hspread i.castSucc (Fin.last n)
        rw [flow_last, flow_castSucc] at h h'
        linarith
      · simpa [flow_castSucc] using hspread i.castSucc j.castSucc
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · obtain ⟨z, hz⟩ := hint (Fin.last n)
        refine ⟨z - k - 1, ?_⟩
        rw [flow_last, weylVector, Fin.val_last] at hz
        rw [weylVector, Fin.val_zero]
        push_cast at hz hl ⊢
        linarith
      · obtain ⟨z, hz⟩ := hint i.castSucc
        refine ⟨z - 1, ?_⟩
        rw [flow_castSucc, weylVector] at hz
        rw [hz, weylVector]
        push_cast
        simp
        ring
  · rintro ⟨hmono, hspread, hint⟩
    refine ⟨fun i j hij => ?_, fun i j => ?_, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
      refine Fin.lastCases (fun hij => ?_) (fun j hij => ?_) j hij
      · rw [flow_last, flow_castSucc]
        linarith [hspread 0 i.succ]
      · rw [flow_castSucc, flow_castSucc]
        exact hmono (by simpa using hij)
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · rwa [sub_self]
      · rw [flow_last, flow_castSucc]
        linarith [hspread 0 j.succ]
      · rw [flow_last, flow_castSucc]
        linarith [hmono (Fin.succ_pos i)]
      · rw [flow_castSucc, flow_castSucc]
        exact hspread _ _
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · obtain ⟨z, hz⟩ := hint 0
        refine ⟨z + k + 1, ?_⟩
        rw [flow_last, hz, weylVector, weylVector]
        push_cast [hl]
        simp
        ring
      · obtain ⟨z, hz⟩ := hint j.succ
        refine ⟨z + 1, ?_⟩
        rw [flow_castSucc, hz, weylVector, weylVector]
        push_cast
        simp
        ring

/-- The powers of the move permute the weights of each degree. -/
theorem zpow_flow_mem {s : ℤ} {a : Fin (n + 1) → ℝ} (ha : a ∈ weights (n + 1) k s) (z : ℤ) :
    (flow n ((k + (n + 1) : ℕ) : ℝ) ^ z) a ∈ weights (n + 1) k s := by
  induction z with
  | zero => simpa using ha
  | succ z ih =>
    rw [add_comm (z : ℤ), zpow_one_add, Equiv.Perm.mul_apply]
    exact flow_mem_iff.2 ih
  | pred z ih =>
    rw [← flow_mem_iff, ← Equiv.Perm.mul_apply, ← zpow_one_add]
    simpa using ih

/-- The powers of the move add multiples of `l` to the sum. -/
theorem sum_zpow_flow (l : ℝ) (a : Fin (n + 1) → ℝ) (z : ℤ) :
    ∑ i, (flow n l ^ z) a i = ∑ i, a i + z * l := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [add_comm (z : ℤ), zpow_one_add, Equiv.Perm.mul_apply, sum_flow, ih]
    push_cast
    ring
  | pred z ih =>
    have h := sum_flow l ((flow n l ^ (-(z : ℤ) - 1)) a)
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, ih] at h
    push_cast at h ⊢
    linarith

/-- A power of the move permutes the coordinates and adds multiples of `l`. -/
theorem exists_zpow_flow_eq (l : ℝ) (a : Fin (n + 1) → ℝ) (z : ℤ) :
    ∃ (σ : Equiv.Perm (Fin (n + 1))) (m : Fin (n + 1) → ℤ),
      ∀ i, (flow n l ^ z) a i = a (σ i) + m i * l := by
  have key : ∀ (z : ℕ) (a : Fin (n + 1) → ℝ), ∃ (σ : Equiv.Perm (Fin (n + 1)))
      (m : Fin (n + 1) → ℤ), ∀ i, (flow n l ^ (z : ℤ)) a i = a (σ i) + m i * l := fun z => by
    induction z with
    | zero => exact fun a => ⟨1, 0, fun i => by simp⟩
    | succ z ih =>
      intro a
      obtain ⟨σ, m, h⟩ := ih a
      refine ⟨(finRotate (n + 1)).trans σ, fun i => m (finRotate _ i) +
        if finRotate (n + 1) i = 0 then 1 else 0, fun i => ?_⟩
      rw [Nat.cast_succ, add_comm (z : ℤ), zpow_one_add, Equiv.Perm.mul_apply, flow_apply,
        Function.comp_apply, Equiv.trans_apply]
      dsimp only
      by_cases hi : finRotate (n + 1) i = 0
      · rw [if_pos hi, hi, Function.update_self, h]
        push_cast
        ring
      · rw [if_neg hi, Function.update_of_ne hi, h, add_zero]
  rcases le_total 0 z with hz | hz
  · obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    exact key z a
  · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hz)
    obtain ⟨σ, m, h⟩ := key y ((flow n l ^ z) a)
    rw [← hy, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h
    refine ⟨σ.symm, fun i => -m (σ.symm i), fun i => ?_⟩
    rw [h (σ.symm i), Equiv.apply_symm_apply]
    push_cast
    ring

/-- The first coordinate of a weight is at most the mean, and more than the mean less `l`. -/
theorem first_le_mean {s : ℤ} {a : Fin (n + 1) → ℝ} (ha : a ∈ weights (n + 1) k s) :
    ((n : ℝ) + 1) * a 0 ≤ ∑ i, a i ∧
      ∑ i, a i < ((n : ℝ) + 1) * (a 0 + ((k + (n + 1) : ℕ) : ℝ)) := by
  constructor
  · have h := Finset.card_nsmul_le_sum univ a (a 0) fun i _ => ha.1.monotone (Fin.zero_le i)
    simpa using h
  · have h := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := Fin (n + 1)))
      fun i _ => sub_lt_iff_lt_add'.1 (ha.2.1 0 i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] at h
    exact h

/-- The first coordinate grows under the move. -/
theorem first_lt_first_flow {s : ℤ} {a : Fin (n + 1) → ℝ} (ha : a ∈ weights (n + 1) k s) :
    a 0 < flow n ((k + (n + 1) : ℕ) : ℝ) a 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := flow_last ((k + (0 + 1) : ℕ) : ℝ) a
    have h0 : (0 : ℝ) < ((k + (0 + 1) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    rw [show (0 : Fin (0 + 1)) = Fin.last 0 from rfl] at h ⊢
    rw [h]
    linarith
  · have h := flow_castSucc ((k + (n + 1) : ℕ) : ℝ) a ⟨0, hn⟩
    rw [show (⟨0, hn⟩ : Fin n).castSucc = 0 from rfl] at h
    rw [h]
    exact ha.1 (Fin.succ_pos _)

/-- Under the powers of the move the first coordinate is monotone. -/
theorem first_le_first_pow_flow {s : ℤ} {a : Fin (n + 1) → ℝ} (ha : a ∈ weights (n + 1) k s)
    (m : ℕ) : a 0 ≤ (flow n ((k + (n + 1) : ℕ) : ℝ) ^ (m : ℤ)) a 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_
    rw [Nat.cast_succ, add_comm (m : ℤ), zpow_one_add, Equiv.Perm.mul_apply]
    exact (first_lt_first_flow (zpow_flow_mem ha m)).le

/-- The chamber consists of the weights with coordinates in `[0, l)`. -/
theorem mem_chamber_iff {s : ℤ} {a : Fin (n + 1) → ℝ} :
    a ∈ unitaryChamber (n + 1) k (((k : ℤ) + 1) * s) ↔
      a ∈ weights (n + 1) k s ∧ 0 ≤ a 0 ∧ a (Fin.last n) < ((k + (n + 1) : ℕ) : ℝ) := by
  constructor
  · rintro ⟨hmono, ha⟩
    exact ⟨⟨hmono, fun i j => by linarith [(ha i).1, (ha j).2.1], fun i => (ha i).2.2⟩,
      (ha 0).1, (ha _).2.1⟩
  · rintro ⟨⟨hmono, -, hint⟩, h0, h1⟩
    exact ⟨hmono, fun i => ⟨h0.trans (hmono.monotone (Fin.zero_le i)),
      (hmono.monotone (Fin.le_last i)).trans_lt h1, hint i⟩⟩

/-- Every orbit of the move meets the chamber. -/
theorem exists_zpow_flow_mem_chamber {s : ℤ} {a : Fin (n + 1) → ℝ}
    (ha : a ∈ weights (n + 1) k s) : ∃ z : ℤ, (flow n ((k + (n + 1) : ℕ) : ℝ) ^ z) a ∈
      unitaryChamber (n + 1) k (((k : ℤ) + 1) * s) := by
  set l : ℝ := ((k + (n + 1) : ℕ) : ℝ) with hl
  have hl0 : 0 < l := Nat.cast_pos.2 (by omega)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, 0 ≤ (flow n l ^ z) a 0 → b ≤ z := by
    refine ⟨⌊-(∑ i, a i) / l⌋, fun z hz => Int.cast_le.1 ((Int.floor_le _).trans ?_)⟩
    have h := (first_le_mean (zpow_flow_mem ha z)).1
    rw [← hl, sum_zpow_flow] at h
    rw [div_le_iff₀ hl0]
    linarith [mul_nonneg hn.le hz]
  have hinh : ∃ z : ℤ, 0 ≤ (flow n l ^ z) a 0 := by
    refine ⟨⌈((n : ℝ) + 1) - (∑ i, a i) / l⌉, ?_⟩
    set z := ⌈((n : ℝ) + 1) - (∑ i, a i) / l⌉ with hz
    have h := (first_le_mean (zpow_flow_mem ha z)).2
    have h1 : ((n : ℝ) + 1) - (∑ i, a i) / l ≤ z := Int.le_ceil _
    rw [← hl, sum_zpow_flow] at h
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hl0] at h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hn (not_le.1 hneg)
    linarith
  obtain ⟨z, hz, hmin⟩ := Int.exists_least_of_bdd hbdd hinh
  refine ⟨z, mem_chamber_iff.2 ⟨zpow_flow_mem ha z, hz, ?_⟩⟩
  have h : (flow n l ^ (z - 1)) a 0 < 0 := by
    by_contra h
    have := hmin (z - 1) (not_lt.1 h)
    omega
  have h' := flow_last l ((flow n l ^ (z - 1)) a)
  rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at h'
  rw [h']
  linarith

/-- Every orbit of the move meets the chamber once. -/
theorem eq_zero_of_zpow_flow_mem_chamber {s : ℤ} {a : Fin (n + 1) → ℝ}
    (ha : a ∈ unitaryChamber (n + 1) k (((k : ℤ) + 1) * s)) {z : ℤ}
    (hz : (flow n ((k + (n + 1) : ℕ) : ℝ) ^ z) a ∈
      unitaryChamber (n + 1) k (((k : ℤ) + 1) * s)) : z = 0 := by
  have key : ∀ {a : Fin (n + 1) → ℝ} {m : ℕ}, a ∈ unitaryChamber (n + 1) k (((k : ℤ) + 1) * s) →
      (flow n ((k + (n + 1) : ℕ) : ℝ) ^ ((m : ℤ) + 1)) a ∉
        unitaryChamber (n + 1) k (((k : ℤ) + 1) * s) := fun {a m} ha h => by
    obtain ⟨hw, h0, -⟩ := mem_chamber_iff.1 ha
    have h1 := (mem_chamber_iff.1 h).2.2
    rw [add_comm (m : ℤ), zpow_one_add, Equiv.Perm.mul_apply, flow_last] at h1
    linarith [first_le_first_pow_flow hw m]
  rcases lt_trichotomy z 0 with hneg | h | hpos
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -z = m + 1 := ⟨(-z - 1).toNat, by omega⟩
    refine absurd ?_ (key (m := m) hz)
    rwa [← hm, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  · exact h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m + 1 := ⟨(z - 1).toNat, by omega⟩
    exact absurd hz (key ha)

/-- The number of colours in an orbit of the move. -/
def orbitCard (k : ℕ) : ℕ := if Even k then 2 else 1

/-- The colours are the weights with `⌊∑ a_i / l⌋` below the order of the colour `1^N ⊗ k`. -/
theorem mem_unitaryColours {N k : ℕ} {s : ℤ} {a : Fin N → ℝ} : a ∈ unitaryColours N k s ↔
    a ∈ weights N k s ∧ ∃ j : Fin (orbitCard k), ⌊(∑ i, a i) / ((k + N : ℕ) : ℝ)⌋ = (j : ℕ) := by
  have h : ∀ m : ℤ, (∃ j : Fin (orbitCard k), m = (j : ℕ)) ↔ m = 0 ∨ Even k ∧ m = 1 := fun m => by
    rcases em (Even k) with hk | hk
    · rw [orbitCard, if_pos hk]
      simp [Fin.exists_fin_two, hk]
    · rw [orbitCard, if_neg hk]
      simp [hk]
  rw [h]
  exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩

/-- The colour number `j` in the orbit of a weight. -/
def orbitColour (n k : ℕ) (a : Fin (n + 1) → ℝ) (j : ℤ) : Fin (n + 1) → ℝ :=
  (flow n ((k + (n + 1) : ℕ) : ℝ) ^ (j - ⌊(∑ i, a i) / ((k + (n + 1) : ℕ) : ℝ)⌋)) a

theorem floor_zpow_flow (a : Fin (n + 1) → ℝ) (z : ℤ) :
    ⌊(∑ i, (flow n ((k + (n + 1) : ℕ) : ℝ) ^ z) a i) / ((k + (n + 1) : ℕ) : ℝ)⌋ =
      ⌊(∑ i, a i) / ((k + (n + 1) : ℕ) : ℝ)⌋ + z := by
  have hl : ((k + (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [sum_zpow_flow, add_div, mul_div_assoc, div_self hl, mul_one, Int.floor_add_intCast]

/-- The place of a colour in its orbit. -/
theorem floor_orbitColour (a : Fin (n + 1) → ℝ) (j : ℤ) :
    ⌊(∑ i, orbitColour n k a j i) / ((k + (n + 1) : ℕ) : ℝ)⌋ = j := by
  rw [orbitColour, floor_zpow_flow, add_sub_cancel]

/-- **The colours by orbits**: the weights of a chamber and the colours in their orbits. -/
theorem bijOn_orbitColour (s : ℤ) : Set.BijOn
    (fun x : (Fin (n + 1) → ℝ) × Fin (orbitCard k) => orbitColour n k x.1 (x.2 : ℕ))
    (unitaryChamber (n + 1) k (((k : ℤ) + 1) * s) ×ˢ Set.univ) (unitaryColours (n + 1) k s) := by
  refine ⟨fun x hx => mem_unitaryColours.2 ⟨zpow_flow_mem (mem_chamber_iff.1 hx.1).1 _, x.2,
    floor_orbitColour _ _⟩, fun x hx y hy hxy => ?_, fun b hb => ?_⟩
  · have hj := congrArg (fun a => ⌊(∑ i, a i) / ((k + (n + 1) : ℕ) : ℝ)⌋) hxy
    simp only [floor_orbitColour, Nat.cast_inj] at hj
    simp only [orbitColour] at hxy
    have h := congrArg (flow n ((k + (n + 1) : ℕ) : ℝ) ^
      (-((x.2 : ℕ) - ⌊(∑ i, x.1 i) / ((k + (n + 1) : ℕ) : ℝ)⌋ : ℤ))) hxy
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, neg_add_cancel,
      zpow_zero, Equiv.Perm.one_apply] at h
    have hz := eq_zero_of_zpow_flow_mem_chamber hy.1 (h ▸ hx.1)
    rw [hz, zpow_zero, Equiv.Perm.one_apply] at h
    exact Prod.ext h (Fin.ext hj)
  · obtain ⟨hw, j, hj⟩ := mem_unitaryColours.1 hb
    obtain ⟨z, hz⟩ := exists_zpow_flow_mem_chamber hw
    refine ⟨(_, j), ⟨hz, Set.mem_univ _⟩, ?_⟩
    simp only [orbitColour]
    rw [floor_zpow_flow, hj, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel_left,
      neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

/-- There are finitely many colours. -/
theorem finite_unitaryColours (s : ℤ) : (unitaryColours (n + 1) k s).Finite := by
  rw [← (bijOn_orbitColour s).image_eq]
  refine Set.Finite.image _ (Set.Finite.prod ?_ Set.finite_univ)
  rw [unitaryChamber_eq_image]
  exact (Set.toFinite _).image _

/-- Only the parity of `(k + 1) s` counts. -/
theorem unitaryColours_congr {N k : ℕ} {s t : ℤ}
    (h : ((k : ℤ) + 1) * s ≡ ((k : ℤ) + 1) * t [ZMOD 2]) :
    unitaryColours N k s = unitaryColours N k t := by
  have key : ∀ {s t : ℤ}, ((k : ℤ) + 1) * s ≡ ((k : ℤ) + 1) * t [ZMOD 2] →
      unitaryColours N k s ⊆ unitaryColours N k t := fun {s t} h a ha => by
    obtain ⟨z, hz⟩ := h.dvd
    refine ⟨ha.1, ha.2.1, fun i => ?_, ha.2.2.2⟩
    obtain ⟨m, hm⟩ := ha.2.2.1 i
    have hz' := congrArg (fun x : ℤ => (x : ℝ)) hz
    refine ⟨m - z, ?_⟩
    push_cast at hm hz' ⊢
    linarith
  exact (key h).antisymm (key h.symm)

/-- For even level the degrees are told apart. -/
theorem disjoint_unitaryColours (hk : Even k) :
    Disjoint (unitaryColours (n + 1) k 0) (unitaryColours (n + 1) k 1) := by
  refine Set.disjoint_left.2 fun a h0 h1 => ?_
  obtain ⟨x, hx⟩ := h0.2.2.1 0
  obtain ⟨y, hy⟩ := h1.2.2.1 0
  obtain ⟨t, rfl⟩ := hk
  rw [hx] at hy
  push_cast at hy
  have h : 2 * (x - y - t) = 1 := by
    have : (2 * (x - y - t) : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

end FurtherTheory.UnitaryPlumbing

end
