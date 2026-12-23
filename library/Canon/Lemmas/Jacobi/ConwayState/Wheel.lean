import Canon.Lemmas.Jacobi.ConwayState.WheelBase
import Canon.Lemmas.Jacobi.ConwayState.WheelDelete
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin

/-!
# The state sum of a wheel

The state sum of the Alexander–Conway weight system on the wheel with `2 m` spokes, `m ≥ 1`,
is `-2`.

A state of the wheel with `n` spokes is a choice of `true` or `false` at each of the `n` vertices
of the rim. For even `n` the ribbon graph of a state has one boundary circle exactly when some
vertex is in the state `true` and all such vertices have the same parity. This is shown by
induction on the number of spokes: two neighbouring vertices in the state `false` can be
deleted, two neighbouring vertices in the state `true` cut off a boundary circle, and what
remains are the two alternating states. The states with one boundary circle are therefore the
non-empty sets of even vertices and the non-empty sets of odd vertices, and the signs of each of
the two families add up to `-1`.

## Main results

* `Jacobi.wheelDiagram_forall_sameCycle_iff_isParityState`: the states of a wheel with an even
  number of spokes whose ribbon graph has one boundary circle.
* `Jacobi.conwayState_wheelDiagram`: the state sum of the wheel with `2 m` spokes is `-2`.
-/

namespace Jacobi

/-- A state of a wheel is a parity state if some vertex is in the state `true` and the vertices
in the state `true` all have the same parity. On a wheel with an even number of spokes these
are the states whose ribbon graph has one boundary circle. -/
def IsParityState {n : ℕ} (s : Fin n → Bool) : Prop :=
  (∃ i, s i = true) ∧ ∀ i j, s i = true → s j = true → (i : ℕ) % 2 = (j : ℕ) % 2

/-- On a rim of even length the next vertex has the other parity. -/
private theorem val_finRotate_mod_two {n : ℕ} (hn : n % 2 = 0) (i : Fin n) :
    (finRotate n i : ℕ) % 2 = ((i : ℕ) + 1) % 2 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with h
    · rw [h, Fin.val_last]
      omega
    · rfl

/-- A function on the vertices of a rim that takes the same value at every vertex and at the
next one is constant. -/
private theorem eq_of_comp_finRotate {α : Type*} {n : ℕ} (e : Fin n → α)
    (h : ∀ i, e (finRotate n i) = e i) (i j : Fin n) : e i = e j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have key : ∀ i, e i = e 0 := fun i => by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← Fin.coeSucc_eq_succ, ← finRotate_apply, h, ih]
    rw [key i, key j]

/-- Rotating a state of a wheel with an even number of spokes keeps the parity states. -/
private theorem isParityState_comp_finRotate {n : ℕ} (hn : n % 2 = 0) (s : Fin n → Bool) :
    IsParityState (s ∘ finRotate n) ↔ IsParityState s := by
  refine and_congr ((finRotate n).surjective.exists (p := fun i => s i = true)).symm ?_
  rw [(finRotate n).surjective.forall₂
    (p := fun i j => s i = true → s j = true → (i : ℕ) % 2 = (j : ℕ) % 2)]
  refine forall₂_congr fun i j => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [val_finRotate_mod_two hn, val_finRotate_mod_two hn]
  omega

/-- Adding two vertices in the state `false` at the end keeps the parity states. -/
private theorem isParityState_snoc_snoc {n : ℕ} (s : Fin n → Bool) :
    IsParityState
        (Fin.snoc (Fin.snoc s false : Fin (n + 1) → Bool) false : Fin (n + 2) → Bool) ↔
      IsParityState s := by
  simp [IsParityState, Fin.forall_fin_succ', Fin.exists_fin_succ']

/-- An alternating state of a wheel with an even number of spokes is a parity state. -/
private theorem isParityState_of_alternating {n : ℕ} (hn : n % 2 = 0) (hpos : 0 < n)
    (s : Fin n → Bool) (hs : ∀ i, s (finRotate n i) = !s i) : IsParityState s := by
  constructor
  · cases h : s ⟨0, hpos⟩
    · exact ⟨finRotate n ⟨0, hpos⟩, by rw [hs, h]; rfl⟩
    · exact ⟨_, h⟩
  · intro i j hi hj
    have h := eq_of_comp_finRotate (fun i : Fin n => (s i == decide ((i : ℕ) % 2 = 0)))
      (fun i => by
        rw [hs, val_finRotate_mod_two hn]
        rcases Nat.mod_two_eq_zero_or_one i with h3 | h3
        · rw [h3, show ((i : ℕ) + 1) % 2 = 1 by omega]
          cases s i <;> rfl
        · rw [h3, show ((i : ℕ) + 1) % 2 = 0 by omega]
          cases s i <;> rfl) i j
    simp only [hi, hj] at h
    rcases Nat.mod_two_eq_zero_or_one i with h3 | h3 <;>
      rcases Nat.mod_two_eq_zero_or_one j with h4 | h4 <;> simp [h3, h4] at h ⊢

/-- To show that the states of a wheel with one boundary circle are the parity states, the state
may be rotated. -/
private theorem forall_sameCycle_iff_of_pow {n : ℕ} (hn : n % 2 = 0) (k : ℕ) :
    ∀ s : Fin n → Bool,
      ((∀ x y, ((wheelDiagram n).ribbonFace (s ∘ ⇑(finRotate n ^ k))).SameCycle x y) ↔
        IsParityState (s ∘ ⇑(finRotate n ^ k))) →
      ((∀ x y, ((wheelDiagram n).ribbonFace s).SameCycle x y) ↔ IsParityState s) := by
  induction k with
  | zero => exact fun s h => h
  | succ k ih =>
    intro s h
    rw [pow_succ', Equiv.Perm.coe_mul, ← Function.comp_assoc] at h
    exact ((wheelDiagram_forall_sameCycle_comp_finRotate n s).symm.trans
      (ih (s ∘ finRotate n) h)).trans (isParityState_comp_finRotate hn s)

/-- In a state of the wheel with `2 m` spokes, `m ≥ 1`, the boundary walk of the ribbon graph
has one cycle if and only if some vertex is in the state `true` and the vertices in the state
`true` all have the same parity. -/
theorem wheelDiagram_forall_sameCycle_iff_isParityState (m : ℕ) (hm : 1 ≤ m)
    (s : Fin (2 * m) → Bool) :
    (∀ x y, ((wheelDiagram (2 * m)).ribbonFace s).SameCycle x y) ↔ IsParityState s := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hn : (2 * (m + 1)) % 2 = 0 := by omega
    by_cases hff : ∃ i, s i = false ∧ s (finRotate _ i) = false
    · obtain ⟨i, hi, hi'⟩ := hff
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · have hs : s = fun _ => false := by
          revert i s
          decide
        subst hs
        exact iff_of_false (wheelDiagram_not_forall_sameCycle_false _ (by omega))
          (fun h => by obtain ⟨⟨j, hj⟩, -⟩ := h; simp at hj)
      · change Fin (2 * m + 2) → Bool at s
        change Fin (2 * m + 2) at i
        obtain ⟨k, -, hk⟩ := ((isCycle_finRotate_of_le (n := 2 * m + 2) (by omega)).sameCycle
          (x := ⟨2 * m, by omega⟩) (y := i)
          (by rw [← Equiv.Perm.mem_support, support_finRotate_of_le (by omega)]
              exact Finset.mem_univ _)
          (by rw [← Equiv.Perm.mem_support, support_finRotate_of_le (by omega)]
              exact Finset.mem_univ _)).exists_pow_eq'
        refine forall_sameCycle_iff_of_pow (n := 2 * m + 2) hn k s ?_
        have h2 :
            (s ∘ ⇑(finRotate (2 * m + 2) ^ k)) (Fin.castSucc (Fin.last (2 * m))) = false := by
          rw [Function.comp_apply]
          exact (congrArg s hk).trans hi
        have h1 : (s ∘ ⇑(finRotate (2 * m + 2) ^ k)) (Fin.last (2 * m + 1)) = false := by
          have hl : Fin.last (2 * m + 1) = finRotate (2 * m + 2) ⟨2 * m, by omega⟩ := by
            rw [finRotate_of_lt (by omega)]
            rfl
          rw [Function.comp_apply, hl, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ',
            Equiv.Perm.mul_apply]
          exact (congrArg (fun j => s (finRotate (2 * m + 2) j)) hk).trans hi'
        have h3 : s ∘ ⇑(finRotate (2 * m + 2) ^ k) = Fin.snoc (Fin.snoc
            (fun j : Fin (2 * m) => (s ∘ ⇑(finRotate (2 * m + 2) ^ k)) j.castSucc.castSucc)
            false : Fin (2 * m + 1) → Bool) false := by
          funext j
          induction j using Fin.lastCases with
          | last => rw [Fin.snoc_last, h1]
          | cast j =>
            rw [Fin.snoc_castSucc]
            induction j using Fin.lastCases with
            | last => rw [Fin.snoc_last, h2]
            | cast j => rw [Fin.snoc_castSucc]
        exact (congrArg (fun f : Fin (2 * m + 2) → Bool =>
          (∀ x y, ((wheelDiagram (2 * m + 2)).ribbonFace f).SameCycle x y) ↔
            IsParityState f) h3).mpr
          (((wheelDiagram_forall_sameCycle_snoc_snoc (2 * m) (by omega) _).trans
            (ih hm' _)).trans (isParityState_snoc_snoc _).symm)
    · by_cases htt : ∃ i, s i = true ∧ s (finRotate _ i) = true
      · obtain ⟨i, hi, hi'⟩ := htt
        refine iff_of_false
          (wheelDiagram_not_forall_sameCycle_of_true_true _ (by omega) s i hi hi') ?_
        rintro ⟨-, h⟩
        have h1 := h i _ hi hi'
        rw [val_finRotate_mod_two hn] at h1
        omega
      · have halt : ∀ i, s (finRotate _ i) = !s i := fun i => by
          cases hsi : s i <;> cases hsr : s (finRotate _ i)
          · exact absurd ⟨i, hsi, hsr⟩ hff
          · rfl
          · rfl
          · exact absurd ⟨i, hsi, hsr⟩ htt
        exact iff_of_true (wheelDiagram_forall_sameCycle_of_alternating (m + 1) (by omega) s halt)
          (isParityState_of_alternating hn (by omega) s halt)

/-- The product over the vertices of `1` at a vertex of parity `r` in the state `true`, of `0`
at a vertex of the other parity in the state `true` and of `-1` at a vertex in the state `false`
is the sign of the state if all vertices in the state `true` have parity `r`, and `0`
otherwise. -/
private theorem prod_ite_parity {n : ℕ} (r : ℕ) (s : Fin n → Bool) :
    (∏ v, if s v = true then (if (v : ℕ) % 2 = r then (1 : ℤ) else 0) else -1) =
      if ∀ v, s v = true → (v : ℕ) % 2 = r then ∏ v, (if s v = true then (1 : ℤ) else -1)
      else 0 := by
  split_ifs with h
  · refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : s v = true
    · rw [if_pos hv, if_pos hv, if_pos (h v hv)]
    · rw [if_neg hv, if_neg hv]
  · push Not at h
    obtain ⟨v, hv, hr⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [if_pos hv, if_neg hr])

/-- The sum over all states of these products is `0` as soon as some vertex has parity `r`. -/
private theorem sum_prod_ite_parity {n : ℕ} (r : ℕ) (v₀ : Fin n)
    (hv₀ : (v₀ : ℕ) % 2 = r) :
    ∑ s : Fin n → Bool,
      ∏ v, (if s v = true then (if (v : ℕ) % 2 = r then (1 : ℤ) else 0) else -1) = 0 := by
  rw [← Fintype.prod_sum (fun (v : Fin n) (b : Bool) =>
    if b = true then (if (v : ℕ) % 2 = r then (1 : ℤ) else 0) else -1)]
  exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])

/-- The sign of a parity state, and `0` for the other states, in terms of the states all of
whose vertices in the state `true` are even, or all odd. -/
private theorem ite_isParityState_eq {n : ℕ} (hn : n % 2 = 0) (s : Fin n → Bool)
    [Decidable (IsParityState s)] :
    (if IsParityState s then ∏ v, (if s v = true then (1 : ℤ) else -1) else 0) =
      (∏ v, if s v = true then (if (v : ℕ) % 2 = 0 then (1 : ℤ) else 0) else -1) +
        (∏ v, if s v = true then (if (v : ℕ) % 2 = 1 then (1 : ℤ) else 0) else -1) -
        if s = (fun _ => false) then 2 else 0 := by
  rw [prod_ite_parity, prod_ite_parity]
  by_cases h0 : s = fun _ => false
  · subst h0
    have hP : ¬ IsParityState (fun _ : Fin n => false) := fun h => by
      obtain ⟨⟨j, hj⟩, -⟩ := h
      simp at hj
    have hn' : Even n := Nat.even_iff.mpr hn
    simp [hP, hn'.neg_one_pow]
  · obtain ⟨i₀, hi₀⟩ : ∃ i, s i = true := by
      by_contra h
      push Not at h
      exact h0 (funext fun i => by simpa using h i)
    rw [if_neg h0, sub_zero]
    by_cases he : ∀ v, s v = true → (v : ℕ) % 2 = 0
    · have ho : ¬ ∀ v, s v = true → (v : ℕ) % 2 = 1 := fun ho => by
        have := he i₀ hi₀
        have := ho i₀ hi₀
        omega
      rw [if_pos he, if_neg ho, add_zero,
        if_pos ⟨⟨i₀, hi₀⟩, fun i j hi hj => by rw [he i hi, he j hj]⟩]
    · by_cases ho : ∀ v, s v = true → (v : ℕ) % 2 = 1
      · rw [if_neg he, if_pos ho, zero_add,
          if_pos ⟨⟨i₀, hi₀⟩, fun i j hi hj => by rw [ho i hi, ho j hj]⟩]
      · rw [if_neg he, if_neg ho, add_zero, if_neg]
        rintro ⟨-, h⟩
        rcases Nat.mod_two_eq_zero_or_one i₀ with h2 | h2
        · exact he fun v hv => (h v i₀ hv hi₀).trans h2
        · exact ho fun v hv => (h v i₀ hv hi₀).trans h2

/-- The state sum of the wheel with `2 m` spokes, `m ≥ 1`, is `-2`: the states with one boundary
circle are the non-empty sets of even vertices and the non-empty sets of odd vertices, and the
signs of each family add up to `-1`. -/
theorem conwayState_wheelDiagram (m : ℕ) (hm : 1 ≤ m) :
    (wheelDiagram (2 * m)).conwayState = -2 := by
  classical
  have hn : (2 * m) % 2 = 0 := by omega
  calc (wheelDiagram (2 * m)).conwayState
      = ∑ s : Fin (2 * m) → Bool,
          if IsParityState s then ∏ v, (if s v = true then (1 : ℤ) else -1) else 0 :=
        Finset.sum_congr rfl fun s _ =>
          if_congr (wheelDiagram_forall_sameCycle_iff_isParityState m hm s) rfl rfl
    _ = -2 := by
        simp_rw [ite_isParityState_eq hn]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          sum_prod_ite_parity 0 ⟨0, by omega⟩ rfl, sum_prod_ite_parity 1 ⟨1, by omega⟩ rfl,
          Finset.sum_ite_eq']
        simp

end Jacobi
