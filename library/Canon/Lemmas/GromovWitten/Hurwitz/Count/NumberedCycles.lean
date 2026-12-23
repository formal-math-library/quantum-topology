/-
Permutations with numbered cycles of given lengths.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Rotation

/-!
# Permutations with numbered cycles

A permutation of `d` points with numbered cycles of the lengths `w i`, and a point on each of its
cycles, are a numbering of the points.  So there are `d! / ∏ w i` permutations with numbered cycles.

## Main definitions

* `GromovWitten.numberedCycles`: the permutations with numbered cycles of given lengths.

## Main results

* `GromovWitten.card_numberedCycles_mul`: their number.
-/

open Equiv Finset Function
open scoped Nat

noncomputable section

namespace GromovWitten

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

open Classical in
/-- The permutations whose cycles are numbered and have the lengths `w i`. -/
def numberedCycles (α : Type*) [Fintype α] [DecidableEq α] (w : Fin n → ℕ) :
    Finset (Perm α × (α → Fin n)) :=
  {x | (∀ y z, x.2 y = x.2 z ↔ x.1.SameCycle y z) ∧ ∀ i, #{y | x.2 y = i} = w i}

theorem mem_numberedCycles {w : Fin n → ℕ} {x : Perm α × (α → Fin n)} :
    x ∈ numberedCycles α w ↔
      (∀ y z, x.2 y = x.2 z ↔ x.1.SameCycle y z) ∧ ∀ i, #{y | x.2 y = i} = w i := by
  rw [numberedCycles, mem_filter, and_iff_right (mem_univ x)]

/-- The next number on a cycle. -/
theorem finRotate_of_succ_lt {m k : ℕ} (h : k + 1 < m) :
    finRotate m ⟨k, (Nat.lt_succ_self k).trans h⟩ = ⟨k + 1, h⟩ := by
  obtain _ | m := m
  · omega
  · exact finRotate_of_lt (Nat.lt_of_succ_lt_succ h)

/-- The first number on a cycle follows the last one. -/
theorem finRotate_of_succ_eq {m k : ℕ} (h : k + 1 = m) :
    finRotate m ⟨k, (Nat.lt_succ_self k).trans_eq h⟩ = ⟨0, (Nat.succ_pos k).trans_eq h⟩ := by
  subst h
  exact finRotate_last'

/-- The rotation goes through a cycle. -/
theorem rotation_pow_apply {w : Fin n → ℕ} (i : Fin n) :
    ∀ {k : ℕ} (hk : k < w i), (rotation w ^ k) ⟨i, ⟨0, k.zero_le.trans_lt hk⟩⟩ = ⟨i, ⟨k, hk⟩⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [pow_succ', Perm.mul_apply, rotation_pow_apply i ((Nat.lt_succ_self k).trans hk)]
    exact congrArg (Sigma.mk i) (finRotate_of_succ_lt hk)

/-- **The number of permutations with numbered cycles** of given lengths. -/
theorem card_numberedCycles_mul {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = Fintype.card α) :
    #(numberedCycles α w) * ∏ i, w i = (Fintype.card α)! := by
  classical
  -- with a point on each cycle
  let Q : Finset (Σ _ : Perm α × (α → Fin n), Fin n → α) :=
    (numberedCycles α w).sigma fun x => Fintype.piFinset fun i => {y | x.2 y = i}
  have hQ : Q.card = #(numberedCycles α w) * ∏ i, w i := by
    rw [card_sigma, sum_congr rfl fun x hx => (Fintype.card_piFinset _).trans
      (prod_congr rfl fun i _ => (mem_numberedCycles.1 hx).2 i), sum_const, smul_eq_mul]
  have hcard : Fintype.card (Σ i, Fin (w i)) = Fintype.card α := by
    simp [hs]
  have hE (E : (Σ i, Fin (w i)) ≃ α) (x : Σ i, Fin (w i)) :
      E x = (E.permCongr (rotation w) ^ (x.2 : ℕ)) (E ⟨x.1, ⟨0, hw x.1⟩⟩) := by
    have h : E.permCongr (rotation w) ^ (x.2 : ℕ) = E.permCongr (rotation w ^ (x.2 : ℕ)) :=
      (map_pow E.permCongrHom _ _).symm
    rw [h, permCongr_apply, symm_apply_apply, rotation_pow_apply]
  rw [← hQ, ← hcard, ← Fintype.card_equiv (Fintype.equivOfCardEq hcard), ← card_univ]
  refine (card_bij (fun E _ => ⟨(E.permCongr (rotation w), fun y => (E.symm y).1),
    fun i => E ⟨i, ⟨0, hw i⟩⟩⟩) (fun E _ => ?_) (fun E _ E' _ h => ?_) fun x hx => ?_).symm
  · refine mem_sigma.2 ⟨mem_numberedCycles.2 ⟨fun y z => ?_, fun i => ?_⟩,
      Fintype.mem_piFinset.2 fun i => by simp⟩
    · rw [← sameCycle_rotation_iff]
      refine exists_congr fun k => ?_
      have h : E.permCongr (rotation w) ^ k = E.permCongr (rotation w ^ k) :=
        (map_zpow E.permCongrHom _ _).symm
      rw [h, permCongr_apply, ← E.eq_symm_apply]
    · exact (card_equiv E.symm (by simp)).trans (card_filter_fst_eq w i)
  · obtain ⟨h1, h3⟩ := Sigma.mk.inj_iff.1 h
    have h1 : E.permCongr (rotation w) = E'.permCongr (rotation w) := congrArg Prod.fst h1
    have h3 : ∀ i, E ⟨i, ⟨0, hw i⟩⟩ = E' ⟨i, ⟨0, hw i⟩⟩ := congrFun (eq_of_heq h3)
    refine Equiv.ext fun x => ?_
    rw [hE, hE E', h1, h3]
  · obtain ⟨⟨σ, c⟩, s⟩ := x
    obtain ⟨h, hs'⟩ := mem_sigma.1 hx
    obtain ⟨h1, h2⟩ : (∀ y z, c y = c z ↔ σ.SameCycle y z) ∧ ∀ i, #{y | c y = i} = w i :=
      mem_numberedCycles.1 h
    have hs' : ∀ i, c (s i) = i := fun i => by simpa using Fintype.mem_piFinset.1 hs' i
    have hp : ∀ i, minimalPeriod σ (s i) = w i := fun i => by
      rw [minimalPeriod_eq_card h1, hs', ← h2 i]
    let f : (Σ i, Fin (w i)) → α := fun x => (σ ^ (x.2 : ℕ)) (s x.1)
    have hf : Bijective f := by
      refine (Fintype.bijective_iff_injective_and_card f).2 ⟨?_, hcard⟩
      rintro ⟨i, a⟩ ⟨j, b⟩ (hxy : (σ ^ (a : ℕ)) (s i) = (σ ^ (b : ℕ)) (s j))
      have hc : ∀ (k : ℕ) z, c ((σ ^ k) z) = c z := fun k z =>
        (h1 _ _).2 (Perm.sameCycle_pow_left.2 (.refl _ _))
      obtain rfl : i = j := by rw [← hs' i, ← hs' j, ← hc a, hxy, hc]
      rw [← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow] at hxy
      exact congrArg (Sigma.mk i) (Fin.ext (iterate_injOn_Iio_minimalPeriod
        ((hp i).symm ▸ a.2) ((hp i).symm ▸ b.2) hxy))
    have hr : ∀ x, f (rotation w x) = σ (f x) := by
      rintro ⟨i, k, hk⟩
      have h : σ (f ⟨i, k, hk⟩) = (σ ^ (k + 1)) (s i) := by rw [pow_succ', Perm.mul_apply]
      rw [h]
      obtain h | h := Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk)
      · exact congrArg (fun a : Fin (w i) => (σ ^ (a : ℕ)) (s i)) (finRotate_of_succ_lt h)
      · refine (congrArg (fun a : Fin (w i) => (σ ^ (a : ℕ)) (s i)) (finRotate_of_succ_eq h)).trans
          (Eq.symm ?_)
        rw [← Perm.iterate_eq_pow, show k + 1 = minimalPeriod σ (s i) from h.trans (hp i).symm,
          iterate_minimalPeriod]
        rfl
    refine ⟨.ofBijective f hf, mem_univ _, Sigma.ext (Prod.ext (Perm.ext fun y => ?_)
      (funext fun y => ?_)) (heq_of_eq rfl)⟩
    · obtain ⟨x, rfl⟩ := hf.2 y
      exact (congrArg (f ∘ rotation w) (ofBijective_symm_apply_apply f hf x)).trans (hr x)
    · obtain ⟨⟨i, a⟩, rfl⟩ := hf.2 y
      refine (congrArg Sigma.fst (ofBijective_symm_apply_apply f hf ⟨i, a⟩)).trans ?_
      exact ((h1 _ _).2 (Perm.sameCycle_pow_left.2 (.refl _ _))).trans (hs' i) |>.symm

end GromovWitten
