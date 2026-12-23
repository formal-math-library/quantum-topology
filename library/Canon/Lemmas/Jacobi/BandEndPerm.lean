/-
Permutations of the band ends of a surface made of discs and bands.
-/
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.FinCases

/-!
# Permutations of band ends

A surface made of discs and bands is described by two permutations of the ends of its bands. The
lemmas here are about permutations only: the cycles of a permutation of a sum or of a product,
of a rotation of three points and of the cyclic permutation of a list, and the number of cycles
of a permutation whose cycles are the fibres of a map.

## Main results

* `Equiv.Perm.SameCycle.sumCongr_inl`, `Equiv.Perm.SameCycle.sumCongr_inr`,
  `Equiv.Perm.SameCycle.prodShear`: cycles of the permutations built on sums and products.
* `Equiv.Perm.sameCycle_permCongr`: cycles of a permutation transported along a bijection.
* `Equiv.Perm.sameCycle_finRotate_zpow_units`: a rotation of three points has one cycle.
* `Equiv.Perm.sameCycle_formPerm`: the members of a list without repetition lie in one cycle of
  its cyclic permutation.
* `Equiv.Perm.natCard_quotient_sameCycle`, `Equiv.Perm.natCard_cycles_add_natCard_unmet`,
  `Equiv.Perm.natCard_cycles_add_natCard_unmet_of_pow`: counting the cycles of a permutation.
* `List.formPerm_map_apply`: the cyclic permutation of the image of a list.
-/

namespace Equiv.Perm

variable {α β : Type*}

/-- The powers of a permutation of a sum that acts on each summand. -/
theorem sumCongr_zpow (e : Perm α) (f : Perm β) (n : ℤ) :
    sumCongr e f ^ n = sumCongr (e ^ n) (f ^ n) :=
  (map_zpow (sumCongrHom α β) (e, f) n).symm

/-- Two points of the first summand in one cycle stay in one cycle. -/
theorem SameCycle.sumCongr_inl {e : Perm α} {x y : α} (h : e.SameCycle x y) (f : Perm β) :
    (sumCongr e f).SameCycle (Sum.inl x) (Sum.inl y) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, by rw [sumCongr_zpow]; rfl⟩

/-- Two points of the second summand in one cycle stay in one cycle. -/
theorem SameCycle.sumCongr_inr {f : Perm β} {x y : β} (h : f.SameCycle x y) (e : Perm α) :
    (sumCongr e f).SameCycle (Sum.inr x) (Sum.inr y) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, by rw [sumCongr_zpow]; rfl⟩

/-- The powers of a permutation of a product that acts on each fibre of the first projection. -/
theorem prodShear_refl_zpow (g : α → Perm β) (n : ℤ) :
    (Equiv.prodShear (Equiv.refl α) g : Perm (α × β)) ^ n =
      Equiv.prodShear (Equiv.refl α) fun a => g a ^ n := by
  have h1 : ∀ m : ℕ, (Equiv.prodShear (Equiv.refl α) g : Perm (α × β)) ^ m =
      Equiv.prodShear (Equiv.refl α) fun a => g a ^ m := by
    intro m
    induction m with
    | zero => ext x <;> simp
    | succ m ih => rw [pow_succ, ih]; ext x <;> simp [pow_succ]
  cases n with
  | ofNat m => simpa using h1 m
  | negSucc m =>
    rw [zpow_negSucc, h1]
    ext x <;> simp [zpow_negSucc]

/-- Two points of one fibre that are in one cycle of the permutation of the fibre are in one
cycle. -/
theorem SameCycle.prodShear {g : α → Perm β} {a : α} {x y : β} (h : (g a).SameCycle x y) :
    SameCycle (Equiv.prodShear (Equiv.refl α) g) (a, x) (a, y) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, by rw [prodShear_refl_zpow]; rfl⟩

/-- Transporting a permutation along a bijection carries its cycles to the cycles of the
transported permutation. -/
theorem sameCycle_permCongr (e : α ≃ β) (φ : Perm α) (x y : α) :
    (e.permCongr φ).SameCycle (e x) (e y) ↔ φ.SameCycle x y := by
  have hpow : ∀ n : ℤ, e.permCongr φ ^ n = e.permCongr (φ ^ n) := fun n =>
    (map_zpow e.permCongrHom φ n).symm
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, e.injective ?_⟩
    rw [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hn
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply, hn]

/-- The rotation of three points and its inverse have one cycle. -/
theorem sameCycle_finRotate_zpow_units (u : ℤˣ) (k k' : Fin 3) :
    (finRotate 3 ^ (u : ℤ)).SameCycle k k' := by
  have h : ∀ k k' : Fin 3, ∃ n : Fin 3, (finRotate 3 ^ (n : ℕ)) k = k' := by decide
  have h1 : (finRotate 3).SameCycle k k' := by
    obtain ⟨n, hn⟩ := h k k'
    exact ⟨(n : ℕ), by rw [zpow_natCast]; exact hn⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h1
  · simpa using h1

/-- The members of a list without repetition lie in one cycle of its cyclic permutation. -/
theorem sameCycle_formPerm [DecidableEq α] {l : List α} (hl : l.Nodup) {x y : α} (hx : x ∈ l)
    (hy : y ∈ l) : l.formPerm.SameCycle x y := by
  by_cases hxy : x = y
  · subst hxy; exact SameCycle.refl _ _
  · have h2 : 2 ≤ l.length := by
      match l, hx, hy with
      | [a], hx, hy =>
        rw [List.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      | _ :: _ :: _, _, _ => simp
    exact (List.isCycle_formPerm hl h2).sameCycle
      ((List.formPerm_apply_mem_ne_self_iff l hl x hx).mpr h2)
      ((List.formPerm_apply_mem_ne_self_iff l hl y hy).mpr h2)

/-- The number of cycles, fixed points included, of a permutation whose cycles are the fibres of
a surjective map to `Fin n`. -/
theorem natCard_quotient_sameCycle {n : ℕ} (φ : Perm α) (f : α → Fin n)
    (hf : Function.Surjective f) (h1 : ∀ x, f (φ x) = f x)
    (h2 : ∀ x y, f x = f y → φ.SameCycle x y) :
    Nat.card (Quotient (SameCycle.setoid φ)) = n := by
  have hz : ∀ (k : ℤ) (x : α), f ((φ ^ k) x) = f x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ i ih => intro x; rw [zpow_add_one, mul_apply, ih, h1]
    | pred i ih =>
      intro x
      rw [zpow_sub_one, mul_apply, ih]
      have h := h1 (φ⁻¹ x)
      rw [show φ (φ⁻¹ x) = x from φ.apply_symm_apply x] at h
      exact h.symm
  let g : Quotient (SameCycle.setoid φ) → Fin n :=
    Quotient.lift f fun x y (h : φ.SameCycle x y) => by
      obtain ⟨k, rfl⟩ := h
      exact (hz k x).symm
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ (h : f x = f y)
      exact Quotient.sound (h2 x y h)
    · intro i
      obtain ⟨x, rfl⟩ := hf i
      exact ⟨Quotient.mk _ x, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The number of cycles of a permutation whose cycles are the fibres of a surjective map to
`Fin n`, together with the number of values that a second map with all values does not take,
which is zero. Two points of one fibre are to be joined by one of the first `m` powers. -/
theorem natCard_cycles_add_natCard_unmet {γ : Type*} {n m : ℕ} (φ : Perm α) (d : α → γ)
    (f : α → Fin n) (hf : Function.Surjective f) (h1 : ∀ x, f (φ x) = f x)
    (h2 : ∀ x y, f x = f y → ∃ k : Fin m, (φ ^ (k : ℕ)) x = y) (hd : ∀ c, ∃ x, d x = c) :
    Nat.card (Quotient (SameCycle.setoid φ)) + Nat.card {c : γ // ∀ x, d x ≠ c} = n := by
  have h0 : IsEmpty {c : γ // ∀ x, d x ≠ c} :=
    ⟨fun c => by
      obtain ⟨x, hx⟩ := hd c.1
      exact c.2 x hx⟩
  rw [@Nat.card_of_isEmpty _ h0, add_zero]
  refine natCard_quotient_sameCycle φ f hf h1 fun x y hxy => ?_
  obtain ⟨k, hk⟩ := h2 x y hxy
  exact ⟨((k : ℕ) : ℤ), by rw [zpow_natCast]; exact hk⟩

/-- The same count, with the cycles given by a point `r i` in each fibre and, for every point
`x`, a power `k x` of the permutation that carries the chosen point of its fibre to `x`. -/
theorem natCard_cycles_add_natCard_unmet_of_pow {γ : Type*} {n : ℕ} (φ : Perm α) (d : α → γ)
    (f : α → Fin n) (r : Fin n → α) (k : α → ℕ) (hr : ∀ i, f (r i) = i)
    (h1 : ∀ x, f (φ x) = f x) (h2 : ∀ x, (φ ^ k x) (r (f x)) = x) (hd : ∀ c, ∃ x, d x = c) :
    Nat.card (Quotient (SameCycle.setoid φ)) + Nat.card {c : γ // ∀ x, d x ≠ c} = n := by
  have h0 : IsEmpty {c : γ // ∀ x, d x ≠ c} :=
    ⟨fun c => by
      obtain ⟨x, hx⟩ := hd c.1
      exact c.2 x hx⟩
  rw [@Nat.card_of_isEmpty _ h0, add_zero]
  have hroot : ∀ x, φ.SameCycle (r (f x)) x := fun x =>
    ⟨(k x : ℤ), by rw [zpow_natCast]; exact h2 x⟩
  refine natCard_quotient_sameCycle φ f (fun i => ⟨r i, hr i⟩) h1 fun x y hxy => ?_
  have hy := hroot y
  rw [← hxy] at hy
  exact (hroot x).symm.trans hy

end Equiv.Perm

namespace List

variable {α β : Type*}

/-- The cyclic permutation of the image of a list under an injective map is the image of the
cyclic permutation of the list. -/
theorem formPerm_map_apply [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (l : List α) (x : α) :
    (l.map g).formPerm (g x) = g (l.formPerm x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← List.map_cons, ih, hg.swap_apply]

end List
