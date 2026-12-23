import Canon.Lemmas.Braid.BlockSum
import Canon.Published3.Braid.HurwitzAction

/-!
# Hurwitz moves of tuples of group elements

A Hurwitz move of a tuple of elements of a group keeps the product of the entries and every property
of the entries that is invariant under conjugation, and homomorphisms respect it.
-/

namespace Published3

open Quandle

variable {n : ℕ} {G H : Type*} [Group G] [Group H]

/-- The entries after a Hurwitz move: the entry at the place `i` is conjugated. -/
theorem hurwitzMove_left (i : Fin (n - 1)) (x : Fin n → G) :
    hurwitzMove (Conj G) i x ⟨i, by omega⟩ =
      x ⟨i, by omega⟩ * x ⟨i + 1, by omega⟩ * (x ⟨i, by omega⟩)⁻¹ := by
  simp [hurwitzMove]

/-- The entries after a Hurwitz move: the entry at the place `i + 1` is the old one at `i`. -/
theorem hurwitzMove_right (i : Fin (n - 1)) (x : Fin n → G) :
    hurwitzMove (Conj G) i x ⟨i + 1, by omega⟩ = x ⟨i, by omega⟩ := by
  simp [hurwitzMove]

/-- The entries after a Hurwitz move: the others stay. -/
theorem hurwitzMove_of_ne {i : Fin (n - 1)} {j : Fin n} (h₁ : j ≠ ⟨i, by omega⟩)
    (h₂ : j ≠ ⟨i + 1, by omega⟩) (x : Fin n → G) : hurwitzMove (Conj G) i x j = x j := by
  simp [hurwitzMove, Fin.ext_iff.not.1 h₁, Fin.ext_iff.not.1 h₂]

/-- A homomorphism respects Hurwitz moves. -/
theorem map_hurwitzMove (f : G →* H) (i : Fin (n - 1)) (x : Fin n → G) :
    (fun j => f (hurwitzMove (Conj G) i x j)) = hurwitzMove (Conj H) i fun j => f (x j) := by
  funext j
  rcases eq_or_ne j ⟨i, by omega⟩ with rfl | h₁
  · rw [hurwitzMove_left, hurwitzMove_left, map_mul, map_mul, map_inv]
  rcases eq_or_ne j ⟨i + 1, by omega⟩ with rfl | h₂
  · rw [hurwitzMove_right, hurwitzMove_right]
  · rw [hurwitzMove_of_ne h₁ h₂, hurwitzMove_of_ne h₁ h₂]

/-- A Hurwitz move keeps the product of the entries. -/
theorem prod_hurwitzMove (i : Fin (n - 1)) (x : Fin n → G) :
    (List.ofFn (hurwitzMove (Conj G) i x)).prod = (List.ofFn x).prod :=
  Braid.prod_ofFn_eq_of_mul_eq i.val (by omega) x _ (fun _ h₁ h₂ =>
    hurwitzMove_of_ne (Fin.ne_of_val_ne h₁) (Fin.ne_of_val_ne h₂) x) (by
    rw [hurwitzMove_left, hurwitzMove_right, inv_mul_cancel_right])

/-- A Hurwitz move keeps tuples with trivial `k`-th powers. -/
theorem hurwitzMove_pow {k : ℕ} (i : Fin (n - 1)) {x : Fin n → G} (hx : ∀ j, x j ^ k = 1)
    (j : Fin n) : hurwitzMove (Conj G) i x j ^ k = 1 := by
  rcases eq_or_ne j ⟨i, by omega⟩ with rfl | h₁
  · rw [hurwitzMove_left, conj_pow, hx, mul_one, mul_inv_cancel]
  rcases eq_or_ne j ⟨i + 1, by omega⟩ with rfl | h₂
  · rw [hurwitzMove_right, hx]
  · rw [hurwitzMove_of_ne h₁ h₂, hx]

/-- A homomorphism respects inverse Hurwitz moves. -/
theorem map_hurwitzMove_symm (f : G →* H) (i : Fin (n - 1)) (x : Fin n → G) :
    (fun j => f ((hurwitzMove (Conj G) i).symm x j)) =
      (hurwitzMove (Conj H) i).symm fun j => f (x j) := by
  rw [Equiv.eq_symm_apply]
  refine (map_hurwitzMove f i _).symm.trans ?_
  rw [Equiv.apply_symm_apply]

/-- An inverse Hurwitz move keeps the product of the entries. -/
theorem prod_hurwitzMove_symm (i : Fin (n - 1)) (x : Fin n → G) :
    (List.ofFn ((hurwitzMove (Conj G) i).symm x)).prod = (List.ofFn x).prod := by
  refine (prod_hurwitzMove i _).symm.trans ?_
  rw [Equiv.apply_symm_apply]

/-- An inverse Hurwitz move keeps tuples with trivial `k`-th powers. -/
theorem hurwitzMove_symm_pow {k : ℕ} (i : Fin (n - 1)) {x : Fin n → G} (hx : ∀ j, x j ^ k = 1)
    (j : Fin n) : (hurwitzMove (Conj G) i).symm x j ^ k = 1 := by
  have hconj (a b : G) (hb : b ^ k = 1) : (a⁻¹ * b * a) ^ k = 1 := by
    rw [← inv_inv a, inv_inv a⁻¹, conj_pow, hb, mul_one, mul_inv_cancel]
  change (if j.val = i.val then x ⟨i + 1, by omega⟩
    else if j.val = i + 1 then (x ⟨i + 1, by omega⟩)⁻¹ * x ⟨i, by omega⟩ * x ⟨i + 1, by omega⟩
    else x j : G) ^ k = 1
  split_ifs
  exacts [hx _, hconj _ _ (hx _), hx _]

end Published3
