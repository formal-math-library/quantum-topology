/-
The modules `V_n` of quantum `sl₂` are self-dual.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Tetrahedron
import Canon.Lemmas.QuantumSl2.Dual

/-!
# The modules `V_n` are self-dual

For every unit `q` of a field the module `V_n` is isomorphic to its dual, by a matrix with entries
on the antidiagonal only.

## Main definitions

* `FurtherTheory.QuantumSixJ.dualIso`
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB Finset

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The entries of the isomorphism of a module `V_n` with its dual. -/
def dualEntry (i j : ℤ) : k :=
  if i + j = n then (-1) ^ j.toNat * ((q ^ (j * (j - 1) - n * j) : kˣ) : k) else 0

/-- The matrix of the isomorphism of a module `V_n` with its dual. -/
def dualMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.of fun i j => dualEntry q n (i : ℕ) (j : ℕ)

variable {n} in
/-- The extension of a family of values of a function on the integers. -/
theorem ext_cast (g : ℤ → k) {i : ℤ} (h : ¬(0 ≤ i ∧ i ≤ n) → g i = 0) :
    ext (fun l : Fin (n + 1) => g (l : ℕ)) i = g i := by
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · obtain ⟨j, rfl⟩ := exists_fin_eq hi
    exact ext_val _ j
  · rw [ext_of_not _ hi, h hi]

/-- The matrix commutes with `F`. -/
theorem dualMatrix_mul_F (i j : Fin (n + 1)) :
    ∑ l : Fin (n + 1), dualMatrix q n i l * (vermaQuotient q n).F l j =
      ∑ l : Fin (n + 1), -(((q ^ ((n : ℤ) - 2 * (l : ℕ)) : kˣ) : k) * (vermaQuotient q n).F l i) *
        dualMatrix q n l j := by
  have h1 := sum_mul_F (q := q) (fun l : Fin (n + 1) => dualEntry q n (i : ℕ) (l : ℕ)) j
  have h2 := sum_mul_F (q := q) (fun l : Fin (n + 1) => -(((q ^ ((n : ℤ) - 2 * (l : ℕ)) : kˣ) : k) *
    dualEntry q n (l : ℕ) (j : ℕ))) i
  rw [ext_cast (fun z => dualEntry q n (i : ℕ) z)] at h1
  · rw [ext_cast (fun z => -(((q ^ ((n : ℤ) - 2 * z) : kˣ) : k) * dualEntry q n z (j : ℕ)))] at h2
    · refine h1.trans (Eq.trans ?_ (h2.symm.trans (Finset.sum_congr rfl fun l _ => ?_)))
      · rw [dualEntry, dualEntry]
        by_cases h : ((i : ℕ) : ℤ) + ((j : ℕ) + 1) = n
        · rw [if_pos h, if_pos (by omega), show (((j : ℕ) : ℤ) + 1).toNat = (j : ℕ) + 1 by omega,
            Int.toNat_natCast, pow_succ, show (((j : ℕ) : ℤ) + 1) * ((j : ℕ) + 1 - 1) -
              n * ((j : ℕ) + 1) = (n - 2 * ((i : ℕ) + 1)) +
                ((j : ℕ) * ((j : ℕ) - 1) - n * (j : ℕ)) by rw [← h]; ring, val_zpow_add]
          ring
        · rw [if_neg h, if_neg (by omega), mul_zero, neg_zero]
      · rw [dualMatrix, Matrix.of_apply]
        ring
    · intro h
      rw [dualEntry, if_neg (by omega), mul_zero, neg_zero]
  · intro h
    rw [dualEntry, if_neg (by omega)]

/-- The matrix commutes with `E`. -/
theorem dualMatrix_mul_E (i j : Fin (n + 1)) :
    ∑ l : Fin (n + 1), dualMatrix q n i l * (vermaQuotient q n).E l j =
      ∑ l : Fin (n + 1),
        -((vermaQuotient q n).E l i * ((q ^ (-((n : ℤ) - 2 * (i : ℕ))) : kˣ) : k)) *
          dualMatrix q n l j := by
  have h1 := sum_mul_E (q := q) (fun l : Fin (n + 1) => dualEntry q n (i : ℕ) (l : ℕ)) j
  have h2 := sum_mul_E (q := q) (fun l : Fin (n + 1) =>
    -(((q ^ (-((n : ℤ) - 2 * (i : ℕ))) : kˣ) : k) * dualEntry q n (l : ℕ) (j : ℕ))) i
  rw [ext_cast (fun z => dualEntry q n (i : ℕ) z)] at h1
  · rw [ext_cast (fun z => -(((q ^ (-((n : ℤ) - 2 * (i : ℕ))) : kˣ) : k) *
      dualEntry q n z (j : ℕ)))] at h2
    · refine h1.trans (Eq.trans ?_ (h2.symm.trans (Finset.sum_congr rfl fun l _ => ?_)))
      · rw [dualEntry, dualEntry]
        by_cases h : ((i : ℕ) : ℤ) + ((j : ℕ) - 1) = n
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, ((j : ℕ) : ℤ) = m + 1 := ⟨(j : ℕ) - 1, by omega⟩
          rw [if_pos h, if_pos (by omega), hm, show ((m : ℤ) + 1 - 1).toNat = m by omega,
            show ((m : ℤ) + 1).toNat = m + 1 by omega, pow_succ,
            show ((m : ℤ) + 1 - 1) * (m + 1 - 1 - 1) - n * (m + 1 - 1) =
              -(n - 2 * (i : ℕ)) + ((m + 1) * (m + 1 - 1) - n * (m + 1)) by
                rw [← h, hm]; ring, val_zpow_add, show ((i : ℕ) : ℤ) = n + 1 - (m + 1) by omega,
            show (n : ℤ) + 1 - (n + 1 - (m + 1)) = m + 1 by ring]
          ring
        · rw [if_neg h, if_neg (by omega), mul_zero, mul_zero, neg_zero, mul_zero]
      · rw [dualMatrix, Matrix.of_apply]
        ring
    · intro h
      rw [dualEntry, if_neg (by omega), mul_zero, neg_zero]
  · intro h
    rw [dualEntry, if_neg (by omega)]

/-- The matrix is a map from the module `V_n` to its dual. -/
theorem dualMatrix_mem :
    dualMatrix q n ∈ homSubmodule (vermaQuotient q n) (vermaQuotient q n).dual := by
  refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_, fun i j h => ?_⟩
  · refine Eq.trans Matrix.mul_apply ((dualMatrix_mul_E q n i j).trans (Eq.symm
      (Eq.trans Matrix.mul_apply (Finset.sum_congr rfl fun l _ => ?_))))
    refine congrArg (· * dualMatrix q n l j) ?_
    change -((vermaQuotient q n).E * (vermaQuotient q n).Kinv) l i = _
    rw [Kinv, Matrix.mul_diagonal]
    rfl
  · refine Eq.trans Matrix.mul_apply ((dualMatrix_mul_F q n i j).trans (Eq.symm
      (Eq.trans Matrix.mul_apply (Finset.sum_congr rfl fun l _ => ?_))))
    refine congrArg (· * dualMatrix q n l j) ?_
    change -((vermaQuotient q n).K * (vermaQuotient q n).F) l i = _
    rw [K, Matrix.diagonal_mul]
    rfl
  · change -((n : ℤ) - 2 * (Fin.val (n := n + 1) i)) = n - 2 * (Fin.val (n := n + 1) j)
    have h1 : ((Fin.val (n := n + 1) i : ℕ) : ℤ) + (Fin.val (n := n + 1) j : ℕ) = n := by
      by_contra h2
      exact h (if_neg h2)
    omega

/-- The inverse matrix of a map of weight modules is a map. -/
theorem inverse_mem {q : kˣ} {X Y : WeightModuleB q} (f : X ⟶ Y) {g : Matrix X.ι Y.ι k}
    (h₁ : f.1 * g = 1) (h₂ : g * f.1 = 1) (hw : ∀ i j, g i j ≠ 0 → X.wt i = Y.wt j) :
    g ∈ homSubmodule Y X := by
  refine ⟨?_, ?_, hw⟩
  · rw [← Matrix.mul_one (g * Y.E), ← h₁, ← Matrix.mul_assoc, Matrix.mul_assoc g, ← hom_mul_E,
      ← Matrix.mul_assoc, h₂, Matrix.one_mul]
  · rw [← Matrix.mul_one (g * Y.F), ← h₁, ← Matrix.mul_assoc, Matrix.mul_assoc g, ← hom_mul_F,
      ← Matrix.mul_assoc, h₂, Matrix.one_mul]

/-- The entries of the inverse isomorphism. -/
def dualInvMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.of fun i j => if (((i : ℕ) : ℤ) + (j : ℕ) = n) then
    (-1) ^ (i : ℕ) * ((q ^ (-(((i : ℕ) : ℤ) * ((i : ℕ) - 1) - n * (i : ℕ))) : kˣ) : k) else 0

/-- The two matrices are inverse. -/
theorem dualMatrix_mul_inv : dualMatrix q n * dualInvMatrix q n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨l, hl⟩ : ∃ l : Fin (n + 1), (n : ℤ) - (j : ℕ) = (l : ℕ) := exists_fin_eq (by omega)
  rw [Finset.sum_eq_single l]
  · rw [dualMatrix, dualInvMatrix, Matrix.of_apply, Matrix.of_apply, if_pos (by omega), dualEntry,
      Int.toNat_natCast]
    have e1 : ((-1 : k) ^ (l : ℕ)) * (-1) ^ (l : ℕ) = 1 := by rw [← mul_pow]; simp
    have e2 := val_zpow_mul_neg q (((l : ℕ) : ℤ) * ((l : ℕ) - 1) - n * (l : ℕ))
    by_cases h : i = j
    · rw [if_pos (by rw [h]; omega), if_pos h]
      linear_combination ((q ^ (((l : ℕ) : ℤ) * ((l : ℕ) - 1) - n * (l : ℕ)) : kˣ) : k) *
        ((q ^ (-(((l : ℕ) : ℤ) * ((l : ℕ) - 1) - n * (l : ℕ))) : kˣ) : k) * e1 + e2
    · rw [if_neg (fun h' => h (Fin.ext (by omega))), if_neg h, zero_mul]
  · intro l' _ h
    rw [dualInvMatrix, Matrix.of_apply, if_neg (fun h' => h (Fin.ext (by omega))), mul_zero]
  · simp

/-- **A module `V_n` is isomorphic to its dual.** -/
def dualIso : vermaQuotient q n ≅ (vermaQuotient q n).dual where
  hom := ⟨dualMatrix q n, dualMatrix_mem q n⟩
  inv := ⟨dualInvMatrix q n, inverse_mem ⟨dualMatrix q n, dualMatrix_mem q n⟩
    (dualMatrix_mul_inv q n) (mul_eq_one_comm.1 (dualMatrix_mul_inv q n)) fun i j h => by
      change (n : ℤ) - 2 * (Fin.val (n := n + 1) i) = -(n - 2 * (Fin.val (n := n + 1) j))
      have h1 : ((Fin.val (n := n + 1) i : ℕ) : ℤ) + (Fin.val (n := n + 1) j : ℕ) = n := by
        by_contra h2
        exact h (if_neg h2)
      omega⟩
  hom_inv_id := hom_ext (mul_eq_one_comm.1 (dualMatrix_mul_inv q n))
  inv_hom_id := hom_ext (dualMatrix_mul_inv q n)

end FurtherTheory.QuantumSixJ
