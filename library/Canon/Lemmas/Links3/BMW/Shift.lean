/-
Basic facts on the shift of the Birman–Wenzl–Murakami algebras.
-/
import Canon.Lemmas.BMW.MinusTower
import Canon.Published3.BMW.Shift

/-!
# The shift of the Birman–Wenzl–Murakami algebras

* `Published3.BWMAlgebra.shift_g`, `shift_g_inv`, `shift_e`: the values on the generators.
* `Published3.BWMAlgebra.commute_shift`: elements on disjoint blocks of strands commute.
-/

namespace Published3.BWMAlgebra

open _root_.BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {k l m n N : ℕ}

/-- The index of a crossing is raised by `k`. -/
@[simp]
theorem shift_g (h : k + m ≤ n) (i : Fin (m - 1)) :
    shift lam δ z k h (g lam δ z i : BWMAlgebra R lam δ z m) =
      g lam δ z (n := n) ⟨k + i, by omega⟩ :=
  lift_g _ i

/-- The index of the inverse of a crossing is raised by `k`. -/
@[simp]
theorem shift_g_inv (h : k + m ≤ n) (i : Fin (m - 1)) :
    shift lam δ z k h (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z m)ˣ) : BWMAlgebra R lam δ z m) =
      ((g lam δ z (n := n) ⟨k + i, by omega⟩)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) :=
  lift_g_inv _ i

/-- The index of a cup over a cap is raised by `k`. -/
@[simp]
theorem shift_e (h : k + m ≤ n) (i : Fin (m - 1)) :
    shift lam δ z k h (e lam δ z i) = e lam δ z ⟨k + i, by omega⟩ :=
  lift_e _ i

/-- What commutes with the crossings and the cups over caps of a block of strands commutes with
every element on this block. -/
theorem commute_shift_of_gen (h : k + m ≤ n) {y : BWMAlgebra R lam δ z n}
    (hg : ∀ i : Fin (m - 1),
      Commute (g lam δ z (n := n) ⟨k + i, by omega⟩ : BWMAlgebra R lam δ z n) y)
    (he : ∀ i : Fin (m - 1), Commute (e lam δ z (n := n) ⟨k + i, by omega⟩) y)
    (x : BWMAlgebra R lam δ z m) : Commute (shift lam δ z k h x) y := by
  induction x using BWMAlgebra.induction with
  | halg r => rw [AlgHom.commutes]; exact Algebra.commutes r y
  | hg i => rw [shift_g]; exact hg i
  | hginv i => rw [shift_g_inv]; exact (hg i).units_inv_left
  | he i => rw [shift_e]; exact he i
  | hadd a b ha hb => rw [map_add]; exact ha.add_left hb
  | hmul a b ha hb => rw [map_mul]; exact ha.mul_left hb

/-- Elements on disjoint blocks of strands commute. -/
theorem commute_shift (hk : k + m ≤ N) (hl : l + n ≤ N) (hkl : k + m ≤ l)
    (x : BWMAlgebra R lam δ z m) (y : BWMAlgebra R lam δ z n) :
    Commute (shift lam δ z k hk x) (shift lam δ z l hl y) := by
  have r := relations lam δ z (n := N)
  have hd (i : Fin (m - 1)) (j : Fin (n - 1)) : 2 ≤ Nat.dist (k + i) (l + j) := by
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  have hd' (i : Fin (m - 1)) (j : Fin (n - 1)) : 2 ≤ Nat.dist (l + j) (k + i) := by
    rw [Nat.dist_comm]
    exact hd i j
  refine commute_shift_of_gen lam δ z hk (fun i => ?_) (fun i => ?_) x <;>
    refine (commute_shift_of_gen lam δ z hl (fun j => ?_) (fun j => ?_) y).symm
  · exact r.g_comm_of_dist _ _ (hd' i j)
  · exact (r.g_e_comm _ _ (hd i j)).symm
  · exact r.g_e_comm _ _ (hd' i j)
  · exact r.e_comm_of_dist _ _ (hd' i j)

end Published3.BWMAlgebra
