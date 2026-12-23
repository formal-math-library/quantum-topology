/-
Placing the algebra of Birman, Wenzl and Murakami on the last strands of a larger one.
-/
import Canon.Lemmas.BMW.MinusTower

/-!
# Shifted generators

* `BWMAlgebra.shift`: the algebra map from `n` strands to `m + n` strands that raises every index
  by `m`, with its values `shift_g`, `shift_e`.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) (m : ℕ) {n : ℕ}

/-- The index of a generator raised by `m`. -/
def shiftIndex (i : Fin (n - 1)) : Fin (m + n - 1) :=
  ⟨m + i, by omega⟩

/-- The generators with raised indices satisfy the relations. -/
theorem relations_shiftIndex :
    Relations lam δ z (fun i : Fin (n - 1) => g lam δ z (shiftIndex m i : Fin (m + n - 1)))
      (fun i : Fin (n - 1) => e lam δ z (shiftIndex m i)) where
  e_mul_e _ := (relations lam δ z).e_mul_e _
  braid _ _ hij := (relations lam δ z).braid _ _ (by simp only [shiftIndex]; omega)
  g_comm _ _ hij := (relations lam δ z).g_comm _ _ (by simp only [shiftIndex]; omega)
  g_e_comm _ _ hij := (relations lam δ z).g_e_comm _ _
    (by simp only [shiftIndex, Nat.dist_add_add_left]; exact hij)
  e_comm _ _ hij := (relations lam δ z).e_comm _ _ (by simp only [shiftIndex]; omega)
  e_e_e _ _ hij := (relations lam δ z).e_e_e _ _
    (by simp only [shiftIndex, Nat.dist_add_add_left]; exact hij)
  g_g_e _ _ hij := (relations lam δ z).g_g_e _ _
    (by simp only [shiftIndex, Nat.dist_add_add_left]; exact hij)
  e_g_g _ _ hij := (relations lam δ z).e_g_g _ _
    (by simp only [shiftIndex, Nat.dist_add_add_left]; exact hij)
  skein _ := (relations lam δ z).skein _
  g_mul_e _ := (relations lam δ z).g_mul_e _
  e_mul_g _ := (relations lam δ z).e_mul_g _
  e_g_e _ _ hij := (relations lam δ z).e_g_e _ _
    (by simp only [shiftIndex, Nat.dist_add_add_left]; exact hij)

/-- The algebra map onto the last `n` of `m + n` strands. -/
def shift : BWMAlgebra R lam δ z n →ₐ[R] BWMAlgebra R lam δ z (m + n) :=
  lift (relations_shiftIndex lam δ z m)

/-- The value of `shift` on a crossing. -/
theorem shift_g (i : Fin (n - 1)) :
    shift lam δ z m (g lam δ z i : BWMAlgebra R lam δ z n) =
      (g lam δ z (shiftIndex m i : Fin (m + n - 1)) : BWMAlgebra R lam δ z (m + n)) :=
  lift_g _ i

/-- The value of `shift` on a cup over a cap. -/
theorem shift_e (i : Fin (n - 1)) :
    shift lam δ z m (e lam δ z i) = e lam δ z (shiftIndex m i : Fin (m + n - 1)) :=
  lift_e _ i

end BWMAlgebra
