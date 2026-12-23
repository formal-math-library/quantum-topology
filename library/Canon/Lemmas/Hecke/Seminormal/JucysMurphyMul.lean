/-
The multiplicative Jucys–Murphy elements of the Hecke algebra.
-/
import Canon.Lemmas.Hecke.Seminormal.Operators
import Canon.Lemmas.Hecke.Tower

/-!
# Multiplicative Jucys–Murphy elements

The multiplicative Jucys–Murphy element `HeckeAlgebraB.jmMul a b m` of the Hecke algebra on
`m + 1` strands is `T_(m-1) ⋯ T_0 T_0 ⋯ T_(m-1)`: it is `1` for `m = 0`, and the element for
`m + 1` is the one for `m`, carried to one more strand and conjugated by the last generator.
For the relation `(T - t) (T + 1) = 0` it is `t ^ m (1 + (t - 1) L_m)`, where `L_m` is the
additive Jucys–Murphy element `HeckeAlgebraB.ContentRep.jm` (`HeckeAlgebraB.jmMul_eq`).
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- The multiplicative Jucys–Murphy element `T_(m-1) ⋯ T_0 T_0 ⋯ T_(m-1)` of the Hecke algebra on
`m + 1` strands. -/
noncomputable def jmMul (a b : R) : (m : ℕ) → HeckeAlgebraB R a b (m + 1)
  | 0 => 1
  | m + 1 => T a b (n := m + 2) ⟨m, Nat.lt_succ_self m⟩ *
      incl a b (Nat.le_succ (m + 1)) (jmMul a b m) * T a b (n := m + 2) ⟨m, Nat.lt_succ_self m⟩

@[simp]
theorem jmMul_zero (a b : R) : jmMul a b 0 = 1 := rfl

theorem jmMul_succ (a b : R) (m : ℕ) :
    jmMul a b (m + 1) = T a b (n := m + 2) ⟨m, Nat.lt_succ_self m⟩ *
      incl a b (Nat.le_succ (m + 1)) (jmMul a b m) *
        T a b (n := m + 2) ⟨m, Nat.lt_succ_self m⟩ := rfl

namespace ContentRep

/-- The additive Jucys–Murphy elements are compatible with the tower maps. -/
theorem incl_jm (t : Rˣ) (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    incl ((t : R) - 1) (t : R) (Nat.le_succ (m + 1)) (jm t (m + 1) j) = jm t (m + 2) j := by
  induction j with
  | zero => rw [jm_zero, jm_zero, map_zero]
  | succ j ih =>
    have h1 : j < m + 1 - 1 := by omega
    have h2 : j < m + 2 - 1 := by omega
    rw [jm_succ, jm_succ, genN_of_lt _ _ h1, genN_of_lt _ _ h2, map_smul, map_add, map_mul,
      map_mul, ih (by omega), incl_T]
    rfl

end ContentRep

/-- The multiplicative Jucys–Murphy element in terms of the additive one:
`T_(m-1) ⋯ T_0 T_0 ⋯ T_(m-1) = t ^ m (1 + (t - 1) L_m)`. -/
theorem jmMul_eq (t : Rˣ) (m : ℕ) :
    jmMul ((t : R) - 1) (t : R) m =
      (t : R) ^ m • (1 + ((t : R) - 1) • ContentRep.jm t (m + 1) m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : m < m + 2 - 1 := by omega
    have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := by simp
    rw [jmMul_succ, ih, map_smul, map_add, map_one, map_smul, ContentRep.incl_jm t m le_rfl,
      ContentRep.jm_succ, ContentRep.genN_of_lt _ _ h2]
    generalize ContentRep.jm t (m + 2) m = L
    generalize hT : T ((t : R) - 1) (t : R) (n := m + 2) ⟨m, h2⟩ = X
    have hX : X * X = ((t : R) - 1) • X + (t : R) • (1 : HeckeAlgebraB R ((t : R) - 1) t (m + 2)) := by
      rw [← hT, T_mul_self, Algebra.algebraMap_eq_smul_one]
    have e1 : (X * (t : R) ^ m • (1 + ((t : R) - 1) • L)) * X =
        (t : R) ^ m • (X * X) + ((t : R) ^ m * ((t : R) - 1)) • (X * L * X) := by
      simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, smul_add, smul_smul,
        mul_assoc]
    rw [e1, hX]
    simp only [smul_add, smul_smul, pow_succ]
    have e2 : (t : R) ^ m * (t : R) * (((t : R) - 1) * ((t⁻¹ : Rˣ) : R)) =
        (t : R) ^ m * ((t : R) - 1) := by
      linear_combination ((t : R) ^ m * ((t : R) - 1)) * ht
    rw [e2]
    abel

end HeckeAlgebraB
