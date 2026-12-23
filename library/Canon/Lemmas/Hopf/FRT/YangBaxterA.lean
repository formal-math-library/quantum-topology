/-
The quantum Yang–Baxter equation of the standard matrix of type `A`.
-/
import Canon.Lemmas.Hopf.FRT.QuantumEquation
import Mathlib.Tactic.LinearCombination

/-!
# The standard matrix of type `A` solves the quantum Yang–Baxter equation

For `R = q ∑ Eᵢᵢ ⊗ Eᵢᵢ + ∑_{i ≠ j} Eᵢᵢ ⊗ Eⱼⱼ + (q - q⁻¹) ∑_{i > j} Eᵢⱼ ⊗ Eⱼᵢ` a row `(i, j)` has
entries only in the columns `(i, j)` and `(j, i)`, so each side of the equation at `(i, j, c)`
lives on the orderings of `i`, `j`, `c`.
-/

universe u

namespace Bialgebra.FRT

variable {k : Type u} [CommRing k] {n : ℕ} {q : kˣ}

/-- The standard matrix of type `A` solves the quantum Yang–Baxter equation. -/
theorem isQYBE_typeA {R : Matrix (Fin n × Fin n) (Fin n × Fin n) k}
    (hR : ∀ i j a b : Fin n, R (i, j) (a, b) =
      (if a = i ∧ b = j then (if i = j then (q : k) else 1) else 0) +
        (if a = j ∧ b = i then (if j < i then (q : k) - ↑q⁻¹ else 0) else 0)) :
    IsQYBE R := by
  have hq : (q : k) * ↑q⁻¹ = 1 := by simp
  intro i j c m p e
  let w : Fin n → Fin n → k := fun x y => if x = y then (q : k) else 1
  let η : Fin n → Fin n → k := fun x y => if y < x then (q : k) - ↑q⁻¹ else 0
  let δ : Fin n → Fin n → Fin n → k := fun x y z => if m = x ∧ p = y ∧ e = z then 1 else 0
  have h : ∀ (x y : Fin n) (f : Fin n → Fin n → k),
      ∑ a, ∑ b, R (x, y) (a, b) * f a b = w x y * f x y + η x y * f y x := fun x y f => by
    simp [hR, add_mul, ite_mul, ite_and, Finset.sum_add_distrib, Finset.sum_ite_irrel,
      Finset.sum_ite_eq', w, η]
  have key : ∀ x y z : Fin n,
      (if m = x then R (y, z) (p, e) else 0) = w y z * δ x y z + η y z * δ x z y := by
    intro x y z
    simp only [hR, w, η, δ]
    by_cases hm : m = x <;> simp [hm]
  have key' : ∀ x y z : Fin n,
      (if e = z then R (x, y) (m, p) else 0) = w x y * δ x y z + η x y * δ y x z := by
    intro x y z
    simp only [hR, w, η, δ]
    by_cases he : e = z <;> simp [he]
  have l : ∀ a b : Fin n, ∑ d, R (a, c) (m, d) * R (b, d) (p, e) =
      w a c * (if m = a then R (b, c) (p, e) else 0) +
        η a c * (if m = c then R (b, a) (p, e) else 0) := fun a b => by
    simp only [hR a c, add_mul, ite_mul, zero_mul, ite_and, Finset.sum_add_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      w, η, mul_ite, mul_zero]
  have r : ∀ b d : Fin n, ∑ a, R (i, d) (a, e) * R (a, b) (m, p) =
      w i d * (if e = d then R (i, b) (m, p) else 0) +
        η i d * (if e = i then R (d, b) (m, p) else 0) := fun b d => by
    simp only [hR i d, add_mul, ite_mul, zero_mul, and_comm (b := e = _), ite_and,
      Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, w, η, mul_ite, mul_zero]
  have lhs : ∑ a, ∑ b, ∑ d, R (i, j) (a, b) * R (a, c) (m, d) * R (b, d) (p, e) =
      w i j * (w i c * (w j c * δ i j c + η j c * δ i c j) +
          η i c * (w j i * δ c j i + η j i * δ c i j)) +
        η i j * (w j c * (w i c * δ j i c + η i c * δ j c i) +
          η j c * (w i j * δ c i j + η i j * δ c j i)) := by
    simp only [mul_assoc, ← Finset.mul_sum, l, key, h]
  have rhs : ∑ a, ∑ b, ∑ d, R (j, c) (b, d) * R (i, d) (a, e) * R (a, b) (m, p) =
      w j c * (w i c * (w i j * δ i j c + η i j * δ j i c) +
          η i c * (w c j * δ c j i + η c j * δ j c i)) +
        η j c * (w i j * (w i c * δ i c j + η i c * δ c i j) +
          η i j * (w j c * δ j c i + η j c * δ c j i)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    simp only [mul_assoc, ← Finset.mul_sum, r, key', h]
  rw [lhs, rhs]
  have hqδ : ((q : k) - ↑q⁻¹) * δ c j i * ((q : k) * ↑q⁻¹) = ((q : k) - ↑q⁻¹) * δ c j i := by
    rw [hq, mul_one]
  simp only [w, η]
  rcases lt_trichotomy i j with hij | hij | hij <;>
    rcases lt_trichotomy j c with hjc | hjc | hjc <;>
    rcases lt_trichotomy i c with hic | hic | hic <;>
    first
      | omega
      | ((try subst_vars)
         simp [*, LT.lt.ne, LT.lt.ne', LT.lt.not_gt]
         all_goals first
           | ring1
           | linear_combination hqδ
           | linear_combination -hqδ)

end Bialgebra.FRT
