/-
Based complexes over F₂[U] given by matrices of monomials.
-/
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basic

/-!
# Small complexes over `F₂[U]`

The free module over `F₂[U]` on `n` generators has the basis `(i, k)`, the generator `i` times
`U ^ k`.  `levelMap t e` is the map given by the matrix `t` times `U ^ e`; these compose as the
matrices multiply, so identities between them are finite computations.
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.LevelModel

variable {n : ℕ}

/-- The map that sends `(i, k)` to the sum of the `t i j • (j, k + e)`. -/
noncomputable def levelMap (t : Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ) :
    Module.End (ZMod 2) (Fin n × ℕ →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p : Fin n × ℕ =>
    ∑ j, Finsupp.single (j, p.2 + e) (t p.1 j)

/-- Multiplication by `U`. -/
noncomputable def shift (n : ℕ) : Module.End (ZMod 2) (Fin n × ℕ →₀ ZMod 2) :=
  levelMap 1 1

theorem levelMap_single (t : Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ) (i : Fin n) (k : ℕ) :
    levelMap t e (Finsupp.single (i, k) 1) = ∑ j, Finsupp.single (j, k + e) (t i j) := by
  simp [levelMap, Finsupp.linearCombination_single]

/-- The maps compose as the matrices multiply. -/
theorem levelMap_mul (t t' : Matrix (Fin n) (Fin n) (ZMod 2)) (e e' : ℕ) :
    levelMap t e * levelMap t' e' = levelMap (t' * t) (e + e') := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨i, k⟩ := p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply, levelMap_single,
    map_sum]
  have h : ∀ j, levelMap t e (Finsupp.single (j, k + e') (t' i j)) =
      ∑ l, Finsupp.single (l, k + (e + e')) (t' i j * t j l) := fun j => by
    rw [show Finsupp.single (j, k + e') (t' i j) =
      t' i j • Finsupp.single (j, k + e') (1 : ZMod 2) by simp, map_smul, levelMap_single,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, add_assoc, add_comm e' e]
  simp only [h, Matrix.mul_apply, Finsupp.single_finsetSum]
  exact Finset.sum_comm

theorem levelMap_add (t t' : Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ) :
    levelMap t e + levelMap t' e = levelMap (t + t') e := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨i, k⟩ := p
  simp [levelMap_single, Finset.sum_add_distrib]

theorem levelMap_zero (e : ℕ) : levelMap (0 : Matrix (Fin n) (Fin n) (ZMod 2)) e = 0 := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨i, k⟩ := p
  simp [levelMap_single]

theorem levelMap_one : levelMap (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 0 = 1 := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨i, k⟩ := p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, levelMap_single, add_zero,
    Module.End.one_apply]
  rw [Finset.sum_eq_single i] <;> simp +contextual [Matrix.one_apply, Ne.symm]

/-- Every such map commutes with `U`. -/
theorem shift_commute (t : Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ) :
    Commute (shift n) (levelMap t e) := by
  rw [Commute, SemiconjBy, shift, levelMap_mul, levelMap_mul, mul_one, one_mul, add_comm]

/-- The functional that sends `(i, k)` to `w i * X ^ k`. -/
noncomputable def functional (w : Fin n → (ZMod 2)[X]) :
    (Fin n × ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] :=
  Finsupp.linearCombination (ZMod 2) fun p : Fin n × ℕ => w p.1 * X ^ p.2

theorem functional_single (w : Fin n → (ZMod 2)[X]) (i : Fin n) (k : ℕ) :
    functional w (Finsupp.single (i, k) 1) = w i * X ^ k := by
  simp [functional, Finsupp.linearCombination_single]

theorem functional_comp_levelMap (w : Fin n → (ZMod 2)[X])
    (t : Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ) :
    functional w ∘ₗ levelMap t e = functional fun i => (∑ j, t i j • w j) * X ^ e := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨i, k⟩ := p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, levelMap_single, map_sum,
    functional_single, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Finsupp.single (j, k + e) (t i j) =
    t i j • Finsupp.single (j, k + e) (1 : ZMod 2) by simp, map_smul, functional_single,
    smul_mul_assoc, smul_mul_assoc, pow_add]
  ring_nf

theorem functional_shift (w : Fin n → (ZMod 2)[X]) (v : Fin n × ℕ →₀ ZMod 2) :
    functional w (shift n v) = X * functional w v := by
  rw [shift, ← LinearMap.comp_apply, functional_comp_levelMap]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single p r =>
    obtain ⟨i, k⟩ := p
    rw [show Finsupp.single (i, k) r = r • Finsupp.single (i, k) (1 : ZMod 2) by simp, map_smul,
      map_smul, functional_single, functional_single, mul_smul_comm]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, one_smul]
      ring
    · intro j _ hj
      rw [Matrix.one_apply_ne hj.symm, zero_smul]
    · simp

theorem functional_zero : functional (0 : Fin n → (ZMod 2)[X]) = 0 := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [functional]

/-- The degree of `(i, k)` when the generator `i` has degree `d i` and `U` degree `-2`. -/
def levelDegree (d : Fin n → ℤ) (p : Fin n × ℕ) : ℤ :=
  d p.1 - 2 * p.2

/-- A map by the matrix `t` times `U ^ e` has degree `c` when each of its non-zero entries has. -/
theorem isHomogeneous_levelMap {d : Fin n → ℤ} {t : Matrix (Fin n) (Fin n) (ZMod 2)} {e : ℕ}
    {c : ℤ} (h : ∀ i j, t i j ≠ 0 → d j - 2 * e = d i + c) (p : Fin n × ℕ) :
    ∀ q ∈ (levelMap t e (Finsupp.single p 1)).support, levelDegree d q = levelDegree d p + c := by
  classical
  obtain ⟨i, k⟩ := p
  intro q hq
  rw [levelMap_single] at hq
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hq)
  have hne : t i j ≠ 0 := by
    rintro h0
    simp [h0] at hj
  rw [Finsupp.support_single _ hne, Finset.mem_singleton] at hj
  subst hj
  have := h i j hne
  simp only [levelDegree]
  push_cast
  omega

end HeegaardFloer.LevelModel
