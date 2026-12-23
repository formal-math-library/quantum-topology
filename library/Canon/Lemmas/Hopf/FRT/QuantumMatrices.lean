/-
The FRT algebra of the standard R-matrix is the quantum matrix algebra.
-/
import Canon.Hopf.FRT.Algebra
import Canon.Lemmas.Links2.QuantumMatrix.RTT

/-!
# The FRT algebra of the standard R-matrix

* `FRTBialgebra.existsUnique_algHom_iff_isQuantumMatrix`: for
  `R = q ∑ E_ii ⊗ E_ii + ∑_(i ≠ j) E_ii ⊗ E_jj + (q - q⁻¹) ∑_(i < j) E_ij ⊗ E_ji` the homomorphisms
  from `FRTBialgebra R` to an algebra are the quantum matrices with entries in it.
-/

namespace FRTBialgebra

open Bialgebra.FRT Matrix Published2.QuantumMatrix
open scoped Kronecker

variable {k : Type*} [CommRing k] {n : ℕ} (q : kˣ)

/-- The entries of the standard R-matrix. -/
private theorem standard_apply (i j a b : Fin n) :
    ((q : k) • ∑ i, single i i 1 ⊗ₖ single i i 1 +
      ∑ p : Fin n × Fin n with p.1 ≠ p.2, single p.1 p.1 1 ⊗ₖ single p.2 p.2 1 +
      ((q : k) - ↑q⁻¹) • ∑ p : Fin n × Fin n with p.1 < p.2,
        single p.1 p.2 1 ⊗ₖ single p.2 p.1 1 : Matrix (Fin n × Fin n) (Fin n × Fin n) k)
          (i, j) (a, b) =
      (if a = i then if b = j then if i = j then (q : k) else 1 else 0 else 0) +
        if a = j then if b = i then if i < j then (q : k) - ↑q⁻¹ else 0 else 0 else 0 := by
  have h1 : ∑ c, single c c (1 : k) i a * single c c 1 j b =
      if a = i then if b = j then if i = j then 1 else 0 else 0 else 0 := by
    rw [Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc]) (by simp)]
    by_cases ha : a = i <;> by_cases hj : i = j <;> by_cases hb : b = j <;>
      simp_all [single_apply, eq_comm]
  have h2 : ∑ p : Fin n × Fin n with p.1 ≠ p.2,
      single p.1 p.1 (1 : k) i a * single p.2 p.2 1 j b =
      if a = i then if b = j then if i = j then 0 else 1 else 0 else 0 := by
    rw [Finset.sum_filter, Finset.sum_eq_single (i, j)
      (fun p _ hp ↦ by
        by_cases h : p.1 = i
        · have : p.2 ≠ j := fun h' ↦ hp (Prod.ext h h')
          simp [this]
        · simp [h]) (by simp)]
    by_cases ha : a = i <;> by_cases hj : i = j <;> by_cases hb : b = j <;>
      simp_all [single_apply, eq_comm]
  have h3 : ∑ p : Fin n × Fin n with p.1 < p.2,
      single p.1 p.2 (1 : k) i a * single p.2 p.1 1 j b =
      if a = j then if b = i then if i < j then 1 else 0 else 0 else 0 := by
    rw [Finset.sum_filter, Finset.sum_eq_single (i, j)
      (fun p _ hp ↦ by
        by_cases h : p.1 = i
        · have : p.2 ≠ j := fun h' ↦ hp (Prod.ext h h')
          simp [this]
        · simp [h]) (by simp)]
    rcases eq_or_ne a j with rfl | ha <;> rcases eq_or_ne b i with rfl | hb <;> simp [*, Ne.symm]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, h1, h2, h3,
    smul_eq_mul]
  split_ifs <;> simp

variable {q} {B : Type*} [Ring B] [Algebra k B]

/-- **The FRT algebra of the standard R-matrix is the quantum matrix algebra.** Let `R` be the
matrix `q ∑ E_ii ⊗ E_ii + ∑_(i ≠ j) E_ii ⊗ E_jj + (q - q⁻¹) ∑_(i < j) E_ij ⊗ E_ji`. A matrix `X`
over an algebra is a quantum matrix for `q` exactly when one and only one homomorphism from
`FRTBialgebra R` takes the matrix of generators to `X`. -/
theorem existsUnique_algHom_iff_isQuantumMatrix {R : Matrix (Fin n × Fin n) (Fin n × Fin n) k}
    (hR : R = (q : k) • ∑ i, single i i 1 ⊗ₖ single i i 1 +
      ∑ p : Fin n × Fin n with p.1 ≠ p.2, single p.1 p.1 1 ⊗ₖ single p.2 p.2 1 +
      ((q : k) - ↑q⁻¹) • ∑ p : Fin n × Fin n with p.1 < p.2,
        single p.1 p.2 1 ⊗ₖ single p.2 p.1 1) (X : Matrix (Fin n) (Fin n) B) :
    (∃! f : FRTBialgebra R →ₐ[k] B, ∀ i j, f (gen R i j) = X i j) ↔ IsQuantumMatrix q X := by
  have hX : IsRTT R X ↔ IsQuantumMatrix q X := by
    have key (i j m l : Fin n) :
        (∑ a, ∑ b, R (i, j) (a, b) • (X a m * X b l) =
          (if i = j then (q : k) else 1) • (X i m * X j l) +
            (if i < j then (q : k) - ↑q⁻¹ else 0) • (X j m * X i l)) ∧
        (∑ a, ∑ b, R (a, b) (m, l) • (X j b * X i a) =
          (if m = l then (q : k) else 1) • (X j l * X i m) +
            (if l < m then (q : k) - ↑q⁻¹ else 0) • (X j m * X i l)) := by
      simp only [hR, standard_apply, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, and_self]
    simp only [IsRTT, (key _ _ _ _).1, (key _ _ _ _).2]
    have hq {a b : B} (h : a = (q : k) • b) : b = (↑q⁻¹ : k) • a := by
      rw [h, smul_smul, Units.inv_mul, one_smul]
    constructor
    · intro h
      have anti {i j m l : Fin n} (hij : i < j) (hml : m < l) : X i l * X j m = X j m * X i l := by
        simpa [hij.ne, hij, hml.ne', hml] using h i j l m
      refine ⟨fun i m l hml ↦ ?_, fun {i j} m hij ↦ ?_, anti, fun {i j m l} hij hml ↦ ?_⟩
      · simpa [hml.ne, hml.not_gt] using (h i i m l).symm
      · have h' := h i j m m
        simp only [hij.ne, hij, if_true, if_false, lt_irrefl, zero_smul, add_zero, one_smul] at h'
        have h'' : X i m * X j m = (↑q⁻¹ : k) • (X j m * X i m) := by
          linear_combination (norm := module) h'
        rw [h'', smul_smul, Units.mul_inv, one_smul]
      · have h' := h i j m l
        simp only [hij.ne, hij, hml.ne, hml.not_gt, if_true, if_false, zero_smul, add_zero,
          one_smul] at h'
        rw [← h', anti hij hml, add_sub_cancel_left]
    · intro h i j m l
      rcases lt_trichotomy i j with hij | rfl | hij <;>
        rcases lt_trichotomy m l with hml | rfl | hml
      · simp only [hij.ne, hij, hml.ne, hml.not_gt, if_true, if_false, one_smul]
        rw [← h.antidiagonal hij hml, ← h.diagonal hij hml]
        module
      · simp only [hij.ne, hij, lt_irrefl, if_true, if_false, one_smul]
        rw [hq (h.column m hij)]
        module
      · simp only [hij.ne, hij, hml.ne', hml, if_true, if_false, one_smul]
        rw [h.antidiagonal hij hml]
      · simp only [hml.ne, hml.not_gt, lt_irrefl, if_true, if_false, one_smul]
        rw [h.row i hml]
      · simp
      · simp only [hml.ne', hml, lt_irrefl, if_true, if_false, one_smul]
        rw [hq (h.row i hml)]
        module
      · simp only [hij.ne', hij.not_gt, hml.ne, hml.not_gt, if_false, one_smul]
        rw [h.antidiagonal hij hml]
      · simp only [hij.ne', hij.not_gt, lt_irrefl, if_true, if_false, one_smul]
        rw [h.column m hij]
      · simp only [hij.ne', hij.not_gt, hml.ne', hml, if_true, if_false, one_smul]
        rw [← h.diagonal hij hml]
        module
  rw [← hX]
  constructor
  · rintro ⟨f, hf, -⟩ i j m l
    have h := congrArg f (isRTT_gen R i j m l)
    simpa only [map_sum, map_smul, map_mul, hf] using h
  · exact fun h ↦ ⟨lift X h, lift_gen X h, fun f hf ↦ hom_ext fun i j ↦ by rw [hf, lift_gen]⟩

end FRTBialgebra
