/-
Types of 2-forms and self-duality for an orthogonal complex structure on a 4-dimensional space.
-/
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.PositiveStructure

/-!
# Types and self-duality of 2-forms in dimension four

For a metric `G` and a positive orthogonal complex structure `J` on `ℝ⁴` the self-dual 2-forms are
the sums of a multiple of the Kähler form `Jᵀ G` and of a form of type `(2, 0) + (0, 2)`.  These are
the identities between matrices that compare `∂̄ + ∂̄*` with the operator `-d* + 2 d⁺`.

## Main results

* `GaugeAnalysis.FourComplex.IsAdapted.add_hodge`: twice the self-dual part of a 2-form.
* `GaugeAnalysis.FourComplex.IsAdapted.hodge_eq_self`: the sums of the two kinds are self-dual.
* `GaugeAnalysis.FourComplex.valueSnd_antiTwo`: the complex structure on forms of type `(0, 2)`.
-/

open Matrix

noncomputable section

namespace GaugeAnalysis.FourComplex

variable {G J P β : Matrix (Fin 4) (Fin 4) ℝ}

/-- Twice the self-dual part of a 2-form is the sum of its parts of type `(2, 0)` and `(0, 2)`,
doubled, and of a multiple of the Kähler form. -/
theorem IsAdapted.add_hodge (h : IsAdapted G J P) (hβ : βᵀ = -β) :
    β + hodge G β = β - Jᵀ * β * J - (2 * valueFst G J β) • (Jᵀ * G) := by
  have hu : IsUnit P.det := h.pos.ne'.isUnit
  have hu' : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  have h1 : Pᵀ * Jᵀ = stdJᵀ * Pᵀ := by
    rw [← Matrix.transpose_mul, h.standard, Matrix.transpose_mul]
  have h2 : Pᵀ * (Jᵀ * β * J) * P = stdJᵀ * (Pᵀ * β * P) * stdJ := by
    calc Pᵀ * (Jᵀ * β * J) * P = (Pᵀ * Jᵀ) * β * (J * P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h.standard]; simp only [Matrix.mul_assoc]
  have h3 : Pᵀ * (Jᵀ * G) * P = stdJᵀ := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ,
      h.orthonormal, Matrix.mul_one]
  have hγ : (Pᵀ * β * P)ᵀ = -(Pᵀ * β * P) := by
    simp [Matrix.transpose_mul, hβ, Matrix.mul_assoc]
  have key : Pᵀ * (β + hodge G β) * P =
      Pᵀ * (β - Jᵀ * β * J - (2 * valueFst G J β) • (Jᵀ * G)) * P := by
    rw [Matrix.mul_add, Matrix.add_mul, h.transpose_hodge, hodge_one _ hγ, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h2, Matrix.mul_smul, Matrix.smul_mul, h3,
      h.valueFst_eq]
    have a : ∀ k l, (Pᵀ * β * P) l k = -(Pᵀ * β * P) k l := fun k l => congrFun (congrFun hγ k) l
    generalize Pᵀ * β * P = γ at a
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [valueFst, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, stdJ] <;>
      linarith [a 0 0, a 1 1, a 2 2, a 3 3, a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3]
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul_cancel_left _ _ hu']
    using congrArg (fun X => Pᵀ⁻¹ * X * P⁻¹) key

/-- The Kähler form with raised indices is antisymmetric. -/
theorem IsAdapted.mul_inv_gram (h : IsAdapted G J P) : J * G⁻¹ = -(G⁻¹ * Jᵀ) := by
  have hs : stdJᵀ = -stdJ := by
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [stdJ]
  rw [h.inv_gram, ← Matrix.mul_assoc, h.standard, Matrix.mul_assoc P Pᵀ, ← Matrix.transpose_mul,
    h.standard, Matrix.transpose_mul, hs]
  simp [Matrix.mul_assoc]

/-- The contraction of the Kähler form with itself. -/
theorem IsAdapted.valueFst_kaehler (h : IsAdapted G J P) : valueFst G J (Jᵀ * G) = -1 := by
  simpa [valueSnd] using valueFst_value h 1 (β := 0) (by simp)

/-- The contraction of `N - Nᵀ` with the Kähler form. -/
theorem two_mul_valueFst (hG : (G⁻¹)ᵀ = G⁻¹) (hK : J * G⁻¹ = -(G⁻¹ * Jᵀ))
    (N : Matrix (Fin 4) (Fin 4) ℝ) : 2 * valueFst G J (N - Nᵀ) = -(G⁻¹ * (N * J)ᵀ).trace := by
  have h1 : (G⁻¹ * N * J).trace = -(G⁻¹ * Jᵀ * N).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hK, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : (G⁻¹ * Nᵀ * J).trace = (G⁻¹ * Jᵀ * N).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h3 : (G⁻¹ * (N * J)ᵀ).trace = -(G⁻¹ * Jᵀ * N).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG]
    rw [Matrix.trace_mul_comm, ← h1, Matrix.mul_assoc]
  rw [valueFst, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, h1, h2, h3]
  ring

/-- The part of type `(0, 2)` of the form with real part `N - Nᵀ` and imaginary part
`N J - (N J)ᵀ`. -/
theorem antiTwo_sub_transpose (hJ : J * J = -1) (N : Matrix (Fin 4) (Fin 4) ℝ) :
    (N - Nᵀ) - Jᵀ * (N * J - (N * J)ᵀ) - (N * J - (N * J)ᵀ) * J - Jᵀ * (N - Nᵀ) * J =
      (2 : ℝ) • ((N - Nᵀ) - Jᵀ * (N - Nᵀ) * J) := by
  have hJ' : Jᵀ * Jᵀ = -1 := by rw [← Matrix.transpose_mul, hJ]; simp
  have h1 : Jᵀ * (Jᵀ * Nᵀ) = -Nᵀ := by rw [← Matrix.mul_assoc, hJ']; simp
  have h2 : N * J * J = -N := by rw [Matrix.mul_assoc, hJ]; simp
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, h1, h2, Matrix.mul_assoc]
  module

/-- Forms of type `(0, 2)` are orthogonal to the Kähler form. -/
theorem valueFst_antiTwo (hK : J * G⁻¹ = -(G⁻¹ * Jᵀ)) (hJ : J * J = -1)
    (β γ : Matrix (Fin 4) (Fin 4) ℝ) :
    valueFst G J (β - Jᵀ * γ - γ * J - Jᵀ * β * J) = 0 := by
  have hK' : G⁻¹ * Jᵀ = -(J * G⁻¹) := by rw [hK, neg_neg]
  have h1 : (G⁻¹ * (Jᵀ * β * J) * J).trace = (G⁻¹ * β * J).trace := by
    have h : G⁻¹ * (Jᵀ * β * J) * J = G⁻¹ * Jᵀ * β * (J * J) := by simp only [Matrix.mul_assoc]
    rw [h, hJ, hK']
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 : (G⁻¹ * (Jᵀ * γ) * J).trace = -(G⁻¹ * (γ * J) * J).trace := by
    have h : G⁻¹ * (Jᵀ * γ) * J = G⁻¹ * Jᵀ * (γ * J) := by simp only [Matrix.mul_assoc]
    rw [h, hK', Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [valueFst, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, h1, h2]
  ring

/-- The complex structure on forms of type `(0, 2)`. -/
theorem valueSnd_antiTwo (ho : Jᵀ * G * J = G) (hJ : J * J = -1) (β γ : Matrix (Fin 4) (Fin 4) ℝ)
    (h k : ℝ) :
    valueSnd G J h ((2 : ℝ)⁻¹ • (β - Jᵀ * γ - γ * J - Jᵀ * β * J) - k • (Jᵀ * G)) =
      (2 : ℝ)⁻¹ • (-γ - Jᵀ * β - β * J + Jᵀ * γ * J) + h • (Jᵀ * G) := by
  have hJ' : Jᵀ * Jᵀ = -1 := by rw [← Matrix.transpose_mul, hJ]; simp
  have h1 : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, Jᵀ * (Jᵀ * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, hJ']; simp
  have h2 : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, X * (J * J) = -X := fun X => by rw [hJ]; simp
  have h3 : Jᵀ * (G * J) = G := by rw [← Matrix.mul_assoc, ho]
  simp only [valueSnd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, h1, h2, h3, Matrix.mul_neg]
  module

/-- The Hodge star is linear. -/
theorem isLinearMap_hodge (G : Matrix (Fin 4) (Fin 4) ℝ) : IsLinearMap ℝ (hodge G) where
  map_add X Y := by
    ext μ ν
    simp only [hodge, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul r X := by
    ext μ ν
    simp only [hodge, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ r,
      ← Finset.mul_sum]

/-- Combinations of the Kähler form and of forms `Jᵀ R + R J` are self-dual. -/
theorem IsAdapted.hodge_eq_self (h : IsAdapted G J P) (hG : Gᵀ = G) (ho : Jᵀ * G * J = G)
    (hJ : J * J = -1) {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rᵀ = -R) (a b : ℝ) :
    (a • (Jᵀ * G) - b • (Jᵀ * R + R * J))ᵀ = -(a • (Jᵀ * G) - b • (Jᵀ * R + R * J)) ∧
    hodge G (a • (Jᵀ * G) - b • (Jᵀ * R + R * J)) = a • (Jᵀ * G) - b • (Jᵀ * R + R * J) := by
  have hJ' : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, Jᵀ * (Jᵀ * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hJ]; simp
  have hJ'' : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, X * (J * J) = -X := fun X => by rw [hJ]; simp
  have hGJ : G * J = -(Jᵀ * G) := by
    rw [← neg_eq_iff_eq_neg, ← hJ' (G * J), ← Matrix.mul_assoc Jᵀ G, ho]
  have hanti : (a • (Jᵀ * G) - b • (Jᵀ * R + R * J))ᵀ =
      -(a • (Jᵀ * G) - b • (Jᵀ * R + R * J)) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_add, Matrix.transpose_transpose, hG, hR, hGJ, Matrix.mul_neg, Matrix.neg_mul]
    module
  refine ⟨hanti, ?_⟩
  have hv : valueFst G J (a • (Jᵀ * G) - b • (Jᵀ * R + R * J)) = -a := by
    have h1 := valueFst_antiTwo h.mul_inv_gram hJ 0 R
    have h2 := h.valueFst_kaehler
    simp only [valueFst, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero] at h1 h2 ⊢
    linear_combination a * h2 + b * h1
  have key := h.add_hodge hanti
  rw [hv] at key
  have hc : Jᵀ * (a • (Jᵀ * G) - b • (Jᵀ * R + R * J)) * J =
      a • (Jᵀ * G) + b • (Jᵀ * R + R * J) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc, hJ', hJ'', hGJ, Matrix.mul_neg, Matrix.neg_mul]
    module
  rw [hc] at key
  rw [← eq_sub_iff_add_eq'] at key
  rw [key]
  module

/-- The contraction with the Kähler form is linear. -/
theorem isLinearMap_valueFst (G J : Matrix (Fin 4) (Fin 4) ℝ) : IsLinearMap ℝ (valueFst G J) where
  map_add X Y := by
    simp only [valueFst, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    ring
  map_smul r X := by
    simp only [valueFst, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring

/-- The part of type `(0, 2)` of a complex 2-form with the parts `D` and `D'`, in terms of their
self-dual parts. -/
theorem IsAdapted.kaehler_identity (h : IsAdapted G J P) (ho : Jᵀ * G * J = G) (hJ : J * J = -1)
    {D D' E E' C : Matrix (Fin 4) (Fin 4) ℝ} {k : ℝ}
    (hE : E = D - Jᵀ * D * J - (2 * valueFst G J D) • (Jᵀ * G))
    (hE' : E' = -(D' - Jᵀ * D' * J - (2 * valueFst G J D') • (Jᵀ * G)))
    (hC : C = (2 : ℝ)⁻¹ • (E - valueSnd G J k E')) :
    (2 : ℝ)⁻¹ • (D - Jᵀ * D' - D' * J - Jᵀ * D * J) - k • (Jᵀ * G) =
      C + valueFst G J (E - C) • (Jᵀ * G) := by
  have hJ' : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, Jᵀ * (Jᵀ * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hJ]; simp
  have hJ'' : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, X * (J * J) = -X := fun X => by rw [hJ]; simp
  have h3 : Jᵀ * (G * J) = G := by rw [← Matrix.mul_assoc, ho]
  have hC' : C = (2 : ℝ)⁻¹ • (E - k • (Jᵀ * G) - (Jᵀ * D' + D' * J)) := by
    rw [hC, valueSnd, hE']
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc, hJ', hJ'', h3]
    module
  have hl := isLinearMap_valueFst G J
  have v1 := valueFst_antiTwo h.mul_inv_gram hJ D 0
  have v2 := valueFst_antiTwo h.mul_inv_gram hJ 0 D'
  have v3 := h.valueFst_kaehler
  have v4 : valueFst G J (E - C) = valueFst G J D - 2⁻¹ * k := by
    have e : E - C = (2 : ℝ)⁻¹ • (D - Jᵀ * 0 - 0 * J - Jᵀ * D * J) -
        (2 : ℝ)⁻¹ • (0 - Jᵀ * D' - D' * J - Jᵀ * 0 * J) +
          (2⁻¹ * k - valueFst G J D) • (Jᵀ * G) := by
      rw [hC', hE]
      simp only [Matrix.mul_zero, Matrix.zero_mul]
      module
    rw [e, hl.map_add, hl.map_sub, hl.map_smul, hl.map_smul, hl.map_smul, v1, v2, v3, smul_eq_mul]
    simp
  rw [v4, hC', hE]
  module

end GaugeAnalysis.FourComplex

end
