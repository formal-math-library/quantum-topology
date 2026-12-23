/-
Adapted frames of a positive orthogonal complex structure of four-space.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Positive orthogonal complex structures of four-space

For a positive definite matrix `G` and a square root `J` of `-1` that is orthogonal for `G` and
never makes a basis `(v, J v, u, J u)` negative, each unit vector starts a positive orthonormal
frame in which `J` is standard.  Hence `J` is determined by one of its values, and it squares to
`-1` on the pairs of a number and a self-dual 2-form.

## Main results

* `GaugeAnalysis.FourComplex.exists_adapted`: adapted frames.
* `GaugeAnalysis.FourComplex.eq_of_mulVec_eq`: one value determines the structure.
* `GaugeAnalysis.FourComplex.hodge_hodge`: the Hodge star squares to one on 2-forms.
* `GaugeAnalysis.FourComplex.valueFst_value`, `GaugeAnalysis.FourComplex.valueSnd_value`: the structure
  on numbers and self-dual 2-forms squares to `-1`.
-/

noncomputable section

namespace GaugeAnalysis.FourComplex

open Matrix
open scoped Matrix

/-- The coordinates of the `a`-th basis vector. -/
abbrev unitVec (a : Fin 4) : Fin 4 → ℝ := Pi.single a 1

/-- The determinant of four rows. -/
def det4 (x y z w : Fin 4 → ℝ) : ℝ :=
  (Matrix.of ![x, y, z, w]).det

/-- The expansion of the determinant of four rows. -/
theorem det4_eq (x y z w : Fin 4 → ℝ) :
    det4 x y z w =
      x 0 * y 1 * z 2 * w 3 - x 0 * y 1 * z 3 * w 2 - x 0 * y 2 * z 1 * w 3 +
      x 0 * y 2 * z 3 * w 1 + x 0 * y 3 * z 1 * w 2 - x 0 * y 3 * z 2 * w 1 -
      x 1 * y 0 * z 2 * w 3 + x 1 * y 0 * z 3 * w 2 + x 1 * y 2 * z 0 * w 3 -
      x 1 * y 2 * z 3 * w 0 - x 1 * y 3 * z 0 * w 2 + x 1 * y 3 * z 2 * w 0 +
      x 2 * y 0 * z 1 * w 3 - x 2 * y 0 * z 3 * w 1 - x 2 * y 1 * z 0 * w 3 +
      x 2 * y 1 * z 3 * w 0 + x 2 * y 3 * z 0 * w 1 - x 2 * y 3 * z 1 * w 0 -
      x 3 * y 0 * z 1 * w 2 + x 3 * y 0 * z 2 * w 1 + x 3 * y 1 * z 0 * w 2 -
      x 3 * y 1 * z 2 * w 0 - x 3 * y 2 * z 0 * w 1 + x 3 * y 2 * z 1 * w 0 := by
  simp [det4, Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three, Fin.sum_univ_four,
    Fin.succAbove]
  ring

/-- The determinant of four rows is linear in the first. -/
theorem det4_sum₁ (x y z w : Fin 4 → ℝ) : det4 x y z w = ∑ a, x a * det4 (unitVec a) y z w := by
  simp [det4_eq, Fin.sum_univ_four, Pi.single_apply]
  ring

/-- The determinant of four rows is linear in the second. -/
theorem det4_sum₂ (x y z w : Fin 4 → ℝ) : det4 x y z w = ∑ a, y a * det4 x (unitVec a) z w := by
  simp [det4_eq, Fin.sum_univ_four, Pi.single_apply]
  ring

/-- The determinant of four rows is linear in the third. -/
theorem det4_sum₃ (x y z w : Fin 4 → ℝ) : det4 x y z w = ∑ a, z a * det4 x y (unitVec a) w := by
  simp [det4_eq, Fin.sum_univ_four, Pi.single_apply]
  ring

/-- The determinant of four rows is linear in the fourth. -/
theorem det4_sum₄ (x y z w : Fin 4 → ℝ) : det4 x y z w = ∑ a, w a * det4 x y z (unitVec a) := by
  simp [det4_eq, Fin.sum_univ_four, Pi.single_apply]
  ring

/-- The Hodge star of a real 2-form for the Gram matrix `G`. -/
def hodge (G β : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (2 * Real.sqrt G.det)⁻¹ * ∑ c, ∑ d, det4 (G μ) (G ν) (unitVec c) (unitVec d) * β c d

/-- The Hodge star is the contraction with the signs of the permutations of the four indices. -/
theorem hodge_apply (G β : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    hodge G β μ ν = (2 * Real.sqrt G.det)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (G μ a * G ν b * (Matrix.of fun j k => if ![a, b, c, d] j = k then (1 : ℝ) else 0).det) *
        β c d := by
  have e : ∀ a b c d : Fin 4,
      (Matrix.of fun j k => if ![a, b, c, d] j = k then (1 : ℝ) else 0).det =
        det4 (unitVec a) (unitVec b) (unitVec c) (unitVec d) := by
    intro a b c d
    refine congrArg Matrix.det (Matrix.ext fun j k => ?_)
    fin_cases j <;> simp [Pi.single_apply, eq_comm]
  simp only [hodge, Matrix.of_apply, e]
  congr 1
  have h : ∀ c d, det4 (G μ) (G ν) (unitVec c) (unitVec d) =
      ∑ a, ∑ b, G μ a * G ν b * det4 (unitVec a) (unitVec b) (unitVec c) (unitVec d) := by
    intro c d
    rw [det4_sum₁]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [det4_sum₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- The standard complex structure, carrying `e₀` to `e₁` and `e₂` to `e₃`. -/
def stdJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- `P` is a positive frame, orthonormal for `G`, in which `J` is standard. -/
structure IsAdapted (G J P : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  /-- It is orthonormal. -/
  orthonormal : Pᵀ * G * P = 1
  /-- The structure is standard in it. -/
  standard : J * P = P * stdJ
  /-- It is positive. -/
  pos : 0 < P.det

variable {G J P : Matrix (Fin 4) (Fin 4) ℝ}

/-- A unit vector starts an adapted frame of a positive orthogonal complex structure. -/
theorem exists_adapted (hG : G.PosDef) (hJ : J * J = -1) (ho : Jᵀ * G * J = G)
    (hpos : ∀ v u : Fin 4 → ℝ, 0 ≤ (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det) {v : Fin 4 → ℝ}
    (hv : v ⬝ᵥ (G *ᵥ v) = 1) : ∃ P, IsAdapted G J P ∧ (fun a => P a 0) = v := by
  let B : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun x y => x ⬝ᵥ (G *ᵥ y)
  have hGs : Gᵀ = G := by simpa using hG.1.eq
  have hsym : ∀ x y, B x y = B y x := fun x y => by
    show x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x)
    rw [dotProduct_mulVec, ← mulVec_transpose, hGs, dotProduct_comm]
  have hsq : ∀ x, J *ᵥ (J *ᵥ x) = -x := fun x => by
    rw [mulVec_mulVec, hJ, neg_mulVec, one_mulVec]
  have hJJ : ∀ x y, B (J *ᵥ x) (J *ᵥ y) = B x y := fun x y => by
    show (J *ᵥ x) ⬝ᵥ (G *ᵥ (J *ᵥ y)) = x ⬝ᵥ (G *ᵥ y)
    conv_rhs => rw [← ho, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hanti : ∀ x y, B (J *ᵥ x) y = -B x (J *ᵥ y) := fun x y => by
    rw [← hJJ (J *ᵥ x) y, hsq]
    simp [B]
  have hself : ∀ x, B x (J *ᵥ x) = 0 := fun x => by
    have h := hanti x x
    rw [hsym] at h
    linarith
  obtain ⟨u₀, hu₀, hu1, hu2⟩ : ∃ u, u ≠ 0 ∧ B v u = 0 ∧ B (J *ᵥ v) u = 0 := by
    let φ : (Fin 4 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
      { toFun := fun u => ![B v u, B (J *ᵥ v) u]
        map_add' := fun x y => funext fun k => by fin_cases k <;> simp [B, mulVec_add]
        map_smul' := fun c x => funext fun k => by fin_cases k <;> simp [B, mulVec_smul] }
    have h : ¬ Function.Injective φ := fun h => by
      have := LinearMap.finrank_le_finrank_of_injective h
      simp at this
    obtain ⟨u, hu⟩ := not_forall.1 fun hall : ∀ u, φ u = 0 → u = 0 =>
      h (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hall))
    obtain ⟨hu, hne⟩ := Classical.not_imp.1 hu
    exact ⟨u, hne, congrFun hu 0, congrFun hu 1⟩
  have hc : 0 < B u₀ u₀ := by simpa [B] using hG.dotProduct_mulVec_pos hu₀
  let u : Fin 4 → ℝ := (Real.sqrt (B u₀ u₀))⁻¹ • u₀
  have hu : B u u = 1 := by
    show u ⬝ᵥ (G *ᵥ u) = 1
    simp only [u, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le]
    exact inv_mul_cancel₀ hc.ne'
  have hvu : B v u = 0 := by
    simp only [B, u, mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact mul_eq_zero_of_right _ hu1
  have hJvu : B (J *ᵥ v) u = 0 := by
    simp only [B, u, mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact mul_eq_zero_of_right _ hu2
  let cols : Fin 4 → Fin 4 → ℝ := ![v, J *ᵥ v, u, J *ᵥ u]
  let P : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.of cols)ᵀ
  have hP : Pᵀ * G * P = 1 := by
    ext k l
    have e : (Pᵀ * G * P) k l = B (cols k) (cols l) := by
      rw [Matrix.mul_assoc]
      rfl
    rw [e]
    have a1 : B v (J *ᵥ u) = 0 := by
      have := hanti v u
      linarith
    fin_cases k <;> fin_cases l <;>
      simp [cols, hJJ, hself, hu, hvu, hJvu, a1, hsym u v, hsym u (J *ᵥ v),
        hsym (J *ᵥ u) v, hsym (J *ᵥ v) v, hsym (J *ᵥ u) u] <;>
      exact hv
  have hd : P.det ≠ 0 := fun h => by
    simpa [h] using congrArg Matrix.det hP
  refine ⟨P, ⟨hP, ?_, lt_of_le_of_ne ?_ (Ne.symm hd)⟩, rfl⟩
  · ext a l
    have e : (J * P) a l = (J *ᵥ cols l) a := rfl
    rw [e]
    fin_cases l <;> simp [cols, P, stdJ, hsq, Matrix.mul_apply, Fin.sum_univ_four]
  · simpa [P, Matrix.det_transpose] using hpos v u

/-- An adapted frame turns the inverse Gram matrix into the product with its transpose. -/
theorem IsAdapted.inv_gram (h : IsAdapted G J P) : G⁻¹ = P * Pᵀ := by
  have h1 : Pᵀ * (G * P) = 1 := by rw [← Matrix.mul_assoc]; exact h.orthonormal
  exact Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc]; exact mul_eq_one_comm.1 h1)

/-- One value determines a positive orthogonal complex structure. -/
theorem eq_of_mulVec_eq {J' : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) (hJ : J * J = -1)
    (ho : Jᵀ * G * J = G)
    (hpos : ∀ v u : Fin 4 → ℝ, 0 ≤ (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det) (hJ' : J' * J' = -1)
    (ho' : J'ᵀ * G * J' = G)
    (hpos' : ∀ v u : Fin 4 → ℝ, 0 ≤ (Matrix.of ![v, J' *ᵥ v, u, J' *ᵥ u]).det) {v : Fin 4 → ℝ}
    (hv : v ⬝ᵥ (G *ᵥ v) = 1) (e : J *ᵥ v = J' *ᵥ v) : J = J' := by
  obtain ⟨P, hP, hPv⟩ := exists_adapted hG hJ ho hpos hv
  obtain ⟨P', hP', hPv'⟩ := exists_adapted hG hJ' ho' hpos' hv
  -- `R` carries the first frame to the second: it is orthogonal, positive and fixes `e₀` and `e₁`
  obtain ⟨R, hR⟩ : ∃ R, R = P⁻¹ * P' := ⟨_, rfl⟩
  have hu : IsUnit P.det := hP.pos.ne'.isUnit
  have hPR : P' = P * R := by rw [hR, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have hRR : Rᵀ * R = 1 := by
    have h := hP'.orthonormal
    rw [hPR, Matrix.transpose_mul] at h
    rw [← h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G P R, ← Matrix.mul_assoc Pᵀ (G * P) R, ← Matrix.mul_assoc Pᵀ G P,
      hP.orthonormal, Matrix.one_mul]
  have hRd : 0 < R.det := by
    have h := congrArg Matrix.det hPR
    rw [Matrix.det_mul] at h
    exact pos_of_mul_pos_right (h ▸ hP'.pos) hP.pos.le
  have col : ∀ k, (∀ a, P' a k = P a k) → ∀ l, R l k = (1 : Matrix _ _ ℝ) l k := fun k hk l => by
    rw [← Matrix.nonsing_inv_mul P hu, hR, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hk]
  have c0 := col 0 fun a => (congrFun hPv' a).trans (congrFun hPv a).symm
  have c1 := col 1 fun a => by
    have h : ∀ {K Q : Matrix (Fin 4) (Fin 4) ℝ}, IsAdapted G K Q →
        (fun a => Q a 0) = v → Q a 1 = (K *ᵥ v) a := fun hQ hQv => by
      have h := congrFun (congrFun hQ.standard a) 0
      rw [← hQv]
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, stdJ, Fin.sum_univ_four] using h.symm
    rw [h hP' hPv', h hP hPv, e]
  have o : ∀ k l, R 0 k * R 0 l + R 1 k * R 1 l + R 2 k * R 2 l + R 3 k * R 3 l =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) k l := fun k l => by
    rw [← hRR]
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  have r02 : R 0 2 = 0 := by have := o 0 2; simp [c0] at this; linarith
  have r03 : R 0 3 = 0 := by have := o 0 3; simp [c0] at this; linarith
  have r12 : R 1 2 = 0 := by have := o 1 2; simp [c1] at this; linarith
  have r13 : R 1 3 = 0 := by have := o 1 3; simp [c1] at this; linarith
  have hdet : R.det = R 2 2 * R 3 3 - R 2 3 * R 3 2 := by
    rw [show R.det = det4 (R 0) (R 1) (R 2) (R 3) from congrArg Matrix.det (Matrix.ext fun j k => by
      fin_cases j <;> rfl), det4_eq]
    simp [c0, c1, r02, r03, r12, r13]
  have o22 := o 2 2
  have o33 := o 3 3
  have o23 := o 2 3
  simp [r02, r03, r12, r13] at o22 o33 o23
  have hd1 : R.det = 1 := by
    have h := congrArg Matrix.det hRR
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    nlinarith
  have a : R 3 3 = R 2 2 := by
    rw [hdet] at hd1
    linear_combination R 2 2 * hd1 - R 3 3 * o22 + R 3 2 * o23
  have b : R 2 3 = -R 3 2 := by
    rw [hdet] at hd1
    linear_combination R 2 2 * o23 - R 3 2 * hd1 - R 2 3 * o22
  have hcomm : R * stdJ = stdJ * R := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, stdJ, c0, c1, r02, r03, r12, r13, a, b]
  have hu' : IsUnit P'.det := hP'.pos.ne'.isUnit
  have h1 : J * P' = J' * P' := by
    rw [hP'.standard, hPR, ← Matrix.mul_assoc, hP.standard, Matrix.mul_assoc, ← hcomm,
      Matrix.mul_assoc]
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu'] using congrArg (· * P'⁻¹) h1

/-- The Hodge star is carried to that of the unit matrix by a positive orthonormal frame. -/
theorem IsAdapted.transpose_hodge (h : IsAdapted G J P) (β : Matrix (Fin 4) (Fin 4) ℝ) :
    Pᵀ * hodge G β * P = hodge 1 (Pᵀ * β * P) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P⁻¹ := ⟨_, rfl⟩
  have hu : IsUnit P.det := h.pos.ne'.isUnit
  have hPG : Pᵀ * G = Q := by
    have := congrArg (· * P⁻¹) h.orthonormal
    simpa [hQ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu] using this
  have hβ : β = Qᵀ * (Pᵀ * β * P) * Q := by
    rw [hQ, Matrix.transpose_nonsing_inv, Matrix.mul_assoc Pᵀ β P,
      Matrix.nonsing_inv_mul_cancel_left _ _ (by rwa [Matrix.det_transpose]), Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hk : (2 * Real.sqrt G.det)⁻¹ * Q.det = (2 : ℝ)⁻¹ := by
    have hd : G.det = (P.det⁻¹) ^ 2 := by
      have := congrArg Matrix.det h.orthonormal
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      field_simp [h.pos.ne']
      linarith
    rw [hd, Real.sqrt_sq (inv_pos.2 h.pos).le, hQ, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    field_simp [h.pos.ne']
  have rows : ∀ a b : Fin 4, ∀ c d, det4 (Q a) (Q b) (Q c) (Q d) =
      det4 (unitVec a) (unitVec b) (unitVec c) (unitVec d) * Q.det := by
    intro a b c d
    rw [det4, det4, ← Matrix.det_mul]
    refine congrArg Matrix.det (Matrix.ext fun j k => ?_)
    rw [Matrix.mul_apply]
    fin_cases j <;> simp [Pi.single_apply]
  generalize hγ : Pᵀ * β * P = γ at hβ ⊢
  ext μ ν
  -- contract the two outer indices
  have outer : (Pᵀ * hodge G β * P) μ ν =
      (2 * Real.sqrt G.det)⁻¹ * ∑ c, ∑ d, det4 (Q μ) (Q ν) (unitVec c) (unitVec d) * β c d := by
    have hsum : ∀ c d, det4 (Q μ) (Q ν) (unitVec c) (unitVec d) =
        ∑ a, ∑ b, P a μ * P b ν * det4 (G a) (G b) (unitVec c) (unitVec d) := by
      intro c d
      simp only [← hPG]
      rw [det4_sum₁]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show (∑ i, P a μ * G a i * det4 (unitVec i) _ (unitVec c) (unitVec d)) =
        P a μ * det4 (G a) (fun l => ((Pᵀ * G) ν) l) (unitVec c) (unitVec d) by
          rw [det4_sum₁ (G a), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring, det4_sum₂, Finset.mul_sum]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [det4_sum₂ (G a) (G b), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hsum, Matrix.mul_apply, Matrix.transpose_apply, hodge, Matrix.of_apply,
      Fin.sum_univ_four]
    ring
  have inner : ∑ c, ∑ d, det4 (Q μ) (Q ν) (unitVec c) (unitVec d) * β c d =
      ∑ e, ∑ f, det4 (Q μ) (Q ν) (Q e) (Q f) * γ e f := by
    have : ∀ e f, det4 (Q μ) (Q ν) (Q e) (Q f) =
        ∑ c, ∑ d, Q e c * Q f d * det4 (Q μ) (Q ν) (unitVec c) (unitVec d) := by
      intro e f
      rw [det4_sum₃]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [det4_sum₄, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    simp only [this, hβ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have one : ∀ a, (1 : Matrix (Fin 4) (Fin 4) ℝ) a = unitVec a := fun a => funext fun b => by
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [outer, inner]
  simp only [rows, hodge, Matrix.of_apply, one, Matrix.det_one, Real.sqrt_one, mul_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [← hk]
  ring

/-- The Hodge star of the unit matrix exchanges complementary pairs of indices. -/
theorem hodge_one (β : Matrix (Fin 4) (Fin 4) ℝ) (hβ : βᵀ = -β) :
    hodge 1 β = !![0, β 2 3, β 3 1, β 1 2; -β 2 3, 0, β 0 3, -β 0 2;
      -β 3 1, -β 0 3, 0, β 0 1; -β 1 2, β 0 2, -β 0 1, 0] := by
  have a : ∀ k l, β l k = -β k l := fun k l => congrFun (congrFun hβ k) l
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [hodge, det4_eq, Fin.sum_univ_four, Matrix.one_apply, Pi.single_apply, a 0 1, a 0 2,
      a 0 3, a 1 2, a 1 3, a 2 3] <;>
    ring

/-- The Hodge star of a 2-form is a 2-form. -/
theorem transpose_hodge (G β : Matrix (Fin 4) (Fin 4) ℝ) : (hodge G β)ᵀ = -hodge G β := by
  ext μ ν
  have h : ∀ x y z w, det4 y x z w = -det4 x y z w := fun x y z w => by
    simp [det4_eq]
    ring
  simp [hodge, h (G ν) (G μ)]

/-- The Hodge star squares to one on 2-forms, for every Gram matrix with an adapted frame. -/
theorem hodge_hodge (h : IsAdapted G J P) {β : Matrix (Fin 4) (Fin 4) ℝ} (hβ : βᵀ = -β) :
    hodge G (hodge G β) = β := by
  have hu : IsUnit P.det := h.pos.ne'.isUnit
  have hu' : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  have hγ : (Pᵀ * β * P)ᵀ = -(Pᵀ * β * P) := by
    simp [Matrix.transpose_mul, hβ, Matrix.mul_assoc]
  have a : ∀ k l, (Pᵀ * β * P) l k = -(Pᵀ * β * P) k l := fun k l => congrFun (congrFun hγ k) l
  have key : Pᵀ * hodge G (hodge G β) * P = Pᵀ * β * P := by
    rw [h.transpose_hodge, h.transpose_hodge]
    have hγ' := transpose_hodge 1 (Pᵀ * β * P)
    rw [hodge_one _ hγ', hodge_one _ hγ]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3] <;> linarith [a 0 0, a 1 1, a 2 2, a 3 3]
  have := congrArg (fun X => Pᵀ⁻¹ * X * P⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul_cancel_left _ _ hu']
    using this

/-- The number part of the complex structure on numbers and 2-forms. -/
def valueFst (G J β : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -((4 : ℝ)⁻¹ * (G⁻¹ * β * J).trace)

/-- The 2-form part of the complex structure on numbers and 2-forms. -/
def valueSnd (G J : Matrix (Fin 4) (Fin 4) ℝ) (h : ℝ) (β : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  h • (Jᵀ * G) - (2 : ℝ)⁻¹ • (Jᵀ * β + β * J)

/-- In an adapted frame the number part is that of the standard structure. -/
theorem IsAdapted.valueFst_eq (h : IsAdapted G J P) (β : Matrix (Fin 4) (Fin 4) ℝ) :
    valueFst G J β = valueFst 1 stdJ (Pᵀ * β * P) := by
  simp only [valueFst, h.inv_gram, inv_one, Matrix.one_mul]
  rw [Matrix.mul_assoc (P * Pᵀ), Matrix.mul_assoc P, Matrix.trace_mul_comm P]
  simp only [Matrix.mul_assoc, h.standard]

/-- In an adapted frame the 2-form part is that of the standard structure. -/
theorem IsAdapted.valueSnd_eq (h : IsAdapted G J P) (c : ℝ) (β : Matrix (Fin 4) (Fin 4) ℝ) :
    Pᵀ * valueSnd G J c β * P = valueSnd 1 stdJ c (Pᵀ * β * P) := by
  have h1 : Pᵀ * Jᵀ = stdJᵀ * Pᵀ := by
    rw [← Matrix.transpose_mul, h.standard, Matrix.transpose_mul]
  have h2 : Pᵀ * (Jᵀ * G) * P = stdJᵀ * (1 : Matrix _ _ ℝ) := by
    rw [← h.orthonormal]
    simp only [← Matrix.mul_assoc, h1]
  have h3 : Pᵀ * (Jᵀ * β) * P = stdJᵀ * (Pᵀ * β * P) := by
    simp only [← Matrix.mul_assoc, h1]
  have h4 : Pᵀ * (β * J) * P = Pᵀ * β * P * stdJ := by
    simp only [Matrix.mul_assoc, h.standard]
  simp only [valueSnd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, h2, h3, h4]

/-- The structure on numbers and self-dual 2-forms squares to `-1`: the numbers. -/
theorem valueFst_value (h : IsAdapted G J P) (c : ℝ) {β : Matrix (Fin 4) (Fin 4) ℝ}
    (hβ : βᵀ = -β) : valueFst G J (valueSnd G J c β) = -c := by
  have hγ : (Pᵀ * β * P)ᵀ = -(Pᵀ * β * P) := by
    simp [Matrix.transpose_mul, hβ, Matrix.mul_assoc]
  rw [h.valueFst_eq, h.valueSnd_eq]
  have a : ∀ k l, (Pᵀ * β * P) l k = -(Pᵀ * β * P) k l := fun k l => congrFun (congrFun hγ k) l
  generalize Pᵀ * β * P = γ at a
  simp [valueFst, valueSnd, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four,
    stdJ]
  linarith [a 0 0, a 1 1, a 2 2, a 3 3, a 0 1, a 2 3]

/-- The structure on numbers and self-dual 2-forms squares to `-1`: the 2-forms. -/
theorem valueSnd_value (h : IsAdapted G J P) (c : ℝ) {β : Matrix (Fin 4) (Fin 4) ℝ}
    (hβ : βᵀ = -β) (hsd : hodge G β = β) :
    valueSnd G J (valueFst G J β) (valueSnd G J c β) = -β := by
  have hu : IsUnit P.det := h.pos.ne'.isUnit
  have hu' : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  have hγ : (Pᵀ * β * P)ᵀ = -(Pᵀ * β * P) := by
    simp [Matrix.transpose_mul, hβ, Matrix.mul_assoc]
  have hs : hodge 1 (Pᵀ * β * P) = Pᵀ * β * P := by rw [← h.transpose_hodge, hsd]
  have key : Pᵀ * valueSnd G J (valueFst G J β) (valueSnd G J c β) * P = Pᵀ * (-β) * P := by
    rw [h.valueSnd_eq, h.valueSnd_eq, h.valueFst_eq, Matrix.mul_neg, Matrix.neg_mul]
    rw [hodge_one _ hγ] at hs
    have a : ∀ k l, (Pᵀ * β * P) l k = -(Pᵀ * β * P) k l := fun k l => congrFun (congrFun hγ k) l
    generalize Pᵀ * β * P = γ at a hs
    have s01 := congrFun (congrFun hs 0) 1
    have s02 := congrFun (congrFun hs 0) 2
    have s03 := congrFun (congrFun hs 0) 3
    simp at s01 s02 s03
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [valueFst, valueSnd, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four,
        stdJ] <;>
      linarith [a 0 0, a 1 1, a 2 2, a 3 3, a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3]
  have := congrArg (fun X => Pᵀ⁻¹ * X * P⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul_cancel_left _ _ hu']
    using this

end GaugeAnalysis.FourComplex

end
