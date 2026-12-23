/-
Gram matrices of a conditional expectation.
-/
import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Lemmas.VonNeumann.GramPositive
import Canon.Lemmas.VonNeumann.NormalMap

/-!
# Gram matrices of a conditional expectation

For a conditional expectation `E` of `M` onto `N` and a finite family `x` in `M` the matrix
`(E (xᵢ⋆ xⱼ))` over `N` is positive. The family `x (G + δ)^(-1/2)` for this matrix `G` is a row with
a Gram matrix `≤ 1`.

## Main results

* `FurtherNotions.kosakiIndex.exists_gram_eq_star_mul_self`: the Gram matrix is positive.
* `FurtherNotions.kosakiIndex.exists_isContractiveRow`: the row.
-/

open scoped InnerProductSpace
open VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*}

/-- The Gram matrix of a family in `M`. -/
def gram (hE : Subfactor.IsExpectation N M E) {x : ι → H →L[ℂ] H} (hx : ∀ i, x i ∈ M) :
    CStarMatrix ι ι N.toStarSubalgebra :=
  CStarMatrix.ofMatrix fun i j =>
    ⟨E (star (x i) * x j), hE.map_mem (mul_mem (star_mem (hx i)) (hx j))⟩

variable [Fintype ι]

/-- A finite family in `M` with a Gram matrix `(E (bᵢ⋆ bⱼ)) ≤ 1`. -/
structure IsContractiveRow (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (b : ι → H →L[ℂ] H) : Prop where
  /-- The members are in `M`. -/
  mem : ∀ i, b i ∈ M
  /-- The Gram matrix is at most `1`. -/
  le : ∀ v : ι → H, (∑ i, ∑ j, ⟪v i, E (star (b i) * b j) (v j)⟫_ℂ).re ≤ ∑ i, ‖v i‖ ^ 2

/-- The product of a row with a matrix over `N`. -/
def rowMul (x : ι → H →L[ℂ] H) (C : CStarMatrix ι ι N.toStarSubalgebra) (j : ι) : H →L[ℂ] H :=
  ∑ i, x i * (C i j : H →L[ℂ] H)

/-- The product of a row in `M` with a matrix over `N` is in `M`. -/
theorem rowMul_mem (hE : Subfactor.IsExpectation N M E) {x : ι → H →L[ℂ] H} (hx : ∀ i, x i ∈ M)
    (C : CStarMatrix ι ι N.toStarSubalgebra) (j : ι) : rowMul x C j ∈ M :=
  sum_mem fun i _ => mul_mem (hx i) (hE.le (C i j).2)

/-- The expectation of a product of two combinations of a family with coefficients in `N`. -/
theorem map_star_sum_mul_sum (hE : Subfactor.IsExpectation N M E) {x m m' : ι → H →L[ℂ] H}
    (hx : ∀ i, x i ∈ M) (hm : ∀ i, m i ∈ N) (hm' : ∀ i, m' i ∈ N) :
    E (star (∑ i, x i * m i) * ∑ i, x i * m' i) =
      ∑ i, ∑ j, star (m i) * E (star (x i) * x j) * m' j := by
  have hxx : ∀ i j, star (x i) * x j ∈ M := fun i j => mul_mem (star_mem (hx i)) (hx j)
  have hmem : ∀ i j, star (m i) * (star (x i) * x j) * m' j ∈ M := fun i j =>
    mul_mem (mul_mem (star_mem (hE.le (hm i))) (hxx i j)) (hE.le (hm' j))
  have h : star (∑ i, x i * m i) * ∑ i, x i * m' i =
      ∑ i, ∑ j, star (m i) * (star (x i) * x j) * m' j := by
    rw [star_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [star_mul]; simp only [mul_assoc]
  rw [h, hE.map_sum _ fun i _ => sum_mem fun j _ => hmem i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hE.map_sum _ fun j _ => hmem i j]
  exact Finset.sum_congr rfl fun j _ => hE.map_mul_mul (star_mem (hm i)) (hxx i j) (hm' j)

/-- The Gram matrix of `x C` is `C⋆ G C`. -/
theorem map_star_rowMul_mul (hE : Subfactor.IsExpectation N M E) {x : ι → H →L[ℂ] H}
    (hx : ∀ i, x i ∈ M) (C : CStarMatrix ι ι N.toStarSubalgebra) (j k : ι) :
    E (star (rowMul x C j) * rowMul x C k) =
      ((star C * gram hE hx * C) j k : N.toStarSubalgebra) := by
  have h : ((star C * gram hE hx * C) j k : N.toStarSubalgebra) =
      ∑ l, ∑ i, star (C i j) * gram hE hx i l * C l k := by
    rw [CStarMatrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [CStarMatrix.mul_apply, Finset.sum_mul]; rfl
  rw [h, rowMul, rowMul, map_star_sum_mul_sum hE hx (fun i => (C i j).2) fun i => (C i k).2,
    Finset.sum_comm, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun l _ => by rw [AddSubmonoidClass.coe_finsetSum]; rfl

/-- **Complete positivity**: the Gram matrix is positive. -/
theorem exists_gram_eq_star_mul_self [DecidableEq ι] (hE : Subfactor.IsExpectation N M E)
    {x : ι → H →L[ℂ] H} (hx : ∀ i, x i ∈ M) : ∃ Z, gram hE hx = star Z * Z := by
  have := N.isClosed_toStarSubalgebra
  let _ : CStarAlgebra N.toStarSubalgebra := StarSubalgebra.cstarAlgebra N.toStarSubalgebra
  let := CStarAlgebra.spectralOrder N.toStarSubalgebra
  have := CStarAlgebra.spectralOrderedRing N.toStarSubalgebra
  let := CStarAlgebra.spectralOrder (CStarMatrix ι ι N.toStarSubalgebra)
  have := CStarAlgebra.spectralOrderedRing (CStarMatrix ι ι N.toStarSubalgebra)
  refine exists_eq_star_mul_self (gram hE hx) ?_ fun c d hc hd => ?_
  · refine CStarMatrix.ext fun i j => Subtype.ext ?_
    show star (E (star (x j) * x i)) = E (star (x i) * x j)
    rw [← hE.map_star (mul_mem (star_mem (hx j)) (hx i)), star_mul, star_star]
  · -- the diagonal entries of `c G c` are the values `E (y⋆ y)`
    have hk : ∀ k, ∑ i, star (d i k : H →L[ℂ] H) * (d i k : H →L[ℂ] H) =
        -E (star (rowMul x c k) * rowMul x c k) := by
      intro k
      rw [map_star_rowMul_mul hE hx, hc]
      refine Eq.trans ?_
        (congrArg (fun A : CStarMatrix ι ι N.toStarSubalgebra => (A k k : H →L[ℂ] H)) hd)
      rw [CStarMatrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
      rfl
    refine CStarMatrix.ext fun i k => Subtype.ext ?_
    have h0 : ∑ i, star (d i k : H →L[ℂ] H) * (d i k : H →L[ℂ] H) = 0 :=
      le_antisymm (hk k ▸ neg_nonpos.2 (hE.map_nonneg (mul_mem (star_mem (rowMul_mem hE hx c k))
        (rowMul_mem hE hx c k)) (star_mul_self_nonneg _)))
        (Finset.sum_nonneg fun i _ => star_mul_self_nonneg _)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => star_mul_self_nonneg _).1 h0 i
      (Finset.mem_univ i)
    exact CStarRing.star_mul_self_eq_zero_iff _ |>.1 h1

/-- A positive matrix plus a positive scalar is the square of an invertible self-adjoint matrix. -/
private theorem exists_sq_eq_add_smul_one {B : Type*} [CStarAlgebra B] (Z : B) {δ : ℝ}
    (hδ : 0 < δ) : ∃ D C : B, star D = D ∧ D * C = 1 ∧ C * D = 1 ∧
      D * D = star Z * Z + (δ : ℂ) • 1 := by
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  set G : B := star Z * Z + (δ : ℂ) • 1 with hG
  have hδ' : (δ : ℂ) • (1 : B) = algebraMap ℝ B δ := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have hG0 : 0 ≤ G := add_nonneg (star_mul_self_nonneg _) (hδ' ▸ algebraMap_nonneg _ hδ.le)
  have hu : IsUnit G := CStarAlgebra.isUnit_of_le (algebraMap ℝ B δ)
    (hδ' ▸ le_add_of_nonneg_left (star_mul_self_nonneg Z)) (isStrictlyPositive_algebraMap hδ)
  have hD := CFC.sqrt_mul_sqrt_self G hG0
  obtain ⟨u, hu'⟩ : IsUnit (CFC.sqrt G) := by
    rw [← isUnit_pow_iff two_ne_zero, sq, hD]
    exact hu
  exact ⟨CFC.sqrt G, ↑u⁻¹, (CFC.sqrt_nonneg G).isSelfAdjoint, hu' ▸ u.mul_inv, hu' ▸ u.inv_mul, hD⟩

/-- The action of a matrix plus a scalar. -/
private theorem matrixAct_add_smul_one [DecidableEq ι] {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (G : CStarMatrix ι ι A) (c : ℂ) (v : ι → H) :
    matrixAct π (G + c • 1) v = matrixAct π G v + c • v := by
  funext i
  simp only [matrixAct, CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
    map_add, map_smul, add_apply, smul_apply, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj.symm]; simp) (by simp)]
  simp

/-- The unit matrix acts trivially. -/
private theorem matrixAct_one [DecidableEq ι] {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : ι → H) : matrixAct π (1 : CStarMatrix ι ι A) v = v := by
  have h := matrixAct_add_smul_one π (0 : CStarMatrix ι ι A) 1 v
  rw [zero_add, one_smul, one_smul] at h
  rw [h]
  funext i
  simp [matrixAct]

/-- **Orthonormalisation.** For a finite family `x` in `M` and `δ > 0` the row `x (G + δ)^(-1/2)`
has a Gram matrix `≤ 1`. -/
theorem exists_isContractiveRow (hE : Subfactor.IsExpectation N M E) {x : ι → H →L[ℂ] H}
    (hx : ∀ i, x i ∈ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ι → H →L[ℂ] H, IsContractiveRow M E b ∧ ∀ c ∈ N.commutant, ∀ (ζ : H) (w : ι → H),
      ‖∑ i, ⟪ζ, x i (c (w i))⟫_ℂ‖ ^ 2 ≤ (∑ j, ‖star c (star (b j) ζ)‖ ^ 2) *
        ((∑ i, ∑ j, ⟪w i, E (star (x i) * x j) (w j)⟫_ℂ).re + δ * ∑ i, ‖w i‖ ^ 2) := by
  classical
  have := N.isClosed_toStarSubalgebra
  let _ : CStarAlgebra N.toStarSubalgebra := StarSubalgebra.cstarAlgebra N.toStarSubalgebra
  let := CStarAlgebra.spectralOrder N.toStarSubalgebra
  have := CStarAlgebra.spectralOrderedRing N.toStarSubalgebra
  let π : N.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H) := N.toStarSubalgebra.subtype
  obtain ⟨Z, hZ⟩ := exists_gram_eq_star_mul_self hE hx
  obtain ⟨D, C, hD, hDC, hCD, hDD⟩ := exists_sq_eq_add_smul_one Z hδ
  rw [← hZ] at hDD
  -- the form of the Gram matrix
  have hform : ∀ u : ι → H, (matrixForm π (gram hE hx) u).re =
      ∑ i, ‖matrixAct π D u i‖ ^ 2 - δ * ∑ i, ‖u i‖ ^ 2 := by
    intro u
    have h1 : matrixForm π (star D * D) u = matrixForm π (gram hE hx) u +
        ((δ * ∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [hD, hDD, matrixForm, matrixForm, matrixAct_add_smul_one, Complex.ofReal_mul,
        Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [matrixForm_star_mul_self] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at h2
    linarith
  refine ⟨rowMul x C, ⟨rowMul_mem hE hx C, fun v => ?_⟩, fun c hc ζ w => ?_⟩
  · have h1 : ∑ j, ∑ k, ⟪v j, E (star (rowMul x C j) * rowMul x C k) (v k)⟫_ℂ =
        matrixForm π (gram hE hx) (matrixAct π C v) := by
      rw [matrixForm_matrixAct, matrixForm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [matrixAct, inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_star_rowMul_mul hE hx]; rfl
    rw [h1, hform, ← matrixAct_mul, hDC, matrixAct_one]
    exact sub_le_self _ (mul_nonneg hδ.le (Finset.sum_nonneg fun i _ => sq_nonneg _))
  · set v : ι → H := fun i => star c (star (x i) ζ)
    have h1 : ∑ i, ⟪ζ, x i (c (w i))⟫_ℂ =
        ∑ j, ⟪star c (star (rowMul x C j) ζ), matrixAct π D w j⟫_ℂ := by
      calc ∑ i, ⟪ζ, x i (c (w i))⟫_ℂ = ∑ i, ⟪v i, matrixAct π C (matrixAct π D w) i⟫_ℂ := by
            rw [← matrixAct_mul, hCD, matrixAct_one]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [v, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
        _ = ∑ j, ⟪matrixAct π (star C) v j, matrixAct π D w j⟫_ℂ := by
            rw [sum_inner_matrixAct_left, star_star]
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => congrArg (⟪·, matrixAct π D w j⟫_ℂ) ?_
            rw [rowMul, star_sum, sum_apply, map_sum, matrixAct]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h := mem_commutant_iff.1 (star_mem hc) _ (star_mem (C i j).2)
            rw [star_mul, mul_apply_eq_comp, ← mul_apply_eq_comp (star c), ← h]
            rfl
    have h2 : (∑ i, ∑ j, ⟪w i, E (star (x i) * x j) (w j)⟫_ℂ).re + δ * ∑ i, ‖w i‖ ^ 2 =
        ∑ i, ‖matrixAct π D w i‖ ^ 2 := by
      have h3 : ∑ i, ∑ j, ⟪w i, E (star (x i) * x j) (w j)⟫_ℂ = matrixForm π (gram hE hx) w :=
        Finset.sum_congr rfl fun i _ => by rw [matrixAct, inner_sum]; rfl
      rw [h3, hform, sub_add_cancel]
    rw [h1, h2]
    calc _ ≤ (∑ j, ‖star c (star (rowMul x C j) ζ)‖ * ‖matrixAct π D w j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => norm_inner_le_norm _ _)) 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end FurtherNotions.kosakiIndex

end
