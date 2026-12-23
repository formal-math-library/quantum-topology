/-
Neumann–Zagier data with computable complex volumes.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.Lemmas.Dilogarithm.NegativeReal
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.StateIntegral.Volume

/-!
# Neumann–Zagier data with computable complex volumes

* `NeumannZagierDatum.regularPair`: the two regular ideal tetrahedra of the figure-eight knot
  complement, at the shape `exp (π i / 3)`.
* `NeumannZagierDatum.goldenPair`: the figure-eight triangulation at two real negative shapes,
  a solution with holonomy `1` along a longer loop.
* `NeumannZagierDatum.sum_symplectic_eq_zero`: two solutions of the homogeneous equations pair to
  zero in the symplectic form.
-/

noncomputable section

open Complex Finset

open scoped Real

namespace NeumannZagierDatum

/-- The shape `exp (π i / 3)` of the regular ideal tetrahedron. -/
def regularShape : ℂ := exp (π * I / 3)

/-- The regular shape is the exponential of `i` times `π / 3`. -/
theorem regularShape_eq : regularShape = exp (((π / 3 : ℝ) : ℂ) * I) := by
  rw [regularShape]; push_cast; ring_nf

/-- The logarithm of the regular shape is `π i / 3`. -/
theorem log_regularShape : log regularShape = π * I / 3 := by
  have := Real.pi_pos
  exact log_exp (by simp; linarith) (by simp; linarith)

/-- The inverse of the regular shape is `exp (-π i / 3)`. -/
theorem one_div_regularShape : 1 / regularShape = exp (-π * I / 3) := by
  rw [regularShape, one_div, ← exp_neg]; ring_nf

/-- The regular shape `z` satisfies `1 - 1 / z = z`. -/
theorem one_sub_one_div_regularShape : 1 - 1 / regularShape = regularShape := by
  rw [one_div_regularShape, ← one_sub_exp_pi_div_three_mul_I, regularShape]; ring

/-- The cube of the regular shape is `-1`. -/
theorem regularShape_pow_three : regularShape ^ 3 = -1 := by
  rw [regularShape, ← exp_nat_mul, ← exp_pi_mul_I]
  push_cast; ring_nf

/-- The regular shape is not `1`. -/
theorem regularShape_ne_one : regularShape ≠ 1 := fun h => by
  have := regularShape_pow_three
  rw [h] at this
  norm_num at this

/-- The dilogarithm at `1 / exp (π i / 3)`: `π²/36` less half the volume of the figure-eight knot
times `i`. -/
theorem dilog_one_div_regularShape :
    dilog (1 / regularShape) =
      ((π ^ 2 / 36 : ℝ) : ℂ) - I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ) / 2 := by
  have hπ := Real.pi_pos
  have e : 1 / regularShape = exp (((5 * π / 3 : ℝ) : ℂ) * I) := by
    rw [one_div_regularShape, ← exp_periodic (-π * I / 3)]
    push_cast; ring_nf
  rw [e]
  apply Complex.ext
  · rw [dilog_exp_mul_I_re (by positivity) (by linarith)]
    simp [pow_two]
    ring
  · rw [dilog_exp_mul_I_im, Hyperbolic.figureEightVolume_zero,
      show 5 * π / 3 / 2 = -(π / 6) + π by ring, Hyperbolic.lobachevsky_add_pi,
      Hyperbolic.lobachevsky_neg, Hyperbolic.lobachevsky_pi_div_six]
    simp [pow_two]
    ring

/-- The dilogarithm at `exp (π i / 3)`. -/
theorem dilog_regularShape :
    dilog regularShape =
      ((π ^ 2 / 36 : ℝ) : ℂ) + I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ) / 2 := by
  have hπ := Real.pi_pos
  rw [regularShape_eq]
  apply Complex.ext
  · rw [dilog_exp_mul_I_re (by positivity) (by linarith)]
    simp [pow_two]
    ring
  · rw [dilog_exp_mul_I_im, Hyperbolic.figureEightVolume_zero,
      show π / 3 / 2 = π / 6 by ring, Hyperbolic.lobachevsky_pi_div_six]
    simp [pow_two]
    ring

/-- The complex conjugate of the regular shape. -/
theorem conj_regularShape : starRingEnd ℂ regularShape = exp (-π * I / 3) := by
  rw [regularShape, ← exp_conj]
  simp [map_ofNat]

/-- The logarithm of the conjugate regular shape is `-π i / 3`. -/
theorem log_conj_regularShape : log (starRingEnd ℂ regularShape) = -π * I / 3 := by
  have := Real.pi_pos
  rw [conj_regularShape]
  exact log_exp (by simp; linarith) (by simp; linarith)

/-- The conjugate `z` of the regular shape satisfies `1 - 1 / z = z`. -/
theorem one_sub_one_div_conj_regularShape :
    1 - 1 / starRingEnd ℂ regularShape = starRingEnd ℂ regularShape := by
  simpa [map_div₀] using congrArg (starRingEnd ℂ) one_sub_one_div_regularShape

/-- The inverse of the conjugate regular shape is the regular shape. -/
theorem one_div_conj_regularShape : 1 / starRingEnd ℂ regularShape = regularShape := by
  rw [conj_regularShape, ← one_div_regularShape, one_div_one_div]

/-- The datum of the two regular tetrahedra of the figure-eight knot complement: one edge and the
meridian. -/
def regularPair : NeumannZagierDatum (Fin 2) where
  A := !![2, 2; -1, -1]
  B := !![1, 1; -1, 0]
  ν := ![2, -1]
  z _ := regularShape
  f := ![0, 0]
  f'' := ![1, 1]
  attached := TuraevViro.GluedTetrahedra.FigureEightQuads.attached_dg_back
  z_ne _ := ⟨exp_ne_zero _, regularShape_ne_one⟩
  equation i := by
    have h3 := regularShape_pow_three
    have hne : regularShape ≠ 0 := exp_ne_zero _
    fin_cases i <;> simp only [Fin.prod_univ_two, one_sub_one_div_regularShape] <;>
      simp [zpow_ofNat] <;> field_simp
    · linear_combination (regularShape ^ 3 - 1) * h3
    · linear_combination h3
  flattening := by decide

/-- The negative root `(1 - √5) / 2` of `x² = x + 1`. -/
def goldenRoot : ℝ := (1 - Real.sqrt 5) / 2

/-- The golden root `x` satisfies `x ^ 2 = x + 1`. -/
theorem goldenRoot_sq : goldenRoot ^ 2 = goldenRoot + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold goldenRoot
  nlinarith [h]

/-- The golden root lies strictly between `-1` and `0`. -/
theorem goldenRoot_mem_Ioo : goldenRoot ∈ Set.Ioo (-1 : ℝ) 0 := by
  have h1 : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold goldenRoot
  constructor <;> linarith

/-- As a complex number the golden root is neither `0` nor `1`. -/
theorem goldenRoot_ne : (goldenRoot : ℂ) ≠ 0 ∧ (goldenRoot : ℂ) ≠ 1 := by
  have h := goldenRoot_mem_Ioo
  constructor <;> norm_cast <;> linarith [h.1, h.2]

/-- The inverse of the golden root `x` is `-(1 - x)`. -/
theorem one_div_goldenRoot : 1 / (goldenRoot : ℂ) = -((1 - goldenRoot : ℝ) : ℂ) := by
  rw [div_eq_iff goldenRoot_ne.1]
  have h : (goldenRoot : ℂ) ^ 2 = goldenRoot + 1 := by exact_mod_cast goldenRoot_sq
  push_cast
  linear_combination -h

/-- The golden root `x` satisfies `1 - 1 / x = 2 - x`. -/
theorem one_sub_one_div_goldenRoot :
    1 - 1 / (goldenRoot : ℂ) = ((2 - goldenRoot : ℝ) : ℂ) := by
  rw [one_div_goldenRoot]; push_cast; ring

/-- The golden root `x` satisfies `log (2 - x) = -2 log (-x)`. -/
theorem log_two_sub_goldenRoot :
    Real.log (2 - goldenRoot) = -2 * Real.log (-goldenRoot) := by
  have h := goldenRoot_mem_Ioo
  have e : (2 - goldenRoot) * (-goldenRoot) ^ 2 = 1 := by
    nlinarith [goldenRoot_sq]
  have := congrArg Real.log e
  rw [Real.log_mul (by linarith [h.2]) (pow_ne_zero _ (by linarith [h.2])), Real.log_pow,
    Real.log_one] at this
  push_cast at this
  linarith

/-- The principal logarithm of the golden root `x` is `log (-x) + π i`. -/
theorem log_goldenRoot :
    log (goldenRoot : ℂ) = (Real.log (-goldenRoot) : ℂ) + π * I := by
  rw [log, arg_ofReal_of_neg goldenRoot_mem_Ioo.2, norm_real, Real.norm_eq_abs,
    abs_of_neg goldenRoot_mem_Ioo.2]

/-- The logarithm of `1 - 1 / x` at the golden root `x` is `-2 log (-x)`. -/
theorem log_one_sub_one_div_goldenRoot :
    log (1 - 1 / (goldenRoot : ℂ)) = ((-2 * Real.log (-goldenRoot) : ℝ) : ℂ) := by
  rw [one_sub_one_div_goldenRoot, ← ofReal_log (by linarith [goldenRoot_mem_Ioo.2]),
    log_two_sub_goldenRoot]

/-- The dilogarithm at the inverse of the golden root is real. -/
theorem dilog_one_div_goldenRoot_im : (dilog (1 / (goldenRoot : ℂ))).im = 0 := by
  rw [one_div_goldenRoot]
  exact dilog_neg_ofReal_im (by linarith [goldenRoot_mem_Ioo.2])

/-- The figure-eight triangulation at the real shapes `(1 - √5) / 2`, with the row of a loop of
eight steps, along which the shapes have holonomy `1`: each satisfies `z² (1 - 1/z) = 1`. -/
def goldenPair : NeumannZagierDatum (Fin 2) where
  A := !![2, 2; -2, 2]
  B := !![1, 1; -2, 2]
  ν := ![2, 0]
  z _ := goldenRoot
  f := ![1, 1]
  f'' := ![-1, -1]
  attached := TuraevViro.GluedTetrahedra.FigureEightQuads.attached_eight
  z_ne _ := goldenRoot_ne
  equation i := by
    have h : (goldenRoot : ℂ) ^ 2 = goldenRoot + 1 := by exact_mod_cast goldenRoot_sq
    have hne := goldenRoot_ne.1
    have e : (goldenRoot : ℂ) ^ (2 : ℕ) * (1 - 1 / (goldenRoot : ℂ)) = 1 := by
      field_simp
      linear_combination h
    have hw : (1 - 1 / (goldenRoot : ℂ)) ≠ 0 := fun h0 => by rw [h0] at e; simp at e
    have e2 : ((goldenRoot : ℂ) ^ 2 * (1 - 1 / (goldenRoot : ℂ))) ^ 2 = 1 := by rw [e, one_pow]
    fin_cases i <;> simp only [Fin.prod_univ_two] <;> simp [zpow_ofNat, -one_div]
    · linear_combination e2
    · rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hw))]
  flattening := by decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The homogeneous equations cut out an isotropic subspace: two solutions pair to zero in the
symplectic form. -/
theorem sum_symplectic_eq_zero (D : NeumannZagierDatum ι) {x y x' y' : ι → ℂ}
    (h : ∀ i, ∑ j, ((D.A i j : ℂ) * x j + (D.B i j : ℂ) * y j) = 0)
    (h' : ∀ i, ∑ j, ((D.A i j : ℂ) * x' j + (D.B i j : ℂ) * y' j) = 0) :
    ∑ j, (x j * y' j - y j * x' j) = 0 := by
  set A := D.A.map (Int.cast : ℤ → ℂ) with hA
  set B := D.B.map (Int.cast : ℤ → ℂ) with hB
  have hG : (D.A * D.A.transpose + D.B * D.B.transpose).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hvG⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have h2 := congrArg (dotProduct · v) hvG
    simp only [Matrix.vecMul_add, add_dotProduct, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, zero_dotProduct] at h2
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec] at h2
    have ha := dotProduct_self_eq_zero (v := Matrix.vecMul v D.A)
    have hb := dotProduct_self_eq_zero (v := Matrix.vecMul v D.B)
    have na : (0 : ℤ) ≤ dotProduct (Matrix.vecMul v D.A) (Matrix.vecMul v D.A) :=
      sum_nonneg fun i _ => mul_self_nonneg _
    have nb : (0 : ℤ) ≤ dotProduct (Matrix.vecMul v D.B) (Matrix.vecMul v D.B) :=
      sum_nonneg fun i _ => mul_self_nonneg _
    exact hv (D.full_rank v (ha.mp (by linarith [h2])) (hb.mp (by linarith [h2])))
  have hGc : IsUnit (A * A.transpose + B * B.transpose).det := by
    have e : A * A.transpose + B * B.transpose =
        (Int.castRingHom ℂ).mapMatrix (D.A * D.A.transpose + D.B * D.B.transpose) := by
      rw [map_add, map_mul, map_mul]
      simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.transpose_map, hA, hB]
    rw [isUnit_iff_ne_zero, e, ← RingHom.map_det]
    simpa using hG
  have hsym : A * B.transpose = B * A.transpose := by
    rw [hA, hB, ← Matrix.transpose_map, ← Matrix.transpose_map]
    have := congrArg (Int.castRingHom ℂ).mapMatrix D.mul_transpose_eq
    simpa only [map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom] using this
  have hk : ∀ u v : ι → ℂ, (∀ i, ∑ j, ((D.A i j : ℂ) * u j + (D.B i j : ℂ) * v j) = 0) →
      A.mulVec u + B.mulVec v = 0 := fun u v hu => by
    ext i
    simpa [hA, hB, Matrix.mulVec, dotProduct, ← sum_add_distrib] using hu i
  have k := hk x y h
  have k' := hk x' y' h'
  set W := Matrix.fromBlocks A B B (-A) with hW
  set G := A * A.transpose + B * B.transpose with hGdef
  have hWW : W * W.transpose = Matrix.fromBlocks G 0 0 G := by
    simp [hW, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hsym, hGdef, add_comm]
  have hWdet : IsUnit W.det := by
    have e := congrArg Matrix.det hWW
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at e
    exact isUnit_of_mul_isUnit_left (e ▸ hGc.mul hGc)
  obtain ⟨l, hxy⟩ : ∃ l, Sum.elim x y = W.transpose.mulVec (Sum.elim 0 l) := by
    refine ⟨G⁻¹.mulVec (B.mulVec x - A.mulVec y), ?_⟩
    refine Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det W).mpr hWdet) ?_
    rw [Matrix.mulVec_mulVec, hWW, hW, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
    simp [k, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGc, Matrix.neg_mulVec,
      sub_eq_add_neg]
  rw [hW, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec] at hxy
  obtain rfl : x = B.transpose.mulVec l := by simpa using congrArg (· ∘ Sum.inl) hxy
  obtain rfl : y = -A.transpose.mulVec l := by
    simpa [Matrix.neg_mulVec] using congrArg (· ∘ Sum.inr) hxy
  have : dotProduct (B.transpose.mulVec l) y' - dotProduct (-A.transpose.mulVec l) x' = 0 := by
    rw [neg_dotProduct, sub_neg_eq_add, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, ← dotProduct_add,
      add_comm, k', dotProduct_zero]
  simpa [dotProduct, sum_sub_distrib, sum_add_distrib] using this

end NeumannZagierDatum

end
