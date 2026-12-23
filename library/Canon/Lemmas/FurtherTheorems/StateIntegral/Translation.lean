/-
The integrand of the state integral of a Neumann–Zagier datum under translations.
-/
import Canon.Lemmas.KnotResurgence.RowParity
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevBounds
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShiftOperator
import Canon.FurtherTheorems.StateIntegral

/-!
# The integrand of a state integral under translations

For an integral combination `u` of the gluing equations the translation of the variables by
`- i b u B` multiplies the exponential factor by the exponential of `u A` and a power of
`q = exp (2 π i b²)`, and the quantum dilogarithms by finitely many factors.  So the integrand
satisfies the equations of `FurtherTheorems.StateIntegral.solutions` up to a translation.

## Main results

* `FurtherTheorems.StateIntegral.exp_exponent_translate`: the exponential factor.
* `FurtherTheorems.StateIntegral.faddeevPhiC_sub_nat_mul`: the quantum dilogarithms.
* `FurtherTheorems.StateIntegral.shiftOperator_integrand`: the integrand.
-/

noncomputable section

open Complex MvPolynomial

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The vector `B⁻¹ (ν - A 1)`, whose half is added to the parameters. -/
def parameterShift : ι → ℂ :=
  (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j

/-- The exponent in the integrand of the state integral of a Neumann–Zagier datum, less that of the
factor `(-1)^(l - m) q^(l / 2) q̃^(m / 2)`. -/
def exponent (b : ℂ) (l m : ι → ℤ) (x : ι → ℂ) : ℂ :=
  -(π * I * (x ⬝ᵥ D.quadraticMatrix *ᵥ x)) + 2 * π * ∑ j, ((l j + parameterShift D j / 2) * b -
    (m j - parameterShift D j / 2) / b) * x j - π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)

/-- The exponent in terms of scalar products. -/
theorem exponent_eq (b : ℂ) (l m : ι → ℤ) (x : ι → ℂ) : exponent D b l m x =
    2 * π * (b * ((fun j => (l j : ℂ)) ⬝ᵥ x) + (b + b⁻¹) / 2 * (parameterShift D ⬝ᵥ x) -
      b⁻¹ * ((fun j => (m j : ℂ)) ⬝ᵥ x)) - π * I * (x ⬝ᵥ D.quadraticMatrix *ᵥ x) -
        π * I * (b + b⁻¹) * (b * ∑ j, (l j : ℂ) - b⁻¹ * ∑ j, (m j : ℂ)) := by
  simp only [exponent, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form `B⁻¹ A` is symmetric, with `B⁻¹ A (u B) = u A`. -/
theorem quadraticMatrix_mulVec (hB : D.B.det ≠ 0) :
    (∀ x y : ι → ℂ, x ⬝ᵥ D.quadraticMatrix *ᵥ y = y ⬝ᵥ D.quadraticMatrix *ᵥ x) ∧
      ∀ u : ι → ℂ, D.quadraticMatrix *ᵥ (u ᵥ* D.B.map (Int.cast : ℤ → ℂ)) =
        u ᵥ* D.A.map (Int.cast : ℤ → ℂ) := by
  have hB' : IsUnit (D.B.map (Int.cast : ℤ → ℂ)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hB
  have hAB : D.A.map (Int.cast : ℤ → ℂ) * (D.B.map (Int.cast : ℤ → ℂ))ᵀ =
      D.B.map (Int.cast : ℤ → ℂ) * (D.A.map (Int.cast : ℤ → ℂ))ᵀ := by
    have := congrArg (fun M : Matrix ι ι ℤ => M.map (Int.castRingHom ℂ)) D.mul_transpose_eq
    rwa [Matrix.map_mul, Matrix.map_mul] at this
  have h (u : ι → ℂ) : D.quadraticMatrix *ᵥ (u ᵥ* D.B.map (Int.cast : ℤ → ℂ)) =
      u ᵥ* D.A.map (Int.cast : ℤ → ℂ) := by
    rw [NeumannZagierDatum.quadraticMatrix, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hAB, Matrix.nonsing_inv_mul_cancel_left _ _ hB', Matrix.mulVec_transpose]
  refine ⟨fun x y => ?_, h⟩
  obtain ⟨u, rfl⟩ : ∃ u, u ᵥ* D.B.map (Int.cast : ℤ → ℂ) = y :=
    ⟨y ᵥ* (D.B.map (Int.cast : ℤ → ℂ))⁻¹, by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hB', Matrix.vecMul_one]⟩
  rw [h, Matrix.dotProduct_mulVec, NeumannZagierDatum.quadraticMatrix, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv_cancel_left _ _ hB', dotProduct_comm]

/-- **The translation of the exponential factor** by `- i b u B`. -/
theorem exp_exponent_translate (hB : D.B.det ≠ 0) {b : ℂ} (hb : b ≠ 0) (u l m : ι → ℤ) {e : ℤ}
    (he : 2 * e = u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) (x : ι → ℂ) :
    exp (exponent D b l m x) =
      (-1) ^ (u ⬝ᵥ D.ν) * exp (2 * π * I * b ^ 2) ^ (e + l ⬝ᵥ (u ᵥ* D.B)) *
        exp (exponent D b (l + u ᵥ* D.A) m (x - fun j => ((u ᵥ* D.B) j : ℤ) * b * I)) := by
  set B := D.B.map (Int.cast : ℤ → ℂ) with hBC
  have hB' : IsUnit B.det := by
    rw [isUnit_iff_ne_zero, hBC, ← Int.cast_det]
    exact_mod_cast hB
  have hcast (M : Matrix ι ι ℤ) : (fun j => (((u ᵥ* M) j : ℤ) : ℂ)) =
      (fun j => (u j : ℂ)) ᵥ* M.map (Int.cast : ℤ → ℂ) := by
    funext j
    simp [Matrix.vecMul, dotProduct]
  set β : ι → ℂ := fun j => (((u ᵥ* D.B) j : ℤ) : ℂ) with hβ
  set α : ι → ℂ := fun j => (((u ᵥ* D.A) j : ℤ) : ℂ) with hα
  have hQ : D.quadraticMatrix *ᵥ β = α := by
    rw [hβ, hα, hcast, hcast, (quadraticMatrix_mulVec D hB).2]
  have hQ' : β ⬝ᵥ D.quadraticMatrix *ᵥ x = x ⬝ᵥ α := by
    rw [(quadraticMatrix_mulVec D hB).1, hQ]
  have hwβ : parameterShift D ⬝ᵥ β = (u ⬝ᵥ D.ν : ℤ) - ∑ j, α j := by
    rw [dotProduct_comm, hβ, hcast, parameterShift, ← hBC, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hB', Matrix.vecMul_one]
    simp only [dotProduct, hα, Matrix.vecMul, mul_sub, Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have he' : (2 * e : ℂ) = (u ⬝ᵥ D.ν : ℤ) + α ⬝ᵥ β := by
    have : ((2 * e : ℤ) : ℂ) = ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) : ℤ) : ℂ) := by rw [he]
    simpa [dotProduct, hα, hβ] using this
  have hl : ((l ⬝ᵥ (u ᵥ* D.B) : ℤ) : ℂ) = (fun j => (l j : ℂ)) ⬝ᵥ β := by
    simp [dotProduct, hβ]
  have hm : ((m ⬝ᵥ (u ᵥ* D.B) : ℤ) : ℂ) = (fun j => (m j : ℂ)) ⬝ᵥ β := by
    simp [dotProduct, hβ]
  have hl' : (fun j => (((l + u ᵥ* D.A) j : ℤ) : ℂ)) = (fun j => (l j : ℂ)) + α := by
    funext j
    simp [hα]
  have hx : (x - fun j => ((u ᵥ* D.B) j : ℤ) * b * I) = x - (b * I) • β := by
    funext j
    simp [hβ]
    ring
  rw [exponent_eq, exponent_eq, hx, hl', ← exp_pi_mul_I, ← exp_int_mul, ← exp_int_mul, ← exp_add,
    ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ⟨-(m ⬝ᵥ (u ᵥ* D.B)), ?_⟩
  simp only [add_dotProduct, sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hQ, hQ', hwβ]
  push_cast
  have hs : Finset.univ.sum ((fun j => (l j : ℂ)) + α) = ∑ j, (l j : ℂ) + ∑ j, α j :=
    Finset.sum_add_distrib
  rw [hl, hm, hs, dotProduct_comm α x, dotProduct_comm β α]
  linear_combination (-π * I * b ^ 2) * he' +
    (π * I * b ^ 2 * (α ⬝ᵥ β) - 2 * π * b * (x ⬝ᵥ α)) * I_sq +
      (π * I * (u ⬝ᵥ D.ν : ℤ) - 2 * π * I * ((fun j => (m j : ℂ)) ⬝ᵥ β)) * mul_inv_cancel₀ hb

/-- **Translations of the quantum dilogarithm** by multiples of `- i b`, outside of the lattice of
its zeros and poles. -/
theorem faddeevPhiC_sub_nat_mul {b : ℂ} (hb : 0 < b.re) (him : 0 < b.im) {z : ℂ}
    (hz : ∀ n k : ℤ, z ≠ I * ((n + 1 / 2) * b + (k + 1 / 2) * b⁻¹)) (c : ℕ) :
    faddeevPhiC b (z - c * b * I) =
      (∏ s ∈ Finset.range c, (1 - (exp (2 * π * I * b ^ 2) ^ s)⁻¹ *
        exp (2 * π * b * (z - I * ((b + b⁻¹) / 2))))) * faddeevPhiC b z := by
  have hb0 : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  obtain ⟨h1, h2⟩ := im_nome_pos hb him
  have hinf : infProd (-1) b⁻¹ z ≠ 0 := by
    rw [infProd_eq_tprod]
    refine tprod_one_add_ne_zero_of_summable (fun k h => ?_) ?_
    · rw [← exp_nat_mul, ← exp_add] at h
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
        ((eq_neg_of_add_eq_zero_right h).trans exp_pi_mul_I.symm)
      refine hz n k ?_
      field_simp at hn ⊢
      push_cast
      linear_combination hn
    · simpa using (summable_geometric_of_lt_one (norm_nonneg _) (norm_exp_nome h2)).mul_left _
  have h3 : infProd (-1) b⁻¹ (z - c * b * I) = infProd (-1) b⁻¹ z := by
    have := infProd_add_inv (inv_ne_zero hb0) h2 (z - c * b * I) c
    rw [inv_inv, sub_add_cancel] at this
    exact this.symm
  have h4 : infProd 1 b (z - c * b * I) = (∏ s ∈ Finset.range c,
      (1 - (exp (2 * π * I * b ^ 2) ^ s)⁻¹ * exp (2 * π * b * (z - I * ((b + b⁻¹) / 2))))) *
        infProd 1 b z := by
    have h := infProd_eq h1 c (z - c * 1 * b * I)
    rw [partialProd_sub, sub_add_cancel, mul_one] at h
    rw [h, Checks.FaddeevProduct.partialProd]
    refine congrArg (· * _) (Finset.prod_congr rfl fun s _ => ?_)
    have hneg (z : ℂ) : -exp z = exp (z + π * I) := by rw [exp_add, exp_pi_mul_I, mul_neg_one]
    rw [sub_eq_add_neg, ← exp_nat_mul, ← exp_neg, ← exp_add, hneg]
    congr 2
    field_simp
    ring
  rw [faddeevPhiC_eq_div hb him (h3 ▸ hinf), faddeevPhiC_eq_div hb him hinf, h3, h4, mul_div_assoc]

/-- **The integrand of the state integral satisfies the equations up to a translation** by
`- i b u B`, so that its integrals satisfy them wherever the contour may be translated. -/
theorem shiftOperator_integrand (hB : D.B.det ≠ 0) {b : ℂ} (hb : 0 < b.re) (him : 0 < b.im)
    {x : ι → ℂ} (hx : ∀ j, ∀ n k : ℤ, x j ≠ I * ((n + 1 / 2) * b + (k + 1 / 2) * b⁻¹))
    (u l m : ι → ℤ) :
    let q := exp (2 * π * I * b ^ 2)
    let f (x : ι → ℂ) (l : ι → ℤ) : ℂ := exp (exponent D b l m x) * ∏ j, faddeevPhiC b (x j)
    shiftOperator (shiftFactors q (u ᵥ* D.B)) (f x) l =
      (-1) ^ (u ⬝ᵥ D.ν) * q ^ ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B)) *
        shiftOperator (shiftFactors q (-(u ᵥ* D.B)))
          (f (x - fun j => ((u ᵥ* D.B) j : ℤ) * b * I)) (l + u ᵥ* D.A) := by
  intro q f
  have h (x : ι → ℂ) (l : ι → ℤ) (j : ι) :
      f x (l + Pi.single j 1) = exp (2 * π * b * (x j - I * ((b + b⁻¹) / 2))) * f x l := by
    simp only [f]
    rw [← mul_assoc, ← exp_add]
    congr 2
    have e₁ : (fun i => ((l + Pi.single j 1 : ι → ℤ) i : ℂ)) =
        (fun i => (l i : ℂ)) + Pi.single j 1 := by
      funext i
      simp [Pi.single_apply]
    have e₂ : Finset.univ.sum ((fun i => (l i : ℂ)) + Pi.single j 1) = ∑ i, (l i : ℂ) + 1 :=
      Finset.sum_add_distrib.trans (by simp)
    rw [exponent_eq, exponent_eq, e₁, e₂, add_dotProduct, single_one_dotProduct]
    ring
  have e : 2 * ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2) =
      u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) := Int.mul_ediv_cancel' (D.two_dvd_exponent u)
  have hf (x : ι → ℂ) (hx : ∀ j, ∀ n k : ℤ, x j ≠ I * ((n + 1 / 2) * b + (k + 1 / 2) * b⁻¹))
      (c l : ι → ℤ) : shiftOperator (shiftFactors q c) (f x) l =
        exp (exponent D b l m x) * ∏ j, faddeevPhiC b (x j - (c j).toNat * b * I) := by
    rw [shiftOperator_eq_eval (h x)]
    simp only [f, shiftFactors, map_prod, map_sub, map_one, map_mul, eval_C, eval_X,
      fun j => faddeevPhiC_sub_nat_mul hb him (hx j) (c j).toNat, Finset.prod_mul_distrib]
    ring
  rw [hf x hx, hf, exp_exponent_translate D hB (ne_zero_of_re_pos hb) u l m e x, mul_assoc]
  · congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    have hx (x : ℤ) : (x.toNat : ℂ) = x + (-x).toNat := by
      have : (x.toNat : ℤ) = x + (-x).toNat := by omega
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
    rw [Pi.sub_apply, Pi.neg_apply, hx]
    ring_nf
  · intro j n k hj
    rw [Pi.sub_apply, sub_eq_iff_eq_add] at hj
    refine hx j (n + (u ᵥ* D.B) j) k (hj.trans ?_)
    push_cast
    ring

end FurtherTheorems.StateIntegral

end
