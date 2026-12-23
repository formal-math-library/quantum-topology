/-
The residue of the square of a matrix of series, in the coefficients of the matrix.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.SpecialLinear
import Canon.Lemmas.FurtherProofs.LaszloHitchin.SugawaraVacuum
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings

/-!
# The residue of the square of a matrix of series

The symbol of the operator of a vector field on the vectors of words is a sum over the coefficients
of the field and over a basis of the traceless matrices.  On the covectors given by a traceless
matrix of regular series it is a residue of the square of the matrix.

## Main definition

* `LaszloHitchin.coeffMatrix`: the coefficients of a matrix of series.

## Main result

* `LaszloHitchin.sum_coeff_mul_trace`: the symbol as a residue.
-/

noncomputable section

open CFT CFT.Propagation LaszloLoops LieAlgebra QuantumRep.SUn

namespace LaszloHitchin

variable {N : ℕ}

/-- The canonical element of the form `tr (x y)` on the traceless matrices. -/
theorem sum_trace_mul_trace [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (B : SpecialLinear.sl (Fin N) ℂ) :
    ∑ a, Matrix.trace (A * (slBasis N a).1) * Matrix.trace (B.1 * ((slTraceForm N).dualBasis
      SpecialLinear.traceForm_nondegenerate (slBasis N) a).1) = Matrix.trace (A * B.1) := by
  have h1 := LinearMap.BilinForm.sum_dualBasis_apply_smul
    SpecialLinear.traceForm_nondegenerate (slBasis N) B
  conv_rhs => rw [← h1]
  simp only [AddSubmonoidClass.coe_finsetSum]
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∀ r : ℂ, Matrix.trace (A * (r • slBasis N a).1) =
      r * Matrix.trace (A * (slBasis N a).1) := fun r =>
    (congrArg Matrix.trace (Matrix.mul_smul A r (slBasis N a).1)).trans (Matrix.trace_smul _ _)
  rw [h2, LieSubalgebra.matrixTraceForm_apply, Matrix.trace_mul_comm _ B.1, mul_comm]
  rfl

/-- The coefficients of a product with a regular series. -/
theorem coeff_mul_eq_sum_range {M : ℕ} {f h : LaurentSeries ℂ} {k : ℤ} (hf : VanishesBelow 0 f)
    (hh : ∀ i ≥ M, h.coeff (k - i) = 0) :
    (f * h).coeff k = ∑ i ∈ Finset.range M, f.coeff i * h.coeff (k - i) := by
  rw [HahnSeries.coeff_mul]
  have key : ∀ p ∈ Finset.antidiagonal f.isPWO_support h.isPWO_support k,
      f.coeff p.1 * h.coeff p.2 ≠ 0 → 0 ≤ p.1 ∧ p.2 = k - p.1 := fun p hp hne => by
    have h1 := (Finset.mem_antidiagonal.1 hp).2.2
    exact ⟨not_lt.1 fun h => left_ne_zero_of_mul hne (hf _ h), by omega⟩
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1.toNat) (fun p hp hne => ?_)
    (fun p hp hp' q hq hq' e => ?_) (fun i _ hne => ⟨(i, k - i), Finset.mem_antidiagonal.2
      ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by simp⟩, hne, by simp⟩)
        fun p hp hne => ?_
  · obtain ⟨h1, h2⟩ := key p hp hne
    refine Finset.mem_range.2 (not_le.1 fun h3 => right_ne_zero_of_mul hne ?_)
    rw [h2, ← hh _ h3, Int.toNat_of_nonneg h1]
  · obtain ⟨h1, h2⟩ := key p hp hp'
    obtain ⟨h3, h4⟩ := key q hq hq'
    have h5 : p.1 = q.1 := by omega
    exact Prod.ext h5 (by rw [h2, h4, h5])
  · obtain ⟨h1, h2⟩ := key p hp hne
    rw [Int.toNat_of_nonneg h1, ← h2]

/-- The residue of a product of three series, two of which are regular. -/
theorem coeff_mul_mul {M : ℕ} {ℓ f f' : LaurentSeries ℂ} (hℓ : ∀ k < -(M : ℤ), ℓ.coeff k = 0)
    (hf : VanishesBelow 0 f) (hf' : VanishesBelow 0 f') : (ℓ * (f * f')).coeff (-1) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ℓ.coeff (-1 - i - j) * (f.coeff i * f'.coeff j) := by
  rw [mul_left_comm, coeff_mul_eq_sum_range (M := M) hf fun i hi => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm ℓ, coeff_mul_eq_sum_range (M := M) hf' fun j hj => hℓ _ (by omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [mul_comm ℓ, coeff_mul_eq_sum_range (M := M) hf' fun j hj => hℓ _ (by omega)]
    exact Finset.sum_eq_zero fun j _ => by rw [hℓ _ (by omega), mul_zero]

/-- The coefficients of a matrix of series. -/
def coeffMatrix (θ : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (n : ℤ) :
    Matrix (Fin N) (Fin N) ℂ :=
  θ.map fun f => f.coeff n

/-- The residue of the product with a monomial. -/
theorem coeff_trace_mul_single (θ : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (i : ℤ)
    (x : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (θ * x.map fun c => HahnSeries.single (-(i + 1)) c)).coeff (-1) =
      Matrix.trace (coeffMatrix θ i * x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HahnSeries.coeff_sum,
    Matrix.map_apply, coeffMatrix]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (-1 : ℤ) = i + -(i + 1) by ring, HahnSeries.coeff_mul_single_add]

/-- **The symbol as a residue.** -/
theorem sum_coeff_mul_trace [NeZero N] {M : ℕ} {ℓ : LaurentSeries ℂ}
    (hℓ : ∀ k < -(M : ℤ), ℓ.coeff k = 0) {θ : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hθ : Matrix.trace θ = 0) (hθ' : ∀ i j, VanishesBelow 0 (θ i j)) :
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ℓ.coeff (-1 - i - j) *
      ∑ a, Matrix.trace (coeffMatrix θ i * (slBasis N a).1) * Matrix.trace (coeffMatrix θ j *
        ((slTraceForm N).dualBasis SpecialLinear.traceForm_nondegenerate (slBasis N) a).1) =
          (ℓ * Matrix.trace (θ * θ)).coeff (-1) := by
  have h1 : ∀ j, Matrix.trace (coeffMatrix θ j) = 0 := fun j => by
    have h2 := congrArg (fun f : LaurentSeries ℂ => f.coeff j) hθ
    simpa only [Matrix.trace, Matrix.diag_apply, HahnSeries.coeff_sum, HahnSeries.coeff_zero,
      coeffMatrix, Matrix.map_apply] using h2
  have h2 : ∀ i j, ∑ a, Matrix.trace (coeffMatrix θ i * (slBasis N a).1) *
      Matrix.trace (coeffMatrix θ j * ((slTraceForm N).dualBasis
        SpecialLinear.traceForm_nondegenerate (slBasis N) a).1) =
          Matrix.trace (coeffMatrix θ i * coeffMatrix θ j) := fun i j =>
    sum_trace_mul_trace _ ⟨_, h1 j⟩
  have h3 : (ℓ * Matrix.trace (θ * θ)).coeff (-1) = ∑ k, ∑ l, ∑ i ∈ Finset.range M,
      ∑ j ∈ Finset.range M, ℓ.coeff (-1 - i - j) * ((θ k l).coeff i * (θ l k).coeff j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
      HahnSeries.coeff_sum, coeff_mul_mul hℓ (hθ' _ _) (hθ' _ _)]
  simp only [h2]
  rw [h3]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, coeffMatrix, Matrix.map_apply,
    Finset.mul_sum]
  simp only [Finset.sum_comm (s := Finset.range M) (t := Finset.univ)]

/-- The expansion of a monomial matrix. -/
theorem isMatrixExpansion_single (n : ℤ) (x : Matrix (Fin N) (Fin N) ℂ) :
    IsMatrixExpansion (x.map fun c => HahnSeries.single n c) fun s => s ^ n • x := fun i j =>
  .of_forall fun s => by
    have h1 := hasSum_single (f := fun k : ℤ => (HahnSeries.single n (x i j)).coeff k * s ^ k) n
      fun k hk => by rw [HahnSeries.coeff_single_of_ne hk, zero_mul]
    rw [HahnSeries.coeff_single_same, mul_comm] at h1
    exact h1

end LaszloHitchin
