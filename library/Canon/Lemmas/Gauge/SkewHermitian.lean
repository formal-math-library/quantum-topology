/-
Diagonalisation of skew-Hermitian matrices and their exponentials.
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Skew-Hermitian matrices and their exponentials

A skew-Hermitian complex matrix `X` is unitarily diagonalisable with purely imaginary
eigenvalues: `X = U * diagonal (i d) * star U` with `U` unitary and `d` real.  This file records
that decomposition and reads off from it the exponential, the trace and the trace of the square
of `X`.  It also shows that the complex span of a set of skew-Hermitian matrices has the
complex dimension that the real span has as a real space: the complex span is the
complexification.
-/

open Matrix NormedSpace

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A skew-Hermitian matrix is unitarily conjugate to a diagonal matrix with purely imaginary
entries. -/
theorem exists_unitary_diagonal_of_skewHermitian {X : Matrix n n ℂ} (hX : Xᴴ = -X) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), U ∈ unitaryGroup n ℂ ∧
      X = U * diagonal (fun j => Complex.I * (d j : ℂ)) * star U := by
  have hH : ((-Complex.I) • X).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hX]
    simp
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, hH.eigenvectorUnitary.2, ?_⟩
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hX' : X = Complex.I • ((-Complex.I) • X) := by
    rw [smul_smul]
    simp
  have hD : (diagonal fun j => Complex.I * (hH.eigenvalues j : ℂ)) =
      Complex.I • diagonal (RCLike.ofReal ∘ hH.eigenvalues : n → ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  calc X = Complex.I • ((-Complex.I) • X) := hX'
    _ = Complex.I • ((hH.eigenvectorUnitary : Matrix n n ℂ) *
          diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
          star (hH.eigenvectorUnitary : Matrix n n ℂ)) := congrArg _ h
    _ = _ := by rw [hD, Matrix.mul_smul, Matrix.smul_mul]

/-- The exponential of a unitary conjugate of a diagonal matrix. -/
theorem exp_unitary_mul_diagonal_mul_star {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (v : n → ℂ) :
    NormedSpace.exp (U * diagonal v * star U) =
      U * diagonal (fun j => Complex.exp (v j)) * star U := by
  have hU' : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU'
  have hunit : IsUnit U := IsUnit.of_mul_eq_one _ hU'
  have := Matrix.exp_conj U (diagonal v) hunit
  rw [hinv] at this
  rw [this, Matrix.exp_diagonal, Pi.exp_def]
  simp only [Complex.exp_eq_exp_ℂ]

/-- The trace of a unitary conjugate. -/
theorem trace_unitary_mul_mul_star {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (D : Matrix n n ℂ) : (U * D * star U).trace = D.trace := by
  have hU' : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]

/-- The determinant of a unitary conjugate. -/
theorem det_unitary_mul_mul_star {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (D : Matrix n n ℂ) : (U * D * star U).det = D.det := by
  have hU' : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU', Matrix.det_one,
    one_mul]

/-- The square of a unitary conjugate. -/
theorem unitary_mul_mul_star_mul_self {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (D : Matrix n n ℂ) : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
  have hU' : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  calc (U * D * star U) * (U * D * star U) = U * D * (star U * U) * D * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (D * D) * star U := by rw [hU', Matrix.mul_one, Matrix.mul_assoc U D D]

/-- A unitary conjugate is the identity only if the matrix is. -/
theorem unitary_mul_mul_star_eq_one_iff {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (D : Matrix n n ℂ) : U * D * star U = 1 ↔ D = 1 := by
  have hU' : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hU'' : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  constructor
  · intro h
    have : star U * (U * D * star U) * U = star U * 1 * U := by rw [h]
    simpa [Matrix.mul_assoc, hU', ← Matrix.mul_assoc (star U) U, hU'] using this
  · rintro rfl
    rw [Matrix.mul_one, hU'']

omit [Fintype n] [DecidableEq n] in
/-- Real linear combinations of skew-Hermitian matrices are skew-Hermitian. -/
theorem conjTranspose_eq_neg_of_mem_span_real {S : Set (Matrix n n ℂ)}
    (hS : ∀ X ∈ S, Xᴴ = -X) {X : Matrix n n ℂ} (hX : X ∈ Submodule.span ℝ S) : Xᴴ = -X := by
  induction hX using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => rw [conjTranspose_add, hx, hy, neg_add]
  | smul a x _ hx =>
    rw [conjTranspose_smul, hx, smul_neg]
    simp

/-- The complex span of a set of skew-Hermitian matrices is the complexification of its real
span: the real dimension of the real span is the complex dimension of the complex span. -/
theorem finrank_span_real_eq_finrank_span_complex {S : Set (Matrix n n ℂ)}
    (hS : ∀ X ∈ S, Xᴴ = -X) :
    Module.finrank ℝ (Submodule.span ℝ S) = Module.finrank ℂ (Submodule.span ℂ S) := by
  classical
  set L : Submodule ℝ (Matrix n n ℂ) := Submodule.span ℝ S with hL
  set W : Submodule ℂ (Matrix n n ℂ) := Submodule.span ℂ S with hW
  let J : Matrix n n ℂ ≃ₗ[ℝ] Matrix n n ℂ :=
    (LinearEquiv.smulOfNeZero ℂ (Matrix n n ℂ) Complex.I Complex.I_ne_zero).restrictScalars ℝ
  have hJ : ∀ x, J x = Complex.I • x := fun x => rfl
  have hinf : L ⊓ L.map (J : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, y, hy, rfl⟩
    have h1 := conjTranspose_eq_neg_of_mem_span_real hS hx
    have h2 := conjTranspose_eq_neg_of_mem_span_real hS hy
    have h3 : (Complex.I • y)ᴴ = Complex.I • y := by
      rw [conjTranspose_smul, h2]; simp
    have h4 : Complex.I • y = 0 := by
      have h5 : (Complex.I • y)ᴴ = -(Complex.I • y) := h1
      rw [h3] at h5
      have h6 : (2 : ℂ) • (Complex.I • y) = 0 := by
        rw [two_smul]; nth_rewrite 1 [h5]; simp
      exact (smul_eq_zero.mp h6).resolve_left two_ne_zero
    simp [hJ, h4]
  have hsup : W.restrictScalars ℝ = L ⊔ L.map (J : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) := by
    apply le_antisymm
    · have hclosed : ∀ (c : ℂ) (x : Matrix n n ℂ),
          x ∈ L ⊔ L.map (J : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) →
          c • x ∈ L ⊔ L.map (J : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) := by
        intro c x hx
        obtain ⟨u, hu, w, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
        have : c • (u + Complex.I • v) =
            (c.re • u - c.im • v) + Complex.I • (c.im • u + c.re • v) := by
          ext i j
          apply Complex.ext <;> simp <;> ring
        change c • (u + Complex.I • v) ∈ _
        rw [this]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (L.sub_mem (L.smul_mem _ hu) (L.smul_mem _ hv)))
          (Submodule.mem_sup_right ⟨c.im • u + c.re • v,
            L.add_mem (L.smul_mem _ hu) (L.smul_mem _ hv), rfl⟩)
      intro x (hx : x ∈ W)
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.mem_sup_left (Submodule.subset_span hx)
      | zero => exact Submodule.zero_mem _
      | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
      | smul c x _ ihx => exact hclosed c x ihx
    · refine sup_le ?_ ?_
      · exact Submodule.span_le.mpr fun x hx => Submodule.subset_span (s := S) hx
      · rintro x ⟨y, hy, rfl⟩
        have hyW : y ∈ W.restrictScalars ℝ :=
          (Submodule.span_le (p := W.restrictScalars ℝ)).mpr
            (fun x hx => Submodule.subset_span (s := S) hx) hy
        exact W.smul_mem Complex.I hyW
  have h1 : Module.finrank ℝ (W.restrictScalars ℝ) = 2 * Module.finrank ℂ W := by
    rw [← finrank_real_of_complex W]
    rfl
  have h2 : Module.finrank ℝ (L.map (J : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ)) =
      Module.finrank ℝ L :=
    LinearEquiv.finrank_map_eq J L
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq L
    (L.map (J : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ))
  rw [hinf, ← hsup, h1, h2, finrank_bot] at h3
  omega

end Gauge
