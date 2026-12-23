import Canon.KhovanovRozansky.Crossing
import Canon.Lemmas.KhovanovRozansky.Degree
import Mathlib.Algebra.DualNumber

/-!
# Constant terms of homotopies between the resolutions of a crossing

For `n ≥ 2` every entry of the matrices of the differentials of the factorizations `C(Γ⁰)` and
`C(Γ¹)` of the two resolutions of a crossing is homogeneous of a positive degree, so it has no
constant term. Hence a linear map of the form `h d + d' h` between them is given by a matrix
without constant terms, and a homomorphism whose matrix has a constant term is not
null-homotopic. To first order, the multiplication by `x₁ - x₃` is not of this form either.
-/

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

variable {ι : Type}

/-- A polynomial that is homogeneous of a degree other than `0` has constant coefficient `0`. -/
theorem constantCoeff_eq_zero_of_hasDegree {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k)
    (hk : k ≠ 0) : constantCoeff p = 0 := by
  rw [constantCoeff_eq]
  exact hp.coeff_eq_zero 0 (by simpa using hk.symm)

/-- If a ring homomorphism `φ` sends every entry of the matrices `D`, `D'` of two endomorphisms
to zero, then it sends to zero every entry of a matrix `U` whose linear map is `h D + D' h` for a
linear map `h`. -/
theorem map_eq_zero_of_toLin'_eq_comp_add_comp {S : Type*} [CommRing S]
    (φ : MvPolynomial ι ℚ →+* S) {G H : Type} [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] {U : Matrix H G (MvPolynomial ι ℚ)}
    {D : Matrix G G (MvPolynomial ι ℚ)} {D' : Matrix H H (MvPolynomial ι ℚ)}
    (hD : D.map φ = 0) (hD' : D'.map φ = 0)
    (h : (G → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (H → MvPolynomial ι ℚ))
    (e : Matrix.toLin' U = h ∘ₗ Matrix.toLin' D + Matrix.toLin' D' ∘ₗ h) :
    U.map φ = 0 := by
  have e' : U = LinearMap.toMatrix' h * D + D' * LinearMap.toMatrix' h := by
    apply Matrix.toLin'.injective
    rw [e, map_add, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  have e'' := congrArg (fun M => M.map φ) e'
  simp only [Matrix.map_add φ (map_add _), Matrix.map_mul, hD, hD', Matrix.mul_zero,
    Matrix.zero_mul, add_zero] at e''
  exact e''

/-- If the matrices `D`, `D'` of two endomorphisms have no constant terms, then a matrix `U` whose
linear map is `h D + D' h` for a linear map `h` has no constant terms. -/
theorem map_constantCoeff_eq_zero_of_eq_comp_add_comp {G H : Type} [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] {U : Matrix H G (MvPolynomial ι ℚ)}
    {D : Matrix G G (MvPolynomial ι ℚ)} {D' : Matrix H H (MvPolynomial ι ℚ)}
    (hD : D.map constantCoeff = 0) (hD' : D'.map constantCoeff = 0)
    (h : (G → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (H → MvPolynomial ι ℚ))
    (e : Matrix.toLin' U = h ∘ₗ Matrix.toLin' D + Matrix.toLin' D' ∘ₗ h) :
    U.map constantCoeff = 0 :=
  map_eq_zero_of_toLin'_eq_comp_add_comp constantCoeff hD hD' h e

/-- For `n ≥ 1` the matrix of the differential of `C(Γ⁰)` has no constant terms. -/
theorem map_constantCoeff_resolutionZero {n : ℕ} (hn : 1 ≤ n) (i₁ i₂ i₃ i₄ : ι) :
    (Matrix.fromBlocks 0
      (resolutionZeroMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2
      (resolutionZeroMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0).map
        constantCoeff = 0 := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  ext (i | i) (j | j)
  · simp
  · refine constantCoeff_eq_zero_of_hasDegree
      (hasDegree_resolutionZeroMatrices_snd n i₁ i₂ i₃ i₄ i j) ?_
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · refine constantCoeff_eq_zero_of_hasDegree
      (hasDegree_resolutionZeroMatrices_fst n i₁ i₂ i₃ i₄ i j) ?_
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp

/-- For `n ≥ 2` the matrix of the differential of `C(Γ¹)` has no constant terms. -/
theorem map_constantCoeff_resolutionOne {n : ℕ} (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι) :
    (Matrix.fromBlocks 0
      (resolutionOneMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2
      (resolutionOneMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0).map
        constantCoeff = 0 := by
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  ext (i | i) (j | j)
  · simp
  · refine constantCoeff_eq_zero_of_hasDegree
      (hasDegree_resolutionOneMatrices_snd n i₁ i₂ i₃ i₄ i j) ?_
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · refine constantCoeff_eq_zero_of_hasDegree
      (hasDegree_resolutionOneMatrices_fst n i₁ i₂ i₃ i₄ i j) ?_
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp

/-- For `n = 2` and a crossing whose marks carry two variables `x = x₁ = x₄` and `y = x₂ = x₃`, a
polynomial `p` whose multiplication on the module of `C(Γ⁰)` is `h d + d h` for a linear map `h`
vanishes under `x ↦ ε`, `y ↦ 0` in the dual numbers `ℚ[ε]`: the entries `3 x²`, `3 y²` and `0` of
the differential do. In particular `p` is not a nonzero rational multiple of `x₁ - x₃ = x - y`. -/
theorem aeval_eps_eq_zero_of_smul_id_eq_comp_add_comp (p : MvPolynomial Bool ℚ)
    (h : (Fin 2 ⊕ Fin 2 → MvPolynomial Bool ℚ) →ₗ[MvPolynomial Bool ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial Bool ℚ))
    (e : p • LinearMap.id
      = h ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0
          (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).2
          (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).1 0)
        + Matrix.toLin' (Matrix.fromBlocks 0
          (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).2
          (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).1 0)
          ∘ₗ h) :
    aeval (fun b : Bool => if b then (DualNumber.eps : DualNumber ℚ) else 0) p = 0 := by
  set φ : MvPolynomial Bool ℚ →+* DualNumber ℚ :=
    (aeval (fun b : Bool => if b then (DualNumber.eps : DualNumber ℚ) else 0) :
      MvPolynomial Bool ℚ →ₐ[ℚ] DualNumber ℚ).toRingHom with hφ
  have hD : (Matrix.fromBlocks 0
      (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).2
      (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).1
      0).map φ = 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [hφ, resolutionZeroMatrices, arcPoly, Finset.sum_range_succ, pow_two]
  have e' : Matrix.toLin' (p • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial Bool ℚ)))
      = h ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0
          (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).2
          (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).1 0)
        + Matrix.toLin' (Matrix.fromBlocks 0
          (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).2
          (resolutionZeroMatrices 2 (X true : MvPolynomial Bool ℚ) (X false) (X false) (X true)).1 0)
          ∘ₗ h := by
    rw [map_smul, Matrix.toLin'_one]
    exact e
  have hU := map_eq_zero_of_toLin'_eq_comp_add_comp φ hD hD h e'
  have h0 := congrFun (congrFun hU (Sum.inl 0)) (Sum.inl 0)
  simpa [hφ] using h0

end KhovanovRozansky
