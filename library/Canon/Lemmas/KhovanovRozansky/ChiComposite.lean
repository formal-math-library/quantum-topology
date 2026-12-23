import Canon.Lemmas.KhovanovRozansky.ChiConstantTerm
import Canon.Lemmas.KhovanovRozansky.CrossingRoot

/-!
# The composite `χ₁ χ₀` determines the scalar of the maps of a crossing

For `n ≥ 2`, and marks `x₁`, `x₄` of one arc of the oriented resolution of a crossing that are
different from the marks `x₂`, `x₃` of the other arc, the multiplication by a non-zero rational
multiple of `x₁ - x₃` on the factorization `C(Γ⁰)` is not null-homotopic: under `x₁, x₄ ↦ ε` and
`x₂, x₃ ↦ 0` the differential becomes zero over the dual numbers, and `x₁ - x₃` becomes `ε`.
So `c χ₁ χ₀` is homotopic to the multiplication by `x₁ - x₃` for no rational number `c ≠ 1`.
-/

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

/-- For `n ≥ 2` the quotient `(xⁿ⁺¹ - yⁿ⁺¹) / (x - y)` vanishes at `x = y = a` when `a² = 0`. -/
theorem arcPoly_self_eq_zero {A : Type*} [CommRing A] {n : ℕ} (hn : 2 ≤ n) {a : A}
    (ha : a ^ 2 = 0) : arcPoly n a a = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  exact pow_eq_zero_of_le hn ha

/-- If `f` is homotopic to the multiplication by `p` and `c f` is too, then the multiplication by
`(c - 1) p` is null-homotopic. -/
theorem sub_one_mul_smul_id_eq_comp_add_comp {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {f d h k : V →ₗ[R] V} {c p : R}
    (hk : f - p • LinearMap.id = k ∘ₗ d + d ∘ₗ k)
    (hh : c • f - p • LinearMap.id = h ∘ₗ d + d ∘ₗ h) :
    ((c - 1) * p) • LinearMap.id = (h - c • k) ∘ₗ d + d ∘ₗ (h - c • k) := by
  have e : (h - c • k) ∘ₗ d + d ∘ₗ (h - c • k)
      = (h ∘ₗ d + d ∘ₗ h) - c • (k ∘ₗ d + d ∘ₗ k) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
    module
  rw [e, ← hk, ← hh]
  module

variable {ι : Type} {n : ℕ} {i₁ i₂ i₃ i₄ : ι}

/-- For `n ≥ 2` and marks `x₁`, `x₄` different from `x₂`, `x₃`, the multiplication by a non-zero
rational multiple of `x₁ - x₃` on `C(Γ⁰)` is not of the form `h d + d h`. -/
theorem smul_id_ne_comp_add_comp (hn : 2 ≤ n) (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₄₂ : i₄ ≠ i₂)
    (h₄₃ : i₄ ≠ i₃) {c : ℚ} (hc : c ≠ 0)
    (h : (resolutionZero n i₁ i₂ i₃ i₄).carrier
      →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier) :
    (C c * (X i₁ - X i₃) : MvPolynomial ι ℚ) • LinearMap.id
      ≠ h ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d + (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ h := by
  classical
  intro e
  let f : ι → DualNumber ℚ := fun i => if i = i₁ ∨ i = i₄ then DualNumber.eps else 0
  have h1 : f i₁ = DualNumber.eps := if_pos (Or.inl rfl)
  have h4 : f i₄ = DualNumber.eps := if_pos (Or.inr rfl)
  have h2 : f i₂ = 0 := if_neg (not_or.mpr ⟨h₁₂.symm, h₄₂.symm⟩)
  have h3 : f i₃ = 0 := if_neg (not_or.mpr ⟨h₁₃.symm, h₄₃.symm⟩)
  have hD : (Matrix.fromBlocks 0
      (resolutionZeroMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).2
      (resolutionZeroMatrices n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)).1 0).map
      (aeval f : MvPolynomial ι ℚ →ₐ[ℚ] DualNumber ℚ).toRingHom = 0 := by
    have hε := arcPoly_self_eq_zero hn (a := (DualNumber.eps : DualNumber ℚ)) (by simp [pow_two])
    have h0 := arcPoly_self_eq_zero hn (a := (0 : DualNumber ℚ)) (by simp)
    simp only [arcPoly] at hε h0
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [resolutionZeroMatrices, arcPoly, h1, h2, h3, h4, hε, h0]
  have hU := map_eq_zero_of_toLin'_eq_comp_add_comp
    (aeval f : MvPolynomial ι ℚ →ₐ[ℚ] DualNumber ℚ).toRingHom hD hD h
    (U := (C c * (X i₁ - X i₃) : MvPolynomial ι ℚ) • 1)
    (by rw [map_smul, Matrix.toLin'_one]; exact e)
  have h5 := congrArg TrivSqZeroExt.snd (congrFun (congrFun hU (Sum.inl 0)) (Sum.inl 0))
  simp [h1, h3] at h5
  exact hc h5

/-- For `n ≥ 2` and marks `x₁`, `x₄` different from `x₂`, `x₃`, the multiple `c χ₁ χ₀` by a
rational number `c ≠ 1` is not homotopic to the multiplication by `x₁ - x₃` on `C(Γ⁰)`. -/
theorem smul_chiOne_comp_chiZero_sub_ne (hn : 2 ≤ n) (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃)
    (h₄₂ : i₄ ≠ i₂) (h₄₃ : i₄ ≠ i₃) {c : ℚ} (hc : c ≠ 1)
    (h : (resolutionZero n i₁ i₂ i₃ i₄).carrier
      →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier) :
    (C c : MvPolynomial ι ℚ) • ((chiOneB n 0 i₁ i₂ i₃ i₄).1 ∘ₗ (chiZeroB n 0 i₁ i₂ i₃ i₄).1)
        - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id
      ≠ h ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d + (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ h := by
  intro e
  refine smul_id_ne_comp_add_comp hn h₁₂ h₁₃ h₄₂ h₄₃ (sub_ne_zero.mpr hc)
    (h - (C c : MvPolynomial ι ℚ) • chiHomotopyZero n i₁ i₂ i₃ i₄) ?_
  rw [C_sub, C_1]
  exact sub_one_mul_smul_id_eq_comp_add_comp (chiOne_comp_chiZero_sub_smul n i₁ i₂ i₃ i₄) e

end KhovanovRozansky
