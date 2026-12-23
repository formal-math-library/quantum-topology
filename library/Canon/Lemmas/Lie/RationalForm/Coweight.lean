import Canon.Lemmas.Lie.RationalForm.Basic

/-!
# The principal coweight

Since the Cartan matrix of a `LieAlgebra.Basis` is non-degenerate, there is a rational
combination `ρ` of the `h i` with `⁅ρ, e i⁆ = e i` and `⁅ρ, f i⁆ = -f i` for all `i`.
-/

namespace LieAlgebra.Basis

variable {k : Type*} [CommRing k] {I : Type*} [Finite I]
  {g : Type*} [LieRing g] [LieAlgebra k g] [LieAlgebra ℚ g]
  {H : LieSubalgebra k g}

/-- **The principal coweight.**  For Chevalley generators `e i`, `f i`, `h i` of a Lie algebra
that is also a Lie algebra over `ℚ`, some rational combination `ρ` of the `h i` acts on every
`e i` by `1` and on every `f i` by `-1`: its coefficients solve the linear system of the Cartan
matrix, which is invertible over `ℚ`. -/
theorem exists_principal_coweight (b : Basis I H) :
    ∃ ρ ∈ Submodule.span ℚ (Set.range b.h),
      (∀ i, ⁅ρ, b.e i⁆ = b.e i) ∧ ∀ i, ⁅ρ, b.f i⁆ = -b.f i := by
  classical
  have := Fintype.ofFinite I
  set A : Matrix I I ℚ := b.A.map (Int.cast : ℤ → ℚ) with hA
  have hdet : A.det ≠ 0 := by
    have h1 : b.A.det ≠ 0 := Matrix.nondegenerate_iff_det_ne_zero.1 b.nondegen
    have h2 : A.det = (b.A.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) b.A).symm
    rw [h2]
    exact_mod_cast h1
  set c : I → ℚ := A⁻¹.mulVec 1 with hc
  have hAc : ∀ i, ∑ j, c j * (b.A i j : ℚ) = 1 := by
    intro i
    have h : A.mulVec c i = 1 := by
      rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
        Matrix.one_mulVec, Pi.one_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨∑ j, c j • b.h j, Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), fun i => ?_, fun i => ?_⟩
  · rw [sum_lie]
    calc ∑ j, ⁅c j • b.h j, b.e i⁆ = ∑ j, (c j * (b.A i j : ℚ)) • b.e i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_lie, b.lie_h_e, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
      _ = b.e i := by rw [← Finset.sum_smul, hAc, one_smul]
  · rw [sum_lie]
    calc ∑ j, ⁅c j • b.h j, b.f i⁆ = ∑ j, (-(c j * (b.A i j : ℚ))) • b.f i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_lie, b.lie_h_f, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_neg,
            mul_neg]
      _ = -b.f i := by
          rw [← Finset.sum_smul, Finset.sum_neg_distrib, hAc, neg_smul, one_smul]

end LieAlgebra.Basis
