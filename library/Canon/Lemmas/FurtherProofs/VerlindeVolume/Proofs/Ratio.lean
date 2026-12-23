/-
The Gaussian integrals of a compact form over its Lie algebra and over its torus.
-/
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Determinant
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.FactorConstant
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.GroupGaussian
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.TorusGaussian

/-!
# The ratio of the Gaussian integrals

For a simply connected compact form of `ℂ ⊗ V` the Gaussian integral of the trace form over the real
Lie algebra `V`, in an orthonormal basis of the normalised inner product, is the volume of the group
times that over the torus divided by the order of the Weyl group.

## Main results

* `FurtherProofs.VerlindeVolume.exists_gaussian_ratio`
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup Finset MeasureTheory
open KTheory KTheory.ConjugationTwisting
open scoped Matrix Matrix.Norms.L2Operator Real TensorProduct DirectSum

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- **The ratio of the Gaussian integrals** over the Lie algebra and over the torus. -/
theorem exists_gaussian_ratio {V : Type} [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V]
    [IsKilling ℂ (ℂ ⊗[ℝ] V)] {n : Type*} [Fintype n] [DecidableEq n]
    {K : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : ℂ ⊗[ℝ] V →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ) {f : V →ₗ[ℝ] Matrix n n ℂ}
    (hf : ∀ x, φ (1 ⊗ₜ x) = f x) (hskew : ∀ x, (f x)ᴴ = -f x) (hinj : Function.Injective f)
    {B : LinearMap.BilinForm ℝ V} {ν : Type*} [Fintype ν] [DecidableEq ν] (v : Basis ν ℝ V)
    (he : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
    {H₀ : LieSubalgebra ℂ (ℂ ⊗[ℝ] V)} (hB : H₀.IsLongRootNormalized (-(B.baseChange ℂ))) :
    ∃ (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] V)) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H (ℂ ⊗[ℝ] V)) (b : (rootSystem H).Base) (J : Type)
      (_ : Fintype J) (I : J → Type) (_ : ∀ j, Fintype (I j)) (_ : ∀ j, DecidableEq (I j))
      (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support)
      (h : IsAdaptedDecomposition K φ H b C e),
      Nonempty ((ℂ ⊗[ℝ] V) ≃ₗ⁅ℂ⁆ ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ∧
      0 < ∫ x : ν → ℝ, Real.exp (-traceNorm (f (v.equivFun.symm x))) ∧
      0 < ∫ y : (Σ j, I j) → ℝ, Real.exp (-traceNorm (torusCLM φ e y)) *
        ∏ j, (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
          2 * π * ∑ i, ((C j).toWeight β i : ℝ) * y ⟨j, i⟩) ^ 2 ∧
      (Fintype.card ν = ∑ j, (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard) →
        ∫ x : ν → ℝ, Real.exp (-traceNorm (f (v.equivFun.symm x))) =
          (∏ j, (2 * π) ^ (Fintype.card (I j) + (C j).positiveRoots.ncard) *
            √(((C j).cartan.det : ℝ) * ∏ i, ((C j).rootNorm (C j).highestRoot : ℝ) /
              (2 * ((C j).d i : ℝ))) /
            ∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
              (2 * ((C j).form β (C j).rho : ℝ) / ((C j).rootNorm (C j).highestRoot : ℝ))) *
          ((∏ j, (Nat.card (C j).weylGroup : ℝ))⁻¹ *
            ∫ y : (Σ j, I j) → ℝ, Real.exp (-traceNorm (torusCLM φ e y)) *
              ∏ j, (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
                2 * π * ∑ i, ((C j).toWeight β i : ℝ) * y ⟨j, i⟩) ^ 2)) := by
  obtain ⟨H, hH, hHt, b, J, _, I, _, _, C, e, t, hψ, h, ht, hsame, hother, hdet⟩ :=
    exists_scales hG (v.baseChange ℂ) hB
  obtain ⟨D, hD, hDdet, hint⟩ := exists_integral_exp_neg_traceNorm v hskew hinj hf
  have hΘ : ∀ j, (0 : ℝ) < ((C j).rootNorm (C j).highestRoot : ℝ) := fun j => Int.cast_pos.2
    ((C j).rootNorm_pos_of_mem_roots
      ((h.isFiniteType j).isGreatest_highestRoot (h.isIndecomposable j)).1)
  have ht' : ∀ j, 0 < t j * ((C j).rootNorm (C j).highestRoot : ℝ) / 2 := fun j =>
    half_pos (mul_pos (ht j) (hΘ j))
  have htorus := integral_torus_gaussian hG h ht' hsame hother
  refine ⟨H, hH, hHt, b, J, inferInstance, I, inferInstance, inferInstance, C, e, h, hψ, ?_,
    ?_, fun hcard => ?_⟩
  · rw [hint]
    positivity
  · rw [htorus]
    refine prod_pos fun j _ => ?_
    have h1 := prod_form_pos (x := (C j).rho) (h.isFiniteType j) fun _ => Int.one_pos
    have h2 : (0 : ℝ) < ((C j).cartan.det : ℝ) := Int.cast_pos.2 (h.isFiniteType j).det_cartan_pos
    have h3 : 0 < ∏ i, ((C j).d i : ℝ) := prod_pos fun i _ => Nat.cast_pos.2 ((C j).d_pos i)
    have h4 : (0 : ℝ) < (Nat.card (C j).weylGroup : ℝ) := by
      have := (h.isFiniteType j).finite_weylGroup
      exact Nat.cast_pos.2 Nat.card_pos
    have h5 := ht' j
    positivity
  · have hκ : LinearMap.BilinForm.toMatrix (v.baseChange ℂ) (-(B.baseChange ℂ)) = -1 := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, Basis.baseChange_apply, Basis.baseChange_apply,
        LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.BilinForm.baseChange_tmul, he,
        Matrix.neg_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    have hD' : D = ∏ j, t j ^ (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard) := by
      rw [Matrix.det_neg, hdet, hκ, Matrix.det_neg, Matrix.det_one, mul_one, mul_left_comm,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one] at hDdet
      exact (Complex.ofReal_inj.1 hDdet).symm
    rw [hint, hcard, ← prod_pow_eq_pow_sum, hD',
      Real.sqrt_prod _ fun j _ => pow_nonneg (ht j).le _, ← prod_div_distrib, htorus,
      ← prod_inv_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [sqrt_pow_eq (ht j).le]
    exact gaussian_ratio_eq (h.isFiniteType j) (h.isIndecomposable j) (ht j)

end FurtherProofs.VerlindeVolume

end
