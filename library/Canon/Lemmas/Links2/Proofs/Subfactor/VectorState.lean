import Canon.Lemmas.Subfactor.BasicConstructionCommutant
import Canon.Published2.TracialConjugation

/-!
# The standard form at a cyclic tracial vector

Let `M` be a von Neumann algebra on a Hilbert space `K` with a cyclic tracial unit vector `Ω`. The
vector functional of `Ω` is an official tracial state on `M`, and its official Hilbert space `L²(M)`
is `K`, by the isometry that sends the class of an operator `x` to `x Ω`. The left and the right
multiplications and the conjugation of the proofs are the official ones.

## Main definitions and results

* `Published2.Links.Subfactor.vectorState`: the tracial state of a tracial unit vector.
* `Published2.Links.Subfactor.vectorEquiv`: the isometry of its Hilbert space with `K`.
* `vectorEquiv_leftMul`, `vectorEquiv_rightMul`, `vectorEquiv_conjugation`: it respects both actions
  of `M` and the conjugations.
-/

open scoped ComplexOrder InnerProductSpace
open TracialVector

noncomputable section

namespace Published2.Links.Subfactor

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra K} {Ω : K}

private theorem inner_star_mul_self (Ω : K) (x : K →L[ℂ] K) :
    ⟪Ω, (star x * x) Ω⟫_ℂ = ((‖x Ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The vector functional of a tracial unit vector of a von Neumann algebra as an official tracial
state of the algebra. -/
def vectorState (ht : IsTracial M Ω) (h1 : ‖Ω‖ = 1) : TracialState M.toStarSubalgebra where
  toLinearMap := (innerSL ℂ Ω).toLinearMap ∘ₗ evalAt M Ω
  nonneg a := (Complex.zero_le_real.2 (sq_nonneg _)).trans_eq (inner_star_mul_self Ω a).symm
  bounded a := ⟨‖(a : K →L[ℂ] K)‖ ^ 2, fun b ↦ by
    refine (inner_star_mul_self Ω (a * b)).trans_le (le_of_le_of_eq ?_
      (congrArg (_ * ·) (inner_star_mul_self Ω b).symm))
    rw [← Complex.ofReal_mul, Complex.real_le_real, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((a : K →L[ℂ] K).le_opNorm _) 2⟩
  map_one := (inner_self_eq_norm_sq_to_K Ω).trans (by simp [h1])
  map_mul_comm a b := ht a a.2 b b.2

variable (ht : IsTracial M Ω) (h1 : ‖Ω‖ = 1) (hc : IsCyclic M Ω)

@[simp]
theorem vectorState_apply (a : M.toStarSubalgebra) :
    vectorState ht h1 a = ⟪Ω, (a : K →L[ℂ] K) Ω⟫_ℂ :=
  rfl

/-- The official Hilbert space `L²(M)` of the vector functional of a cyclic tracial unit vector `Ω`
is the space on which `M` acts. -/
def vectorEquiv : (vectorState ht h1).L2 ≃ₗᵢ[ℂ] K :=
  (LinearEquiv.refl ℂ M.toStarSubalgebra).extendOfIsometry (vectorState ht h1).toL2 (evalAt M Ω)
    (vectorState ht h1).denseRange_toL2 hc.denseRange fun a ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
        (vectorState ht h1).norm_toL2_sq]
      exact (inner_star_mul_self Ω a).symm

/-- The isometry sends the class of an operator `x` of `M` to `x Ω`. -/
@[simp]
theorem vectorEquiv_toL2 (a : M.toStarSubalgebra) :
    vectorEquiv ht h1 hc ((vectorState ht h1).toL2 a) = (a : K →L[ℂ] K) Ω :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ a

/-- The official left multiplication by an operator of `M` is the operator itself. -/
theorem vectorEquiv_leftMul (a : M.toStarSubalgebra) (ξ : (vectorState ht h1).L2) :
    vectorEquiv ht h1 hc ((vectorState ht h1).leftMul a ξ) =
      (a : K →L[ℂ] K) (vectorEquiv ht h1 hc ξ) :=
  (vectorState ht h1).denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop))
    fun b ↦ by simp

/-- The right multiplication by an operator of `M` is the official one. -/
theorem vectorEquiv_rightMul (a : M.toStarSubalgebra) (ξ : (vectorState ht h1).L2) :
    vectorEquiv ht h1 hc (((vectorState ht h1).rightMul a).unop ξ) =
      rmul M Ω a (vectorEquiv ht h1 hc ξ) :=
  (vectorState ht h1).denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop))
    fun b ↦ by simp [rmul_apply hc ht.isBalanced a.2 b.2]

/-- **The conjugations agree.** For a von Neumann algebra with a cyclic tracial unit vector `Ω`, the
conjugation `x Ω ↦ x⋆ Ω` of the proofs is the official conjugation of `L²(M)`. -/
theorem vectorEquiv_conjugation (ξ : (vectorState ht h1).L2) :
    vectorEquiv ht h1 hc ((vectorState ht h1).conjugation ξ) =
      TracialVector.conjugation M Ω (vectorEquiv ht h1 hc ξ) :=
  (vectorState ht h1).denseRange_toL2.induction_on ξ
    (isClosed_eq ((vectorEquiv ht h1 hc).continuous.comp (vectorState ht h1).conjugation.continuous)
      ((TracialVector.conjugation M Ω).continuous.comp (vectorEquiv ht h1 hc).continuous))
    fun b ↦ by simp [conjugation_apply hc ht.isBalanced b.2]

end Published2.Links.Subfactor

end
