import Canon.Lemmas.LieGroup.TangentLieBialgebraUnique
import Canon.Lemmas.LieGroup.UnitsComplex.LogPoisson

/-!
# The tangent Lie bialgebra of `ℂˣ` with the bracket `log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)`

The group `ℂˣ` with the bracket `{φ, ψ} = log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)`, where
`D_v φ (z) = dφ_z(z v)`, is a Poisson–Lie group. In the right-invariant trivialisation the bracket
is given by `η(z) = log |z| • (1 ⊗ i - i ⊗ 1)`, so its tangent Lie bialgebra is the abelian Lie
algebra `ℂ` with the cocommutator `δ(X) = Re X • (1 ⊗ i - i ⊗ 1)`, and this is the only one.
The bracket with constant coefficient does not vanish at the identity, so it has no tangent Lie
bialgebra.
-/

open scoped Manifold ContDiff TensorProduct LieGroup

namespace LieGroup

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]

/-- The Poisson bracket of a Poisson–Lie group vanishes at the identity. -/
theorem IsTangentLieBialgebra.bracket_one {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (h : IsTangentLieBialgebra P B)
    (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) : P.bracket φ ψ 1 = 0 := by
  have hL : ∀ χ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯, χ.comp (𝑳 𝓘(ℝ, E) (1 : G)) = χ := fun χ =>
    ContMDiffMap.ext fun x => by rw [ContMDiffMap.comp_apply, L_apply, one_mul]
  have hR : ∀ χ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯, χ.comp (𝑹 𝓘(ℝ, E) (1 : G)) = χ := fun χ =>
    ContMDiffMap.ext fun x => by rw [ContMDiffMap.comp_apply, R_apply, mul_one]
  have h1 := h.1 φ ψ 1 1
  rw [hL, hL, hR, hR, mul_one] at h1
  linarith

/-- A Lie group with the zero bracket is a Poisson–Lie group, and the zero cocommutator gives its
tangent Lie bialgebra. -/
theorem isTangentLieBialgebra_of_bracket_eq_zero {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (hP : P.bracket = 0)
    (hB : B.cobracket = 0) : IsTangentLieBialgebra P B := by
  refine ⟨fun φ ψ x y => ?_, fun _ => 0, fun α β => ?_, fun φ ψ x α β _ _ => ?_,
    fun α β X => ?_⟩
  · simp only [hP, LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply, add_zero]
  · simp only [map_zero]
    exact contMDiff_const
  · simp only [hP, LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply, map_zero]
  · have h0 : (fun _ : G => TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β)
        (0 : GroupLieAlgebra 𝓘(ℝ, E) G ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)) = fun _ => (0 : ℝ) :=
      funext fun _ => map_zero _
    rw [hB, LinearMap.zero_apply, map_zero, h0, mfderiv_const]
    rfl

end General

namespace UnitsComplex

/-- The abelian Lie algebra `ℂ` with the cocommutator `δ(X) = Re X • (1 ⊗ i - i ⊗ 1)` is the
tangent Lie bialgebra of `ℂˣ` with the bracket `log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)`. -/
theorem isTangentLieBialgebra_logPoisson : IsTangentLieBialgebra logPoisson logBialgebra :=
  ⟨logPoisson_bracket_mul, logTensor, contMDiff_dualDistrib_logTensor,
    fun _ _ _ _ _ hα hβ => logPoisson_bracket_eq_dualDistrib_logTensor hα hβ,
    fun α β X => (mfderiv_dualDistrib_logTensor_one α β X).symm⟩

/-- The Lie bialgebra `(ℂ, δ(X) = Re X • (1 ⊗ i - i ⊗ 1))` is the only tangent Lie bialgebra of
`ℂˣ` with the bracket `log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)`. -/
theorem isTangentLieBialgebra_logPoisson_iff (B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)) :
    IsTangentLieBialgebra logPoisson B ↔ B = logBialgebra :=
  ⟨fun h => h.eq isTangentLieBialgebra_logPoisson, fun h => h ▸ isTangentLieBialgebra_logPoisson⟩

/-- The bracket `D₁ φ · D_i ψ - D_i φ · D₁ ψ` on `C^∞(ℂˣ)`, with constant coefficient, does not
vanish at the identity, so no Lie bialgebra is tangent to it. -/
theorem not_isTangentLieBialgebra_constPoisson (B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)) :
    ¬ IsTangentLieBialgebra constPoisson B := fun h =>
  one_ne_zero ((constPoisson_bracket_reVal_imVal_one).symm.trans (h.bracket_one reVal imVal))

end UnitsComplex

end LieGroup
