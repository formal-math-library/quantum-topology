import Canon.Geometry.Manifold.LieGroup.TangentLieBialgebra
import Canon.Lemmas.Algebra.Lie.Bialgebra.OfAbelian
import Canon.Lemmas.Manifold.ExistsMFDerivEq

/-!
# The tangent Lie bialgebra of a Poisson–Lie group is unique

The function `η : G → 𝔤 ⊗ 𝔤` that gives a bracket on `C^∞(G)` in the right-invariant
trivialisation is determined by the bracket, because the differentials of smooth functions at a
point exhaust the cotangent space and the right translation identifies the tangent space with the
Lie algebra. Hence a Poisson–Lie group has at most one tangent Lie bialgebra.
-/

open scoped Manifold ContDiff TensorProduct LieGroup

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] [T2Space G]

/-- An element of the tensor square of a finite-dimensional real vector space which pairs to zero
with every pure tensor of two linear functionals is zero. -/
private theorem eq_zero_of_forall_dualDistrib {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (t : V ⊗[ℝ] V)
    (h : ∀ α β : Module.Dual ℝ V, TensorProduct.dualDistrib ℝ V V (α ⊗ₜ β) t = 0) : t = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ t]
  intro f
  obtain ⟨s, rfl⟩ := (TensorProduct.dualDistribEquiv ℝ V V).surjective f
  change TensorProduct.dualDistrib ℝ V V s t = 0
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul α β => exact h α β
  | add s₁ s₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  [T2Space G] in
/-- The derivative at `x` of the right translation by `x⁻¹` is a left inverse of the derivative at
the identity of the right translation by `x`. -/
private theorem mfderiv_mul_right_inv_mfderiv_mul_right (x : G)
    (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x⁻¹) x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v) = v := by
  have hM : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : ∀ y z : G, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * y) z := fun y z =>
    (contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt.mdifferentiableAt hM
  have A : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun a : G => a * x⁻¹) ∘ fun a : G => a * x) 1 =
      ContinuousLinearMap.id ℝ _ := by
    have : ((fun a : G => a * x⁻¹) ∘ fun a : G => a * x) = id := by
      ext a
      simp only [Function.comp_apply, mul_inv_cancel_right, id_eq]
    rw [this, id_eq, mfderiv_id]
  rw [mfderiv_comp (I' := 𝓘(ℝ, E)) _ (hd _ _) (hd _ _), one_mul] at A
  exact congrArg (fun L => L v) A

omit [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] in
set_option backward.isDefEq.respectTransparency false in
/-- Every linear functional on the Lie algebra is the differential at `x` of a smooth function,
carried to the identity by the right translation by `x`. -/
private theorem exists_forall_eq_mfderiv_mfderiv_mul_right (x : G)
    (α : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    ∃ φ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯, ∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v) := by
  let σ : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x⁻¹) x
  let α' : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((α : E →ₗ[ℝ] ℝ) ∘ₗ σ.toLinearMap)
  obtain ⟨φ, hφ⟩ := Manifold.exists_contMDiffMap_mfderiv_eq x α'
  refine ⟨φ, fun v => ?_⟩
  rw [hφ]
  exact (congrArg α (mfderiv_mul_right_inv_mfderiv_mul_right x v)).symm

omit [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] in
/-- An element `t` of `𝔤 ⊗ 𝔤` with `⟨α ⊗ β, t⟩ = 0` whenever `α = dφ_x ∘ ρ_x` and
`β = dψ_x ∘ ρ_x` for smooth functions `φ`, `ψ` is zero; here `ρ_x` is the derivative at the
identity of the right translation by `x`. -/
theorem eq_zero_of_forall_dualDistrib_mfderiv_eq_zero (x : G)
    (t : GroupLieAlgebra 𝓘(ℝ, E) G ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)
    (ht : ∀ (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
      (∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      (∀ v, β v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) t = 0) :
    t = 0 := by
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := ‹FiniteDimensional ℝ E›
  refine eq_zero_of_forall_dualDistrib t fun α β => ?_
  obtain ⟨φ, hφ⟩ := exists_forall_eq_mfderiv_mfderiv_mul_right x α
  obtain ⟨ψ, hψ⟩ := exists_forall_eq_mfderiv_mfderiv_mul_right x β
  exact ht φ ψ α β hφ hψ

/-- A Poisson–Lie group has at most one tangent Lie bialgebra. -/
theorem IsTangentLieBialgebra.eq {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B B' : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (h : IsTangentLieBialgebra P B)
    (h' : IsTangentLieBialgebra P B') : B = B' := by
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := ‹FiniteDimensional ℝ E›
  obtain ⟨-, η, -, hη, hB⟩ := h
  obtain ⟨-, η', -, hη', hB'⟩ := h'
  have hηη' : η = η' := by
    funext x
    refine sub_eq_zero.1 (eq_zero_of_forall_dualDistrib_mfderiv_eq_zero x _
      fun φ ψ α β hα hβ => ?_)
    rw [map_sub, ← hη φ ψ x α β hα hβ, ← hη' φ ψ x α β hα hβ, sub_self]
  subst hηη'
  refine LieBialgebra.ext_cobracket (LinearMap.ext fun X => ?_)
  refine sub_eq_zero.1 (eq_zero_of_forall_dualDistrib _ fun α β => ?_)
  rw [map_sub]
  exact sub_eq_zero.2 ((hB α β X).trans (hB' α β X).symm)

end LieGroup
