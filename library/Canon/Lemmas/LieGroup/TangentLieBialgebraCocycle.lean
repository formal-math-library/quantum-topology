import Canon.Lemmas.LieGroup.TangentLieBialgebraInfinitesimal

/-!
# The function `η` of a Poisson–Lie group is a cocycle for the adjoint action
-/

open scoped Manifold ContDiff TensorProduct LieGroup

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] [T2Space G]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] [T2Space G] in
/-- The chain rule for a map after a map of the manifold into itself, at a point whose image is
given. -/
theorem mfderiv_comp_apply_of_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] {g : G → M'} {F : G → G} {p z : G}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') g z)
    (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) F p) (hz : F p = z) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun a : G => g (F a)) p v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g z (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F p v) := by
  subst hz
  have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E')) p hg hF
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ F) p v = _
  rw [h]
  rfl

/-- The pairing of a pure tensor of functionals with the image of a tensor under a pair of
linear maps is the pairing of the composed functionals with the tensor. -/
private theorem dualDistrib_map {V : Type*} [AddCommGroup V] [Module ℝ V] (f g : V →ₗ[ℝ] V)
    (α β : Module.Dual ℝ V) (t : V ⊗[ℝ] V) :
    TensorProduct.dualDistrib ℝ V V (α ⊗ₜ β) (TensorProduct.map f g t) =
      TensorProduct.dualDistrib ℝ V V ((α ∘ₗ f) ⊗ₜ (β ∘ₗ g)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, TensorProduct.dualDistrib_apply, LinearMap.comp_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  [T2Space G] in
/-- Right translations: `d(φ ∘ R_y)_x ∘ ρ_x = dφ_{xy} ∘ ρ_{xy}`. -/
theorem mfderiv_comp_smoothRightMul_mfderiv_mul_right (φ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x y : G)
    (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (φ.comp (𝑹 𝓘(ℝ, E) y)) x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (x * y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * (x * y)) 1 v) := by
  rw [← mfderiv_comp_mul_right_one (φ.comp (𝑹 𝓘(ℝ, E) y)) x v,
    ← mfderiv_comp_mul_right_one φ (x * y) v]
  have e : (fun a : G => (φ.comp (𝑹 𝓘(ℝ, E) y)) (a * x)) = fun a : G => φ (a * (x * y)) := by
    funext a
    simp [mul_assoc]
  rw [e]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  [T2Space G] in
/-- Left translations: `d(φ ∘ L_x)_y ∘ ρ_y = dφ_{xy} ∘ ρ_{xy} ∘ Ad_x`, with `Ad_x` the derivative
at the identity of the conjugation `a ↦ x a x⁻¹`. -/
theorem mfderiv_comp_smoothLeftMul_mfderiv_mul_right (φ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x y : G)
    (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (φ.comp (𝑳 𝓘(ℝ, E) x)) y
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * y) 1 v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (x * y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * (x * y)) 1
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => x * a * x⁻¹) 1 v)) := by
  have hM : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun a : G => x * a * x⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun a : G => a * (x * y)) := contMDiff_mul_right
  have hcr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun a : G => x * a * x⁻¹ * (x * y)) :=
    hc.mul contMDiff_const
  rw [← mfderiv_comp_mul_right_one (φ.comp (𝑳 𝓘(ℝ, E) x)) y v,
    ← mfderiv_comp_apply_of_eq (g := fun a : G => a * (x * y)) (F := fun a : G => x * a * x⁻¹)
      (p := 1) (z := 1) (hr.mdifferentiableAt hM) (hc.mdifferentiableAt hM) (by simp) v,
    ← mfderiv_comp_apply_of_eq (g := φ) (F := fun a : G => x * a * x⁻¹ * (x * y))
      (p := 1) (z := x * y) ((φ.contMDiff.mdifferentiable (by simp)) _)
      (hcr.mdifferentiableAt hM) (by simp) v]
  have e : (fun a : G => (φ.comp (𝑳 𝓘(ℝ, E) x)) (a * y)) =
      fun a : G => φ (x * a * x⁻¹ * (x * y)) := by
    funext a
    simp [mul_assoc]
  rw [e]
  rfl

/-- The function `η` that gives the bracket of a Poisson–Lie group in the right-invariant
trivialisation is a cocycle for the adjoint action: `η(xy) = η(x) + (Ad_x ⊗ Ad_x) η(y)`, where
`Ad_x` is the derivative at the identity of the conjugation `a ↦ x a x⁻¹`.  The identity is
stated in its pairings: `α' = α ∘ Ad_x` and `β' = β ∘ Ad_x`. -/
theorem IsTangentLieBialgebra.dualDistrib_mul {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (h : IsTangentLieBialgebra P B)
    {η : G → GroupLieAlgebra 𝓘(ℝ, E) G ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G}
    (hη : ∀ (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x : G) (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
      (∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      (∀ v, β v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      P.bracket φ ψ x = TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η x))
    (x y : G) (α β α' β' : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hα : ∀ v, α' v = α (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => x * a * x⁻¹) 1 v))
    (hβ : ∀ v, β' v = β (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => x * a * x⁻¹) 1 v)) :
    TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η (x * y)) =
      TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η x) +
        TensorProduct.dualDistrib ℝ _ _ (α' ⊗ₜ β') (η y) := by
  let A : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => x * a * x⁻¹) 1 : E →L[ℝ] E).toLinearMap
  have hα' : α' = α ∘ₗ A := LinearMap.ext hα
  have hβ' : β' = β ∘ₗ A := LinearMap.ext hβ
  have C : η (x * y) = η x + TensorProduct.map A A (η y) := by
    refine sub_eq_zero.1 (eq_zero_of_forall_dualDistrib_mfderiv_eq_zero (x * y) _
      fun φ ψ α₀ β₀ hα₀ hβ₀ => ?_)
    have e1 := hη φ ψ (x * y) α₀ β₀ hα₀ hβ₀
    have e2 := hη (φ.comp (𝑹 𝓘(ℝ, E) y)) (ψ.comp (𝑹 𝓘(ℝ, E) y)) x α₀ β₀
      (fun v => (hα₀ v).trans (mfderiv_comp_smoothRightMul_mfderiv_mul_right φ x y v).symm)
      (fun v => (hβ₀ v).trans (mfderiv_comp_smoothRightMul_mfderiv_mul_right ψ x y v).symm)
    have e3 := hη (φ.comp (𝑳 𝓘(ℝ, E) x)) (ψ.comp (𝑳 𝓘(ℝ, E) x)) y (α₀ ∘ₗ A) (β₀ ∘ₗ A)
      (fun v => (hα₀ (A v)).trans (mfderiv_comp_smoothLeftMul_mfderiv_mul_right φ x y v).symm)
      (fun v => (hβ₀ (A v)).trans (mfderiv_comp_smoothLeftMul_mfderiv_mul_right ψ x y v).symm)
    rw [map_sub, map_add, dualDistrib_map, ← e1, ← e2, ← e3, h.1 φ ψ x y]
    ring
  rw [C, map_add, dualDistrib_map, hα', hβ']

end LieGroup
