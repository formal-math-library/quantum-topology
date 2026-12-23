import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Unique

/-!
# The relative determinant commutes with a change of algebra

## Main results

* `LanglandsStatement.RelativeDet.existsUnique_isPushedBy_baseChange`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {A A' : Type u} [CommRing A]
  [Algebra R A] [CommRing A'] [Algebra R' A'] {N₀ N₁ N₀' N₁' : Type u} [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀']
  [IsScalarTower R' A' N₀'] [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁']
  [IsScalarTower R' A' N₁'] {J : Ideal A} {J' : Ideal A'} {Γ : Submodule A (N₀ × N₁)}
  {Γ' : Submodule A' (N₀' × N₁')} {f₀ : N₀ →ₛₗ[algebraMap R R'] N₀'}
  {f₁ : N₁ →ₛₗ[algebraMap R R'] N₁'}

/-- **The relative determinant commutes with a change of algebra.** If every common lattice has an
image and the first map has a dense image, being pushed is the graph of an isomorphism of the
relative determinant over the new algebra with the old one, its scalars extended. -/
theorem existsUnique_isPushedBy_baseChange (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0)
    (h₁' : ∀ p ∈ Γ', p.2 = 0 → p = 0)
    (hdir' : ∀ L M : CommonLattice R' J' Γ', ∃ K : CommonLattice R' J' Γ',
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hd : ∀ n : ℕ, Submodule.span R' (Set.range f₀) ⊔
      (J' ^ n • ⊤ : Submodule A' N₀').restrictScalars R' = ⊤)
    (him : ∀ L : CommonLattice R J Γ, ∃ L' : CommonLattice R' J' Γ', L.IsImage f₀ f₁ L')
    (L : CommonLattice R J Γ) :
    ∃! β : R' ⊗[R] relativeDetLine R J Γ ≃ₗ[R'] relativeDetLine R' J' Γ',
      ∀ ω ω', IsPushedBy f₀ f₁ ω.1 ω'.1 ↔ ω' = β (1 ⊗ₜ ω) := by
  obtain ⟨p, hp, h⟩ := exists_isPushedBy h₀ h₁ hdir h₀' h₁' hdir' hd him L
  have _ := invertible_relativeDetLine h₀ h₁ hdir L
  have _ := (him L).elim fun L' _ => invertible_relativeDetLine h₀' h₁' hdir' L'
  let _ : Module R (relativeDetLine R' J' Γ') := Module.compHom _ (algebraMap R R')
  have _ : IsScalarTower R R' (relativeDetLine R' J' Γ') :=
    ⟨fun r s v => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let q : relativeDetLine R J Γ →ₗ[R] relativeDetLine R' J' Γ' :=
    { toFun := p
      map_add' := map_add p
      map_smul' := map_smulₛₗ p }
  have hq : Function.Surjective (q.liftBaseChange R') := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hp, Submodule.span_le]
    rintro _ ⟨ω, rfl⟩
    exact ⟨1 ⊗ₜ ω, by rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl⟩
  let β := LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective hq)
  have hβ (ω) : β (1 ⊗ₜ ω) = p ω := (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)
  refine ⟨β, fun ω ω' => by rw [h, hβ], fun γ hγ => ?_⟩
  refine LinearEquiv.toLinearMap_injective (TensorProduct.AlgebraTensorModule.ext fun r ω => ?_)
  have e : γ (1 ⊗ₜ ω) = β (1 ⊗ₜ ω) := ((h _ _).1 ((hγ _ _).2 rfl)).trans (hβ ω).symm
  have hr : r ⊗ₜ[R] ω = r • (1 ⊗ₜ[R] ω) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (congrArg γ hr).trans ((map_smul γ r _).trans ((congrArg (r • ·) e).trans
    ((map_smul β r _).symm.trans (congrArg β hr.symm))))

end LanglandsStatement.RelativeDet
