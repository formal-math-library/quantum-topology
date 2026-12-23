import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ConstantRank
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Line

/-!
# The relative determinant at a common lattice with free quotients

## Main results

* `LanglandsStatement.RelativeDet.exists_equiv_exteriorPower`
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {J : Ideal A} {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {Γ : Submodule A (N₀ × N₁)}

theorem determinant_eq_of_free {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Free R M] : determinant R M = ⋀[R]^(Module.finrank R M) M :=
  determinant_eq fun p => congrFun Module.rankAtStalk_eq_finrank_of_free p

/-- The relative determinant as the maps of top exterior powers for one common lattice. -/
theorem exists_equiv_exteriorPower (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) (L : CommonLattice R J Γ) {S₀ : Submodule A N₀}
    {S₁ : Submodule A N₁} (e₀ : L.left = S₀) (e₁ : L.right = S₁) [Module.Free R (N₀ ⧸ S₀)]
    [Module.Free R (N₁ ⧸ S₁)] :
    ∃ e : relativeDetLine R J Γ ≃ₗ[R] (⋀[R]^(Module.finrank R (N₀ ⧸ S₀)) (N₀ ⧸ S₀) →ₗ[R]
        ⋀[R]^(Module.finrank R (N₁ ⧸ S₁)) (N₁ ⧸ S₁)), ∀ ω x y, Carries ω.1 L x y →
      ∃ hx, (e ω ⟨classOf S₀ x, hx⟩ : ExteriorAlgebra R (N₁ ⧸ S₁)) = classOf S₁ y := by
  subst e₀ e₁
  have := L.2.2.1.1
  have := L.2.2.2.1
  let e₀ := LinearEquiv.ofEq _ _ (determinant_eq_of_free (R := R) (M := N₀ ⧸ L.left))
  let e₁ := LinearEquiv.ofEq _ _ (determinant_eq_of_free (R := R) (M := N₁ ⧸ L.right))
  let v := LinearEquiv.ofBijective _ (bijective_valueAt h₀ h₁ hdir L)
  refine ⟨v ≪≫ₗ LinearEquiv.arrowCongr e₀ e₁, fun ω x y hxy => ?_⟩
  obtain ⟨hx, hy⟩ := hxy
  exact ⟨determinant_eq_of_free (R := R) (M := N₀ ⧸ L.left) ▸ hx, hy⟩

end LanglandsStatement.RelativeDet
