import Canon.Lemmas.LanglandsTheory.RunDetExamples.SeriesLattice
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Automorphisms

/-!
# Pushing a relative determinant along diagonal maps

Over the power series let two free modules of rank three agree on the pairs `(t² a, b, c)`,
`(a, b, t² c)`, and let both be mapped to themselves by `diag(c₀, c₁, c₂)`.  On the quotients by the
agreeing pairs, of rank two, this multiplies by `c₀` and by `c₂`, so an element of the relative
determinant is pushed to its multiple by `(c₂ / c₀) ^ 2`.

## Main results

* `FurtherNotions.CrossChains.isPushedBy_diagonal_iff`
-/

noncomputable section

universe u

open LanglandsStatement LanglandsStatement.RelativeDet LanglandsTheory.RunDetExamples
open scoped PowerSeries

namespace FurtherNotions.CrossChains

section Diagonal

variable {k A N ι : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup N] [Module A N]
  [Finite ι] (B : Module.Basis ι A N) (c : ι → kˣ)

/-- The automorphism that multiplies the coefficients by units. -/
def diagonalEquiv : N ≃ₗ[A] N :=
  B.equivFun ≪≫ₗ (LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfUnit (Units.map (algebraMap k A : k →* A) (c i))) ≪≫ₗ B.equivFun.symm

theorem repr_diagonalEquiv (v : N) (i : ι) :
    B.repr (diagonalEquiv B c v) i = B.repr v i * algebraMap k A (c i) := by
  rw [← B.equivFun_apply, diagonalEquiv]
  simp [LinearEquiv.smulOfUnit, mul_comm, Units.smul_def]

end Diagonal

variable {k A N₀ N₁ : Type u} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup N₀]
  [Module A N₀] [Module k N₀] [IsScalarTower k A N₀] [AddCommGroup N₁] [Module A N₁] [Module k N₁]
  [IsScalarTower k A N₁] {σ : k →+* k}

/-- **Over the power series, with agreeing pairs `(t² a, b, c)`, `(a, b, t² c)`**, diagonal maps
push an element to its multiple by `(c₂ / c₀) ^ 2` alone. -/
theorem isPushedBy_diagonal_iff (hk : IsField k) (φ : A ≃+* k⟦X⟧)
    (hC : ∀ r : k, φ (algebraMap k A r) = PowerSeries.C r) (B₀ : Module.Basis (Fin 3) A N₀)
    (B₁ : Module.Basis (Fin 3) A N₁) {Γ : Submodule A (N₀ × N₁)}
    (hΓ : ∀ s t, (s, t) ∈ Γ ↔ φ (B₀.repr s 0) = PowerSeries.X ^ 2 * φ (B₁.repr t 0) ∧
      φ (B₀.repr s 1) = φ (B₁.repr t 1) ∧ φ (B₁.repr t 2) = PowerSeries.X ^ 2 * φ (B₀.repr s 2))
    {J : Ideal A} (hJ : J = Ideal.span {φ.symm PowerSeries.X}) (hσ : ∀ r, σ r = r)
    {f₀ : N₀ →ₛₗ[σ] N₀} {f₁ : N₁ →ₛₗ[σ] N₁} {c : Fin 3 → kˣ}
    (h₀ : ∀ v i, B₀.repr (f₀ v) i = B₀.repr v i * algebraMap k A (c i))
    (h₁ : ∀ v i, B₁.repr (f₁ v) i = B₁.repr v i * algebraMap k A (c i))
    {ω ζ : relativeDetLine k J Γ} :
    IsPushedBy f₀ f₁ ω.1 ζ.1 ↔ (c 0 : k) ^ 2 • ζ = (c 2 : k) ^ 2 • ω := by
  subst hJ
  let := hk.toField
  have hz := eq_zero_of_agreeing φ B₀ B₁ hΓ
  refine (exists_commonLattice φ hC B₀ B₁ hΓ).elim fun L hL => ?_
  have e₀ (v) : f₀ v = diagonalEquiv B₀ c v := B₀.ext_elem fun i => by
    rw [h₀, repr_diagonalEquiv]
  have e₁ (v) : f₁ v = diagonalEquiv B₁ c v := B₁.ext_elem fun i => by
    rw [h₁, repr_diagonalEquiv]
  refine isPushedBy_iff_of_scalar (e₀ := diagonalEquiv B₀ c) (e₁ := diagonalEquiv B₁ c)
    (fun p => ?_) hσ e₀ e₁ hz.1 hz.2 (exists_le_of_field hz.1 hz.2) hL.1 (n := 2) (fun p => ?_)
    (fun p => ?_) (fun v => ?_) (fun v => ?_)
  · have hc (i) {a b : k⟦X⟧} :
        a * φ (algebraMap k A (c i)) = b * φ (algebraMap k A (c i)) ↔ a = b :=
      ((c i).isUnit.map (φ.toRingHom.comp (algebraMap k A))).mul_left_inj
    refine (hΓ _ _).trans (Iff.trans ?_ (hΓ p.1 p.2).symm)
    simp only [repr_diagonalEquiv, map_mul, ← mul_assoc, hc]
  · exact (congrFun (Module.rankAtStalk_eq_finrank_of_free) p).trans hL.2.1
  · exact (congrFun (Module.rankAtStalk_eq_finrank_of_free) p).trans hL.2.2
  · change _ ∈ L.pairs.map _
    rw [hL.1, mem_map_fst_iff φ B₀ B₁ hΓ, ← algebraMap_smul A (c 0 : k) v, map_sub, map_smul,
      Finsupp.sub_apply, Finsupp.smul_apply, repr_diagonalEquiv, smul_eq_mul, mul_comm, sub_self,
      map_zero]
    exact dvd_zero _
  · change _ ∈ L.pairs.map _
    rw [hL.1, mem_map_snd_iff φ B₀ B₁ hΓ, ← algebraMap_smul A (c 2 : k) v, map_sub, map_smul,
      Finsupp.sub_apply, Finsupp.smul_apply, repr_diagonalEquiv, smul_eq_mul, mul_comm, sub_self,
      map_zero]
    exact dvd_zero _

end FurtherNotions.CrossChains

end
