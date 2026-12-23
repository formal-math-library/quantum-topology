/-
The foamation 2-functor with its linearity written out.
-/
import Canon.FoamCategories.Foamation.Proofs

/-!
# The foamation 2-functor as printed

The printed claim asks for a linear 2-functor, that is, one whose maps of 2-morphisms are linear and
which respects formal direct sums of 1-morphisms.  The library has both as fields of
`FurtherTheory.Foamation.IsGradedTwoFunctor`.  Here they are part of the statement.

## Main results

* `FurtherProofs.exists_linear_foamation`: the printed claim.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FurtherTheory.Foamation
open CategoryTheory.Limits (IsZero)
open FoamCat

namespace FurtherProofs

/-- **The foamation 2-functor**, with linearity written out: for `n ≥ 2` and `m ≥ 1` there is a
2-functor `Φ` over `ℚ` from the categorified quantum group of `gl_m` to `sl_n` foams that takes
linear combinations of 2-morphisms to the combinations of their images and formal direct sums of
1-morphisms to direct sums, and has the values of `FoamCat.exists_foamation` on weights, on
1-morphisms and on the generating diagrams; on split Grothendieck groups it gives the functor of
quantum skew Howe duality. -/
theorem exists_linear_foamation (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ Φ : Pseudofunctor (CategorifiedGl ℚ m) (NFoam ℚ n),
      (∀ {x y : CategorifiedGl ℚ m} {F G : x ⟶ y} (r : ℚ) (η θ ψ : F ⟶ G),
        (∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) →
          ∀ p q, (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 + (Φ.map₂ θ p q).1) ∧
      (∀ a b : CategorifiedGl ℚ m, (Φ.mapFunctor a b).Additive) ∧
      IsFoamationTwoFunctor n Φ ∧
      (∀ lam, ¬ IsBounded n lam → IsZero (𝟙 (Φ.obj (glWeight ℚ lam)))) ∧
      ∃ S : SkewHoweFunctor n m,
      ∃ γ : ∀ lam mu : Fin m → ℤ,
        GlUdotHom lam mu →ₗ[RatFunc ℚ]
          FoamK0Rat ℚ (Φ.obj (glWeight ℚ lam)) (Φ.obj (glWeight ℚ mu)),
        IsDecategorification Φ γ ∧ LiftsSkewHowe Φ γ S := by
  obtain ⟨Φ, hΦ, h⟩ := exists_foamation_proved n m hn hm
  exact ⟨Φ, hΦ.isGradedTwoFunctor.map₂_linear, hΦ.isGradedTwoFunctor.additive, hΦ, h⟩

end FurtherProofs
