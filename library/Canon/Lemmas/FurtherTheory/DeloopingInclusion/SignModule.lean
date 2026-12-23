import Canon.Lemmas.CategoryTheory.ModuleCatDual
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.HigherFusion.Suspension.CompletionTrivialisation
import Canon.Lemmas.HigherFusion.Suspension.InclusionEquivalence
import Canon.Lemmas.HigherFusion.Suspension.ParityFusionRules

/-!
# A second module category over the representations of the group with two elements

The algebra on the trivial and the sign line is no product of an object with its dual, its
dimension two being no square. So its separable monad is split by no object of the delooping.

## Main results

* `FurtherTheory.DeloopingInclusion.dim_mul_dim_ne_two`: no product of dual objects has
  dimension two.
* `FurtherTheory.DeloopingInclusion.isEmpty_equivalence_signMonad`: the monad is equivalent to no
  identity monad in the completion.
-/

universe w v u

open CategoryTheory MonoidalCategory Bicategory Limits TensorCat HigherFusion

noncomputable section

namespace FurtherTheory.DeloopingInclusion

/-- The underlying vector space of a representation of the group with two elements. -/
abbrev underlyingSpace : SVec.Rep ⥤ ModuleCat.{0} ℂ :=
  Action.forget (FGModuleCat ℂ) (Multiplicative (ZMod 2)) ⋙
    forget₂ (FGModuleCat ℂ) (ModuleCat.{0} ℂ)

/-- The sum of the trivial and the sign line has dimension two. -/
theorem finrank_signAlgebra :
    Module.finrank ℂ (underlyingSpace.obj (CyclicAlgebra.obj SignAlgebra.sign 1)) = 2 := by
  let T : Fin 2 → SVec.Rep := fun i => BraidRep.tensorPow SignAlgebra.sign (i : ℕ)
  have e₀ : underlyingSpace.obj (T 0) ≅ 𝟙_ (ModuleCat.{0} ℂ) := Iso.refl _
  have e₁ : underlyingSpace.obj (T 1) ≅ 𝟙_ (ModuleCat.{0} ℂ) :=
    underlyingSpace.mapIso (ρ_ SignAlgebra.sign) ≪≫ Iso.refl _
  have h : ∀ i : Fin 2, Module.finrank ℂ (underlyingSpace.obj (T i)) = 1 := by
    intro i
    fin_cases i
    · exact e₀.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)
    · exact e₁.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)
  have : ∀ i : Fin 2, Module.Finite ℂ (underlyingSpace.obj (T i)) := fun i =>
    Module.finite_of_finrank_pos (by rw [h i]; exact one_pos)
  refine ((underlyingSpace.mapBiproduct T ≪≫
    ModuleCat.biproductIsoPi fun i => underlyingSpace.obj (T i)).toLinearEquiv.finrank_eq).trans ?_
  change Module.finrank ℂ ((i : Fin 2) → underlyingSpace.obj (T i)) = 2
  rw [Module.finrank_pi_fintype, Fin.sum_univ_two, h 0, h 1]

/-- The sum of the trivial and the sign line is no product of two dual objects. -/
theorem dim_mul_dim_ne_two (l r : SVec.Rep) [ExactPairing l r] :
    ¬ Nonempty (l ⊗ r ≅ CyclicAlgebra.obj SignAlgebra.sign 1) := by
  rintro ⟨e⟩
  let := Functor.Monoidal.mapExactPairing underlyingSpace l r
  have hd := ModuleCat.finrank_eq_of_exactPairing (underlyingSpace.obj l) (underlyingSpace.obj r)
  have he := ((Functor.Monoidal.μIso underlyingSpace l r ≪≫
    underlyingSpace.mapIso e).toLinearEquiv.finrank_eq).trans finrank_signAlgebra
  have ht : Module.finrank ℂ
      ((underlyingSpace.obj l ⊗ underlyingSpace.obj r : ModuleCat.{0} ℂ)) =
      Module.finrank ℂ (underlyingSpace.obj l) * Module.finrank ℂ (underlyingSpace.obj r) :=
    Module.finrank_tensorProduct
  rw [ht, hd] at he
  rcases Nat.lt_or_ge (Module.finrank ℂ (underlyingSpace.obj l)) 2 with h | h <;> nlinarith

/-- The monad on the sum of the trivial and the sign line. -/
abbrev signMonad : SeparableMonad (MonoidalSingleObj SVec.Rep) :=
  parityMonad (k := ℂ) SignAlgebra.squareIso SignAlgebra.squareIso_central two_ne_zero

/-- In the completion it is equivalent to no identity monad. -/
theorem isEmpty_equivalence_signMonad
    [∀ a b : MonoidalSingleObj SVec.Rep, IsIdempotentComplete (a ⟶ b)]
    (s : MonoidalSingleObj SVec.Rep) :
    IsEmpty (Bicategory.Equivalence signMonad (SeparableMonad.trivial s)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨l, r, S, -⟩ := exists_monadSplitting_of_equivalence_trivial signMonad e
  let adj : Bicategory.Adjunction (B := MonoidalSingleObj SVec.Rep)
      (a := MonoidalSingleObj.star SVec.Rep) (b := MonoidalSingleObj.star SVec.Rep) l r := S.adj
  let l' : SVec.Rep := l
  let r' : SVec.Rep := r
  have ψ : l' ⊗ r' ≅ CyclicAlgebra.obj SignAlgebra.sign 1 := S.ψ
  let P := exactPairingEnd adj
  let : ExactPairing l' r' :=
    { coevaluation' := adj.unit
      evaluation' := adj.counit
      coevaluation_evaluation' := P.coevaluation_evaluation'
      evaluation_coevaluation' := P.evaluation_coevaluation' }
  exact dim_mul_dim_ne_two l' r' ⟨ψ⟩

end FurtherTheory.DeloopingInclusion

end
