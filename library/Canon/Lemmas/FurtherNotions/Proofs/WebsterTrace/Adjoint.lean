import Canon.FoamCategories.Webster.Proofs.UpperResolutions
import Canon.Lemmas.FurtherTheory.Webster.CupCapAdjoint
import Canon.Lemmas.FurtherNotions.Proofs.WebsterTrace.BoxForm

/-!
# Cups and caps are the coevaluation and the quantum trace

Let `w` be a reduced word of the longest element in finite type and `λ` a dominant weight. With no
strand outside it, the functor of a cup is the coevaluation
`RHom_k(L̇_λ, -)(2⟨λ, ρ⟩)[-2ρ^∨(λ)]` of Webster's Definition 7.4, and the functor of a cap is the
evaluation and the quantum trace `- ⊗^L L̇_λ` of Proposition 7.13. The two are adjoint as in
Definition 7.18: the cap is the left adjoint of the cup with the shift `(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`.

## Main results

* `FurtherNotions.WebsterTrace.nonempty_iso_coevaluationFunctor`: the cup.
* `FurtherNotions.WebsterTrace.exists_isEvaluationFunctor`: the cap.
* `FurtherNotions.WebsterTrace.exists_leftAdjoint`: the adjunction.
-/

noncomputable section

universe u v

open CategoryTheory

namespace FurtherNotions.WebsterTrace

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (castBlock hasUpperResolutions_of_isFiniteType)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  {lam : I → ℕ}

/-- **A cup with no strand outside it is the coevaluation of Webster's Definition 7.4.** -/
theorem nonempty_iso_coevaluationFunctor (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    {Φ : Cat C Q D (![lam, dualWeight C w lam] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D ![lam, dualWeight C w lam]}
    (h : IsCup C D Q w ![lam, dualWeight C w lam] (0 : Fin 1) Φ) :
    Nonempty (Φ ⋙ Pi.eval _ (content C w lam) ≅
      Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D
          (Subsingleton.elim (![lam, dualWeight C w lam] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
          (rfl : (0 : Multiset I) = 0) ⋙ coevaluationFunctor C Q D w lam) := by
  obtain ⟨δ, hδ, hbij, hdeg⟩ := exists_boxForm C Q D w lam hC hw
  exact FurtherTheory.WebsterCups.nonempty_iso_derivedHom_of_isCup δ hδ hbij hdeg h

/-- **A cap with no strand outside it is the evaluation of Webster's Definition 7.4.** -/
theorem exists_isEvaluationFunctor [NeZero D] (hC : C.IsFiniteType)
    {Ψ : Cat C Q D ![dualWeight C w lam, lam] ⥤
      Cat C Q D (![dualWeight C w lam, lam] ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q w ![dualWeight C w lam, lam] (0 : Fin 1) Ψ) :
    ∃ E, IsEvaluationFunctor C Q D w lam E ∧
      Nonempty (Ψ ⋙ Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D
            (Subsingleton.elim (![dualWeight C w lam, lam] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
            (rfl : (0 : Multiset I) = 0) ≅
        Pi.eval _ (content C w (dualWeight C w lam)) ⋙ E) :=
  FurtherTheory.WebsterCups.exists_isEvaluationFunctor_of_isCap
    (hasUpperResolutions_of_isFiniteType hC _ _) h

/-- **The cap is the left adjoint of the cup, with the shift `(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`.** -/
theorem exists_leftAdjoint [NeZero D] (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    {Φ : Cat C Q D (![lam, dualWeight C w lam] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D ![lam, dualWeight C w lam]}
    (hΦ : IsCup C D Q w ![lam, dualWeight C w lam] (0 : Fin 1) Φ)
    {Ψ : Cat C Q D ![lam, dualWeight C w lam] ⥤
      Cat C Q D (![lam, dualWeight C w lam] ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap C D Q w ![lam, dualWeight C w lam] (0 : Fin 1) Ψ) :
    ∃ T, Nonempty (T ⊣ Φ) ∧ Nonempty (Ψ ≅ T ⋙ shiftAll C Q D _ (D * twoRho C w lam)
      (-(twoRhoCheck C w lam : ℤ))) := by
  obtain ⟨e⟩ := nonempty_iso_coevaluationFunctor hC hw hΦ
  exact FurtherTheory.WebsterCups.exists_leftAdjoint_of_isCap
    (hasUpperResolutions_of_isFiniteType hC _ _)
    (fun X _ => FurtherTheory.WebsterCups.isZero_isCup _ D Q w hΦ X) e hΨ

end FurtherNotions.WebsterTrace
