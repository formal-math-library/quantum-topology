/-
Evaluations of a moduli algebra are those of the official algebra of internal endomorphisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Evaluation
import Canon.Lemmas.Links2.Proofs.RightAction.Evaluation
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.BridgesMomentMap
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The moduli algebra as an algebra of internal endomorphisms

The coefficients act from the right on the values of factorization homology, by discs put at an
interval marked in the boundary of a surface. The proofs describe the moduli algebra by three
conditions on an evaluation on the distinguished object. They say that it is the official algebra of
internal endomorphisms of this object, with its evaluation.

## Main results

* `Published2.Links.FactorizationHomology.isEvaluation_iff`: for the action at a marked interval.
* `Published2.Links.FactorizationHomology.evaluates_iff`: for every comparison of an action with the
  discs at a marked interval that respects the module structure on the distinguished object.
-/

universe w v u uE uS uD

open CategoryTheory MonoidalCategory MonObj MonoidalRightAction
open Canon (BalancedBraided SurfaceOrientation MarkedInterval DiscCocone PresentableLinearCategory)
open FactorizationHomology.Bridge (Evaluates)

noncomputable section

namespace Published2.Links.FactorizationHomology

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {S : Type uS}
  [TopologicalSpace S] {o : SurfaceOrientation S} {I : MarkedInterval o}

/-- **Evaluations of internal endomorphisms agree.** Let `T` compare an action of the coefficients
with the discs at a marked interval such that on the distinguished object the associativity and the
unit of the action are those of the discs. Then a map `ev` evaluates the algebra `B` in the sense of
the proofs exactly when an isomorphism from `B` to the official algebra of internal endomorphisms
carries `ev` to the official evaluation. -/
theorem evaluates_iff {D : PresentableLinearCategory.{w, v, uD} k} {σ : DiscCocone k A D.carrier o}
    {act : A ⥤ D.carrier ⥤ D.carrier} [act.Monoidal] (T : MarkedInterval.JoinCoconeIso I σ act)
    (hδ : ∀ a b : A,
      (Functor.OplaxMonoidal.δ act a b).app σ.distinguished = (T.tensorIso a b).inv)
    (hη : (Functor.OplaxMonoidal.η act).app σ.distinguished = T.unitIso.hom) (B : Mon A)
    (ev : (act.obj B.X).obj σ.distinguished ⟶ σ.distinguished) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    ∀ [(actionLeft A σ.distinguished).IsLeftAdjoint], Evaluates T B ev ↔
      ∃ φ : B ≅ internalEnd (A := A) σ.distinguished,
        σ.distinguished ⊴ᵣ φ.hom.hom ≫ internalHomEv (A := A) σ.distinguished σ.distinguished =
          ev := by
  let := actionOfMonoidalFunctorToEndofunctor act
  intro _
  rw [← InternalEnd.isEvaluation_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.trans hη.symm, h3.trans (congrArg (· ≫ _) (hδ _ _).symm)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2.trans hη, h3.trans (congrArg (· ≫ _) (hδ _ _))⟩⟩

/-- **The moduli algebra is the algebra of internal endomorphisms.** For the action of the
coefficients at a marked interval, a map `ev` is an evaluation of the algebra `B` on the
distinguished object exactly when an isomorphism from `B` to the official algebra of internal
endomorphisms carries `ev` to the official evaluation. -/
theorem isEvaluation_iff {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
    {σ : DiscCocone k A E o} (T : MarkedInterval.BoundaryAction I σ) (B : Mon A)
    (ev : (T.act.obj B.X).obj σ.distinguished ⟶ σ.distinguished) :
    letI := T.monoidal
    letI := actionOfMonoidalFunctorToEndofunctor T.act
    ∀ [(actionLeft A σ.distinguished).IsLeftAdjoint], T.IsEvaluation B ev ↔
      ∃ φ : B ≅ internalEnd (A := A) σ.distinguished,
        σ.distinguished ⊴ᵣ φ.hom.hom ≫ internalHomEv (A := A) σ.distinguished σ.distinguished =
          ev := by
  let := T.monoidal
  let := actionOfMonoidalFunctorToEndofunctor T.act
  intro _
  rw [← InternalEnd.isEvaluation_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.trans T.η_distinguished.symm,
      h3.trans (congrArg (· ≫ _) (T.δ_distinguished _ _).symm)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2.trans T.η_distinguished,
      h3.trans (congrArg (· ≫ _) (T.δ_distinguished _ _))⟩⟩

end Published2.Links.FactorizationHomology

end
