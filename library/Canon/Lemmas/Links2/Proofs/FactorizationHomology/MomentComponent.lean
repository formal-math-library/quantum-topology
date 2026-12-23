/-
The components of the quantum moment map of a punctured surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LoopTwistBack
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.BridgesMomentMap
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Loops
import Canon.Published2.MomentMap.Component
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The components of the moment map of a punctured surface

On a surface with a puncture, the quantum moment map of the proofs lets the dual `V*` and then `V`
act on the distinguished object, carries `V` once round the puncture and contracts the two.
Officially the components of a moment map belong to an automorphism of the action, which moves `V*`
and not `V`. The two agree when this automorphism is conjugate along duality to the loops round the
puncture.

## Main results

* `Published2.Links.FactorizationHomology.isConjugateAt_iff_component`: the automorphisms with the
  components of the proofs are those conjugate to the loops.
* `Published2.Links.FactorizationHomology.exists_component_eq`: there is such an automorphism.
-/

universe w v u uE uD uS

open CategoryTheory MonoidalCategory MonoidalRightAction
open Canon (BalancedBraided DiscCocone DiscEmbeddings LoopedAction PresentableLinearCategory
  SurfaceOrientation)

noncomputable section

namespace Published2.Links.FactorizationHomology

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {S : Type uS}
  [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S} {d : DiscEmbeddings o 1}

/-- **The components of the moment maps agree.** Let the coefficients act at a puncture of a
surface, and let the automorphisms `L` of the acting functors carry the marked disc once round the
puncture. Then an automorphism `G` of the action is conjugate to `L` along duality at the
distinguished object exactly when, for every dualisable `V`, its official component at `V` is the
component of the moment map of the proofs. -/
theorem isConjugateAt_iff_component {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
    {σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
    (T : d.punctureInterval.BoundaryAction σ) :
    letI := T.monoidal
    letI := actionOfMonoidalFunctorToEndofunctor T.act
    ∀ (L : LoopedAction T.act)
      (_ : ∀ {r : ℕ} (e : DiscEmbeddings
          (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) (a : A)
          (X : Fin r → A),
        (L.loop a).hom.app (σ.value.obj e X) = (T.insertion.loopIso e a X).hom)
      (G : ∀ (m : E) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a),
      IsConjugateAt σ.distinguished (fun m a => (L.loop a).app m) G ↔
        ∀ (V : A) [HasRightDual V],
          MomentMap.component G σ.distinguished V = T.insertion.momentComponent V := by
  let := T.monoidal
  let := actionOfMonoidalFunctorToEndofunctor T.act
  intro L hL G
  refine forall₂_congr fun V _ => Eq.congr_right ?_
  have h := T.contraction_distinguished L hL V
  rwa [LoopedAction.contraction, T.δ_distinguished, cancel_epi] at h

/-- **The components of the proofs are official components.** Let the coefficients be finitely
accessible, with left duals of the compact objects, and let dualisable objects be compact. On the
factorization homology of a punctured surface there is then an automorphism of the action at the
puncture whose official components at the distinguished object are those of the moment map of the
proofs. -/
theorem exists_component_eq {D : PresentableLinearCategory.{w, v, uD} k}
    {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
    (hσ : σ.IsUniversal) (T : d.punctureInterval.BoundaryAction σ)
    [IsFinitelyAccessibleCategory.{v} A]
    (hleft : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
    (hfp : ∀ (x : A) [HasRightDual x], IsFinitelyPresentable.{v} x) :
    letI := T.monoidal
    letI := actionOfMonoidalFunctorToEndofunctor T.act
    ∃ G : T.act ≅ T.act, ∀ (V : A) [HasRightDual V],
      MomentMap.component (fun m a => (G.app a).app m) σ.distinguished V =
        T.insertion.momentComponent V := by
  let := T.monoidal
  let := actionOfMonoidalFunctorToEndofunctor T.act
  obtain ⟨G, hG⟩ := FactorizationHomology.Bridge.exists_loopTurnedBack hleft hfp (T.loopedAction hσ)
  refine ⟨G, fun V _ => ?_⟩
  have h := (hG σ.distinguished V).trans
    (T.contraction_distinguished (T.loopedAction hσ) (T.loopedAction_app hσ) V)
  rwa [T.δ_distinguished, cancel_epi] at h

end Published2.Links.FactorizationHomology

end
