/-
The moment map of a looped action: the proofs' version and the official one.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MomentMapCentral
import Canon.Lemmas.Links2.Proofs.Category.CoendAlgebra
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The moment map of a looped action

The proofs send the coend algebra to the internal endomorphisms of an object `O` by contracting the
loops of an action. Officially a moment map belongs to an automorphism `Γ` of the action functor,
applied to the dual of an object rather than to the object. The loops and `Γ` are conjugate along
duality.

## Main results

* `Published2.Links.Category.isQuantumMomentMap_momentMap`: the moment map of a looped action is a
  quantum moment map.
* `Published2.Links.Category.isMomentMap_iff`: it is the moment map of the conjugate automorphism.
-/

universe v u u'

noncomputable section

open CategoryTheory MonoidalCategory MonoidalRightAction
open Canon

namespace Published2.Links.Category

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] {act : A ⥤ M ⥤ M} [act.Monoidal] (L : LoopedAction act)
  {O : M} {G : M ⥤ A} (adj : act.flip.obj O ⊣ G) (F : Canon.CoendAlgebra A)

/-- The moment map of a looped action is an official quantum moment map. -/
theorem isQuantumMomentMap_momentMap :
    (toCoendAlgebra F).IsQuantumMomentMap (A := (RightActionEnd.algebra adj).X)
      (L.momentMap adj F).hom :=
  letI : MonObj F.pt := F.monObj
  have h := (L.momentMap adj F).isMonHom_hom
  ⟨h.one_hom, h.mul_hom, fun X _ =>
    FactorizationHomology.Bridge.central_of_ev_eq_contraction L adj X _ (L.momentMap_ι_ev adj F X)⟩

/-- **The moment maps agree**: let `Γ` be an automorphism of the action functor that is conjugate
along duality, at the object `O`, to the loops of a looped action. Then exactly one map is the
official moment map of `Γ` at `O`: the moment map of the looped action, followed by the isomorphism
of the two algebras of internal endomorphisms that respects the evaluations. -/
theorem isMomentMap_iff :
    letI := actionOfMonoidalFunctorToEndofunctor act
    haveI : (actionLeft A O).IsLeftAdjoint := adj.isLeftAdjoint
    ∀ (φ : RightActionEnd.algebra adj ≅ internalEnd O)
      (_ : O ⊴ᵣ φ.hom.hom ≫ internalHomEv O O = RightActionEnd.ev adj O)
      (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a)
      (_ : ∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
      (_ : IsConjugateAt O (fun m a => (L.loop a).app m) Γ) (ρ : F.pt ⟶ (internalEnd O).X),
      IsMomentMap (toCoendAlgebra F) O Γ ρ ↔ ρ = (L.momentMap adj F ≫ φ.hom).hom := by
  let := actionOfMonoidalFunctorToEndofunctor act
  have : (actionLeft A O).IsLeftAdjoint := adj.isLeftAdjoint
  intro φ hφ Γ hΓ hL ρ
  have hc (V : A) [HasRightDual V] :
      O ⊴ᵣ (F.ι V ≫ (L.momentMap adj F ≫ φ.hom).hom) ≫ internalHomEv O O =
        (αᵣ O (Vᘁ : A) V).hom ≫ (Γ O (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫
          O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom := by
    rw [hL V]
    refine Eq.trans ?_ (L.momentMap_ι_ev adj F V)
    refine (congrArg (O ⊴ᵣ · ≫ internalHomEv O O) (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (· ≫ _) (actionHomRight_comp O _ _)).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) hφ
  refine ⟨fun h => F.isUniversal.hom_ext fun V _ =>
    FactorizationHomology.Bridge.hom_ext_internalHomEv ((h.2 V).trans (hc V).symm), ?_⟩
  rintro rfl
  exact ⟨hΓ, fun V _ => hc V⟩

end Published2.Links.Category

end
