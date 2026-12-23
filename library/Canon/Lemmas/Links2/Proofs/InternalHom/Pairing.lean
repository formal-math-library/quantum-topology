/-
The internal Hom pairing of a bimodule category with its dual, for chosen internal Homs.
-/
import Canon.Lemmas.Links2.Proofs.InternalHom.Chosen
import Canon.Lemmas.Links2.Proofs.ModuleCategory.InternalHom
import Canon.Lemmas.TensorCat.Dual.HomPairingDualOp
import Canon.Published2.InternalHom.Pairing
import Canon.Published2.InternalHom.RightLinear
import Canon.TensorCat.BalancedCategory

/-!
# The internal Hom pairing

The proof takes, for all objects `m₁` and `m` of a bimodule category, any internal Hom from `m₁` to
`m`, and pairs the category with its dual by `(m, op m₁) ↦ Hom(m₁, m)`. The library does this with
the official internal Hom. The isomorphisms between the two internal Homs that respect the
evaluations carry all structures of the first pairing to those of the second.

## Main results

* `Published2.Links.InternalHom.homPairingIso`: the two pairings are isomorphic as balanced
  functors.
* `Published2.Links.InternalHom.isLeftModuleTransformation_homPairingFlipIso`,
  `Published2.Links.InternalHom.homPairingRightLinear_comparison`: they are the same module functors
  in each argument.
* `Published2.Links.InternalHom.homPairingAdjunction_ofNatIsoRight`: they have the same adjunctions.
* `Published2.Links.InternalHom.ihomBalancingIso_comparison`,
  `Published2.Links.InternalHom.ihomRightLineatorIso_comparison`: the isomorphisms given by duals.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite Functor.LaxLeftLinear
  Functor.LaxRightLinear

open scoped MonoidalRightAction

noncomputable section

namespace Published2.Links.InternalHom

section Isos

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [TensorCat.BimoduleCategory A B M] [HasInternalHom A M]
  (ih : ∀ m₁ m : M, TensorCat.InternalHom A m₁ m)

/-- **The balancing of chosen internal Homs is the official one**: the isomorphism
`Hom(m₁, m ⊙ᵣ b) ≅ Hom(m₁ ⊙ᵣ ᘁb, m)` of the proof (`TensorCat.Ostrik.ihomBalancingIso`) is that of
the library (`Published2.InternalHom.balancing`), for all objects `b`, `m₁` and `m`. -/
theorem ihomBalancingIso_comparison [LeftRigidCategory B] (b : B) (m₁ m : M) :
    TensorCat.Ostrik.ihomBalancingIso ih b m₁ m ≪≫ comparison (ih (m₁ ⊙ᵣ (ᘁb : B)) m) =
      comparison (ih m₁ (m ⊙ᵣ b)) ≪≫
        ((Published2.InternalHom.balancing A M (ᘁb : B) b).app (op m₁)).app m :=
  Iso.ext (ihomBalancing_comparison ih b (ᘁb : B) m₁ m)

/-- **The right lineator of chosen internal Homs is the official one**: the isomorphism
`Hom(m₁, m) ⊗ a ≅ Hom(ᘁa ⊙ₗ m₁, m)` of the proof (`TensorCat.Ostrik.ihomRightLineatorIso`) is the
inverse of that of the library (`Published2.InternalHom.actDualIso`), for all objects `a`, `m₁` and
`m`. -/
theorem ihomRightLineatorIso_comparison [LeftRigidCategory A] (a : A) (m₁ m : M) :
    TensorCat.Ostrik.ihomRightLineatorIso ih a m₁ m ≪≫ comparison (ih ((ᘁa : A) ⊙ₗ m₁) m) =
      whiskerRightIso (comparison (ih m₁ m)) a ≪≫
        (((Published2.InternalHom.actDualIso M (ᘁa : A) a).app (op m₁)).app m).symm :=
  Iso.ext (ihomRightLineator_comparison ih a (ᘁa : A) m₁ m)

omit [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M] in
/-- The morphisms `a ⊗ Hom(m₁, m) ⟶ Hom(m₁, a ⊙ₗ m)` of chosen internal Homs are the official
ones. -/
theorem tau_comparison (m₁ : M) (a : A) (m : M) :
    TensorCat.Ostrik.tau (ih m₁) a m ≫ (comparison (ih m₁ (a ⊙ₗ m))).hom =
      a ◁ (comparison (ih m₁ m)).hom ≫ μₗ (internalHomFunctor A m₁) a m := by
  have key (g : a ⊗ (internalHomFunctor A m₁).obj m ⟶ (internalHomFunctor A m₁).obj (a ⊙ₗ m))
      (hg : g ⊵ₗ m₁ ≫ internalHomEv A m₁ (a ⊙ₗ m) =
        (αₗ a ((internalHomFunctor A m₁).obj m) m₁).hom ≫ a ⊴ₗ internalHomEv A m₁ m) :
      TensorCat.Ostrik.tau (ih m₁) a m ≫ (comparison (ih m₁ (a ⊙ₗ m))).hom =
        a ◁ (comparison (ih m₁ m)).hom ≫ g := ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, comparison_ev, TensorCat.Ostrik.tau_ev,
      comp_actionHomLeft, Category.assoc, hg, whiskerLeft_actionHomLeft, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp, comparison_ev])
  exact key _ ((congrArg (fun t => t ⊵ₗ m₁ ≫ _) (ModuleCategory.μₗ_internalHomFunctor a m)).trans
    (Canon.InternalEnd.tau_ev (internalHomAdjunction A m₁) a m))

end Isos

section Pairing

attribute [local instance] TensorCat.opLinear TensorCat.dualOpLeftAction
  TensorCat.dualOpRightAction

variable {k : Type w} [Field k] {A B M : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [Category.{v} B] [MonoidalCategory B]
  [LeftRigidCategory B] [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M] [HasInternalHom A M]
  (ih : ∀ m₁ m : M, TensorCat.InternalHom A m₁ m)
  (h : TensorCat.IsRightExactBilinear k (TensorCat.Ostrik.ihomFunctor ih))

/-- **The internal Hom pairing of the proof is the official one**: for every choice of internal
Homs, the functor `(m, op m₁) ↦ Hom(m₁, m)` with its balancing (`TensorCat.Ostrik.homPairing`) is
isomorphic, as a balanced functor, to that of the library (`Published2.InternalHom.pairing`). -/
def homPairingIso (h' : TensorCat.IsRightExactBilinear k (internalHomBifunctor A M).flip) :
    TensorCat.Ostrik.homPairing (B := B) ih h ≅ Published2.InternalHom.pairing k A B M h' :=
  TensorCat.BalancedFunctor.isoMk (functorIso ih)
    fun m b n => ihomBalancing_comparison ih b (ᘁb : B) n.unop m

/-- For a fixed first argument `m₁` the pairing of the proof is the official functor
`Hom(m₁, -)`. -/
def homPairingFlipIso (n : Mᵒᵖ) :
    (TensorCat.Ostrik.homPairing (B := B) ih h).functor.flip.obj n ≅
      internalHomFunctor A n.unop :=
  ((flipFunctor M Mᵒᵖ A).mapIso (functorIso ih)).app n

/-- **The adjunctions of the pairing are the official ones**: the isomorphism of the functors
`Hom(m₁, -)` carries the adjunction of the proof (`TensorCat.Ostrik.homPairingAdjunction`) to the
official one, for every object `m₁`. -/
theorem homPairingAdjunction_ofNatIsoRight (n : Mᵒᵖ) :
    (TensorCat.Ostrik.homPairingAdjunction (B := B) ih h n).ofNatIsoRight
      (homPairingFlipIso ih h n) = internalHomAdjunction A n.unop := by
  refine Adjunction.ext (NatTrans.ext (funext fun X => ext_ev ?_))
  have h1 : (internalHomAdjunction A n.unop).unit.app X ⊵ₗ n.unop ≫
      internalHomEv A n.unop (X ⊙ₗ n.unop) = 𝟙 (X ⊙ₗ n.unop) :=
    (internalHomAdjunction A n.unop).left_triangle_components X
  have h2 : ((TensorCat.Ostrik.homPairingAdjunction (B := B) ih h n).ofNatIsoRight
      (homPairingFlipIso ih h n)).unit.app X =
      (ih n.unop (X ⊙ₗ n.unop)).homEquiv X (𝟙 (X ⊙ₗ n.unop)) ≫
        (comparison (ih n.unop (X ⊙ₗ n.unop))).hom := by
    rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply]
    exact congrArg (· ≫ (comparison (ih n.unop (X ⊙ₗ n.unop))).hom)
      (Adjunction.homEquiv_id (TensorCat.Ostrik.ihomAdjunction (ih n.unop)) X)
  refine (congrArg (fun t => t ⊵ₗ n.unop ≫ internalHomEv A n.unop (X ⊙ₗ n.unop)) h2).trans ?_
  refine Eq.trans ?_ h1.symm
  rw [comp_actionHomLeft, Category.assoc, comparison_ev]
  exact TensorCat.InternalHom.homEquiv_actionHomLeft_comp_ev _ _

variable [RigidCategory A]

/-- **The pairing is the same module functor in its second argument**: the isomorphism of the
functors `Hom(m₁, -)` is one of left module functors, from the structure of the proof
(`TensorCat.Ostrik.homPairingLeftLinear`) to the official one, for every object `m₁`. -/
theorem isLeftModuleTransformation_homPairingFlipIso (n : Mᵒᵖ) :
    letI := TensorCat.Ostrik.homPairingLeftLinear (B := B) ih h n
    letI := internalHomFunctorLeftLinear A (M := M) n.unop
    NatTrans.IsLeftModuleTransformation A (homPairingFlipIso (B := B) ih h n).hom :=
  letI := TensorCat.Ostrik.homPairingLeftLinear (B := B) ih h n
  letI := internalHomFunctorLeftLinear A (M := M) n.unop
  ModuleCategory.isLeftModuleTransformation_of_μₗ _ fun a m => (tau_comparison ih n.unop a m).symm

/-- **The pairing is the same module functor in its first argument**: the isomorphism of the
functors `Hom(-, m)` respects the structures of right module functors of the proof
(`TensorCat.Ostrik.homPairingRightLinear`) and of the library
(`Published2.InternalHom.rightLinear`), for every object `m`. -/
theorem homPairingRightLinear_comparison (m : M) (n : Mᵒᵖ) (a : A) :
    letI := TensorCat.Ostrik.homPairingRightLinear (B := B) ih h m
    letI := Published2.InternalHom.rightLinear A m
    μᵣ ((TensorCat.Ostrik.homPairing (B := B) ih h).functor.obj m) n a ≫
        ((functorIso ih).hom.app m).app (n ⊙ᵣ a) =
      ((functorIso ih).hom.app m).app n ▷ a ≫ μᵣ ((internalHomBifunctor A M).flip.obj m) n a :=
  ihomRightLineator_comparison ih a (ᘁa : A) n.unop m

end Pairing

end Published2.Links.InternalHom

end
