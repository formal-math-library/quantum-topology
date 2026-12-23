/-
A half-braided endofunctor over the endofunctors is restored, up to equivalence.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ComparisonAssociativity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeFunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestBraiding

/-!
# The endofunctor of the restored half-braiding

Let `X` be a half-braided object among the endofunctors over the endofunctors of a module
2-category. The half-braided endofunctor restored from `X` acts on the objects as `X` and exchanges
with the endofunctors as `X` does. So the identity is an equivalence from the endofunctor that it
gives back to `X`.

* `FurtherProofs.EmergentFermions.restBack`: the 1-morphism with identities at the objects.
* `FurtherProofs.EmergentFermions.isEquivalence_restBack`: it is an equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The exchange with the actions of 1-morphisms is the given one. -/
theorem exchangeNat_restHalfBraided (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    exchangeNat (sharpFunctor (restHalfBraided X)) G x = exchangeNat X.obj.1 G x :=
  exchangeNat_sharpFunctor (restHalfBraided X) G x

/-- The exchange with 1-morphisms of endofunctors is the given one. -/
theorem exchangeSquare_restHalfBraided {G G' : LinearModuleEnd k A} (θ : G ⟶ G') (m : M) :
    exchangeSquare (sharpFunctor (restHalfBraided X)) θ m = exchangeSquare X.obj.1 θ m :=
  (exchangeSquare_sharpFunctor (restHalfBraided X) θ m).trans (swapSquare_restNat X θ m)

/-- The exchange with composites of endofunctors is the given one. -/
theorem exchangeSplit_restHalfBraided (G H : LinearModuleEnd k A) (m : M) :
    exchangeSplit (sharpFunctor (restHalfBraided X)) G H m = exchangeSplit X.obj.1 G H m :=
  (exchangeSplit_sharpFunctor (restHalfBraided X) G H m).trans (swapSplit_restSplit X H G m)

/-- The comparison of the identity. -/
def restBackComparison (G : LinearModuleEnd k A) (m : M) :
    (sharpFunctor (restHalfBraided X)).χApp G m ≫
        (𝟙 X.obj.1.toPseudofunctor : X.obj.1.toPseudofunctor ⟶ _).app
          ((evalModule k A).actObj G m) ≅
      (evalModule k A).actHom (𝟙 G)
          ((𝟙 X.obj.1.toPseudofunctor : X.obj.1.toPseudofunctor ⟶ _).app m) ≫
        X.obj.1.χApp G m :=
  ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso ((evalModule k A).actIdIso G (X.obj.1.obj m)).symm _

/-- The comparison of the identity is natural. -/
theorem restBackComparison_natural : ComparisonNatural (F := sharpFunctor (restHalfBraided X))
    (G := X.obj.1) (t := 𝟙 X.obj.1.toPseudofunctor) (restBackComparison X) := by
  let ι : X.obj.1 ⟶ X.obj.1 := 𝟙 X.obj.1
  have h := (comparisonNatural_iff (P := X.obj.1) (Q := X.obj.1) ι.comparison).1
    ι.comparison_naturality
  apply (comparisonNatural_iff (P := sharpFunctor (restHalfBraided X)) (Q := X.obj.1)
    (t := 𝟙 X.obj.1.toPseudofunctor) (restBackComparison X)).2
  refine ⟨fun G m m' x ↦ ?_, fun θ m ↦ ?_⟩
  · rw [exchangeNat_restHalfBraided]
    exact h.1 G x
  · rw [exchangeSquare_restHalfBraided]
    exact h.2 θ m

/-- The comparison of the identity is associative. -/
theorem restBackComparison_assoc : ComparisonAssoc (F := sharpFunctor (restHalfBraided X))
    (G := X.obj.1) (t := 𝟙 X.obj.1.toPseudofunctor) (restBackComparison X) := by
  let ι : X.obj.1 ⟶ X.obj.1 := 𝟙 X.obj.1
  have h := (comparisonAssoc_iff (P := X.obj.1) (Q := X.obj.1) ι.comparison).1 ι.assoc_axiom
  refine (comparisonAssoc_iff (P := sharpFunctor (restHalfBraided X)) (Q := X.obj.1)
    (t := 𝟙 X.obj.1.toPseudofunctor) (restBackComparison X)).2 fun G H m ↦ ?_
  rw [exchangeSplit_restHalfBraided]
  exact h G H m

/-- **The identity, from the endofunctor given back by the restored half-braiding.** -/
def restBack : sharpObj (restHalfBraided X) ⟶ X.obj :=
  InducedBicategory.mkHom (transformationOfComparison (F := sharpFunctor (restHalfBraided X))
    (G := X.obj.1) (𝟙 X.obj.1.toPseudofunctor) (restBackComparison X)
    (restBackComparison_natural X) (restBackComparison_assoc X))

/-- The identity is an equivalence. -/
theorem isEquivalence_restBack : Bicategory.IsEquivalence (restBack X) :=
  LinearModuleEnd.isEquivalence_of_app (restBack X) fun _ ↦ ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

end FurtherProofs.EmergentFermions

end
