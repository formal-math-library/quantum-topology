/-
The half-braiding restored from a half-braided endofunctor over the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestSplit

/-!
# The restored half-braiding

Let `M` be a module 2-category and let `X` be a half-braided object among the endofunctors of `M`
over the endofunctors of `M`. The exchange of `X` with the endofunctors is a half-braiding of the
endofunctor of the module 2-category `M` that is restored from `X`. So `X` comes from a half-braided
object among the endofunctors of the module 2-category.

* `FurtherProofs.EmergentFermions.restBraiding`: the half-braiding.
* `FurtherProofs.EmergentFermions.restHalfBraided`: the half-braided endofunctor.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- Replacing the outer legs of a square and reading them back. -/
theorem core_legsCancel {E : Type u₁} [Bicategory.{w₁, v₁} E] {a b c d : E} {f f₀ : a ⟶ b}
    {p : b ⟶ c} {q : a ⟶ d} {g g₀ : d ⟶ c} (r : f ≅ f₀) (l : g ≅ g₀) (S : f₀ ≫ p ≅ q ≫ g₀) :
    whiskerRightIso r.symm p ≪≫ (whiskerRightIso r p ≪≫ S ≪≫ whiskerLeftIso q l.symm) ≪≫
      whiskerLeftIso q l = S := by
  ext
  simp

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The naturality squares of passing are the exchange squares. -/
theorem swapSquare_restNat {G G' : LinearModuleEnd k A} (θ : G ⟶ G') (m : M) :
    swapSquare (P := restObj X) (h := fun G ↦ restPass X G) (fun θ ↦ restNat X θ) θ m =
      exchangeSquare X.obj.1 θ m :=
  core_legsCancel (E := M) (OppEnd.readRight k A θ (restObj X) m)
    (OppEnd.readLeft k A (restObj X) θ m) _

/-- Passing a composite splits in the way of the exchange. -/
theorem swapSplit_restSplit (G H : LinearModuleEnd k A) (m : M) :
    swapSplit (P := restObj X) (f := fun G ↦ restPass X G) (restSplit X G H) m =
      exchangeSplit X.obj.1 H G m :=
  splitPass_restSplitApp X G H m

/-- **The half-braiding of the restored endofunctor.** -/
def restBraiding : TwoHalfBraiding (LinearModuleEnd.monoidal k A) (restObj X) where
  braid :=
    { app := fun G ↦ restPass X G
      naturality := fun θ ↦ restNat X θ
      naturality_naturality := fun η ↦ (swapSquare_map₂_iff (fun θ ↦ restNat X θ) η).2 fun m ↦ by
        rw [swapSquare_restNat, swapSquare_restNat]
        exact exchangeSquare_map₂ X.obj.1 η m
      naturality_id := fun G ↦ (swapSquare_id_iff (fun θ ↦ restNat X θ) G).2 fun m ↦ by
        rw [swapSquare_restNat]
        exact exchangeSquare_id X.obj.1 G m
      naturality_comp := fun θ θ' ↦ (swapSquare_comp_iff (fun θ ↦ restNat X θ) θ θ').2 fun m ↦ by
        rw [swapSquare_restNat, swapSquare_restNat, swapSquare_restNat]
        exact exchangeSquare_comp X.obj.1 θ θ' m }
  isEquivalence G := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (isEquivalence_restPass X G).choose_spec.1.some
    (isEquivalence_restPass X G).choose_spec.2.some, rfl⟩
  monoidality := restSplit X
  monoidality_naturality f g :=
    (swapSplit_square_iff (fun θ ↦ restNat X θ) (restSplit X) f g).2 fun m ↦ by
      unfold swapSplitSquare
      rw [swapSquare_restNat, swapSquare_restNat, swapSquare_restNat, swapSplit_restSplit,
        swapSplit_restSplit]
      exact exchangeSplit_square X.obj.1 g f m
  cocycle G H K := (swapSplit_cocycle_iff (fun θ ↦ restNat X θ) (restSplit X) G H K).2 fun m ↦ by
    unfold swapRegroup
    rw [swapSquare_restNat, swapSplit_restSplit, swapSplit_restSplit, swapSplit_restSplit,
      swapSplit_restSplit]
    exact exchangeSplit_cocycle X.obj.1 G H K m

/-- The half-braided endofunctor of the module 2-category. -/
def restHalfBraided : HalfBraided (LinearModuleEnd.monoidal k A) := ⟨restObj X, restBraiding X⟩

end FurtherProofs.EmergentFermions

end
