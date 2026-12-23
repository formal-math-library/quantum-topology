/-
Invertible objects of a fusion 2-category are simple.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Pointed
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Detection

/-!
# Invertible objects are simple

In a linear monoidal 2-category with simple unit an object with a two-sided inverse for the tensor
product has a simple identity, as tensoring with the inverse takes its identity to that of the
unit.

* `HigherFusion.Reduction.simple_id_of_equivalent`: simplicity is invariant under equivalence.
* `HigherFusion.Reduction.simple_id_of_inverses`: invertible objects are simple.
-/

universe w w' v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

omit [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] in
/-- An object equivalent to an object with simple identity has simple identity. -/
theorem simple_id_of_equivalent {x y : B} [Simple (𝟙 y)] (h : Equivalent B x y) :
    Simple (𝟙 x) := by
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := h
  have := isEquivalence_precomp (z := y) (⟨g, ⟨η⟩, ⟨ε⟩⟩ : IsEquivalence f)
  have hf : Simple f :=
    @Simple.of_iso _ _ _ _ _ (simple_obj (precomp y f) (𝟙 y)) (ρ_ f).symm
  let E := postcompEquivalenceOfIso η ε x
  have : Simple (E.functor.obj (𝟙 x)) := @Simple.of_iso _ _ _ _ _ hf (λ_ f)
  exact (simple_obj_iff E.functor (𝟙 x)).1 this

variable {M : MonoidalBicategory B} (hM : M.IsLinear k) [Simple (𝟙 M.tensorUnit.unit)]

include hM in
/-- **An object with a two-sided inverse has simple identity.** -/
theorem simple_id_of_inverses {X Y : B} [IsPresemisimple (X ⟶ X)]
    (hYX : Equivalent B (M.tensorObj Y X) M.tensorUnit.unit)
    (hXY : Equivalent B (M.tensorObj X Y) M.tensorUnit.unit) : Simple (𝟙 X) := by
  have := tensorLeftFunctor_additive hM (𝟙 Y) X X
  let F := tensorLeftFunctor M (𝟙 Y) X X
  have hS : Simple (𝟙 (M.tensorObj Y X)) := simple_id_of_equivalent hYX
  have hS' : Simple (F.obj (𝟙 X)) := @Simple.of_iso _ _ _ _ _ hS (M.tensorIdIso Y X)
  refine simple_id_of_detecting F (fun p hp => ?_) fun p q h0 ⟨u⟩ => ?_
  · obtain ⟨e, e', ⟨η⟩, ⟨ε⟩⟩ := hXY
    have := tensorLeftFunctor_additive hM (𝟙 X) (M.tensorObj Y X) (M.tensorObj Y X)
    -- `p` is, up to equivalences, the product of `𝟙 (X ⊗ Y)` with `p`
    have h1 : IsZero (M.tensorHom (𝟙 (M.tensorObj X Y)) p) := by
      have h : IsZero (M.tensorHom (M.tensorHom (𝟙 X) (𝟙 Y)) p ≫ M.assocApp X Y X) :=
        (isZero_comp_right k _
          ((tensorLeftFunctor M (𝟙 X) (M.tensorObj Y X) (M.tensorObj Y X)).map_isZero hp)).of_iso
          (M.assocNat (𝟙 X) (𝟙 Y) p)
      refine ((isZero_comp_left k h (M.assocInvApp X Y X)).of_iso ?_)
      exact M.tensorHomIso (M.tensorIdIso X Y).symm (Iso.refl p) ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso _ (M.assocHomInvId X Y X).symm ≪≫ (α_ _ _ _).symm
    have h2 : IsZero (M.tensorHom (𝟙 M.tensorUnit.unit) p) :=
      (isZero_comp_left k (isZero_comp_right k (M.tensorHom e' (𝟙 X)) h1)
        (M.tensorHom e (𝟙 X))).of_iso
        (M.tensorHomIso (ε.symm ≪≫ whiskerRightIso (ρ_ e').symm e)
            ((λ_ p).symm ≪≫ (ρ_ (𝟙 X ≫ p)).symm) ≪≫
          (tensorator M.tensor _ _ _ _).symm ≪≫
          whiskerRightIso (tensorator M.tensor _ _ _ _).symm _)
    refine ((isZero_comp_right k (M.lInv X) (isZero_comp_left k h2
      (M.tensorUnit.lApp X))).of_iso ?_)
    exact (λ_ p).symm ≪≫ whiskerRightIso (M.lInvHomId X).symm p ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (M.tensorUnit.lNat p).symm
  · refine (F.map_isZero h0).of_iso ?_
    exact (ρ_ (F.obj p)).symm ≪≫ whiskerLeftIso _ ((M.tensorIdIso Y X).symm ≪≫ u.symm) ≪≫
      M.compLeftId Y p q

end HigherFusion.Reduction
