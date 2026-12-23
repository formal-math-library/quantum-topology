import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.AssociatorLaws
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.UnitLaws
import Canon.Other.Proofs.HigherCategory.TensorMorita.Adjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced

/-!
# The zigzag on the left member of an adjunction of bimodule categories

In an adjunction of finite bimodule categories the composite of the unit, the associativity
equivalence and the counit is isomorphic to the identity of the left member. Written out on the
objects `(m ⊠ n, x)`, this is the zigzag of `Canon.BimoduleZigzagLeft`.

## Main results

* `Published.Links.IsFullyDualizable.nonempty_bimoduleZigzagLeft`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {F : FinBimodCat k A B}
  {G : FinBimodCat k B A}

/-- Tensoring with an object from the left is right exact. -/
theorem preservesFiniteColimits_tensorLeft (A : FinTensorCat.{w, w, w + 1} k) (X : A.carrier) :
    Limits.PreservesFiniteColimits (tensorLeft X) :=
  (A.tensor_bilinear.1 X).2.2

/-- Tensoring with an object from the right is right exact. -/
theorem preservesFiniteColimits_tensorRight (A : FinTensorCat.{w, w, w + 1} k) (X : A.carrier) :
    Limits.PreservesFiniteColimits (tensorRight X) :=
  (A.tensor_bilinear.2 X).2.2

attribute [local instance] Canon.BimoduleCategory.regular preservesFiniteColimits_tensorLeft
  preservesFiniteColimits_tensorRight

/-- The zigzag on the left member of an adjunction. -/
theorem nonempty_bimoduleZigzagLeft (adj : Adjunction F G) :
    Nonempty (Canon.BimoduleZigzagLeft (C := A.toOther.carrier) (D := B.toOther.carrier)
      (M := F.toOther.carrier) (N := G.toOther.carrier)
      (P := adj.GF.toOther.carrier) (Q := adj.FG.toOther.carrier) adj.compGF.toOther
      adj.compFG.toOther (toOtherFunctor adj.unit) (toOtherFunctor adj.counit)
      adj.compGF.isRelativeTensor_toOther adj.compFG.isRelativeTensor_toOther) := by
  obtain ⟨X, Y, cX, cY, h₁, a, h₂, ⟨e₁, he₁⟩, ha, ⟨e₂, he₂⟩, ⟨φ⟩⟩ := adj.left_zigzag
  obtain ⟨ea, ea₁, ea₂, ea₃, ea₄, ea₅, ea₆, ea₇⟩ := exists_iso_of_isAssociator ha
  let c₁ := (Composite.leftUnit F).toHorizontalComposite cX e₁ he₁
  let c₂ := cY.toHorizontalComposite (Composite.rightUnit F) e₂ he₂
  refine ⟨{ ext := cX.toOther.postcomp (toOtherFunctor (a ≫ h₂))
            iso := fun m' n m => h₂.toFunctor.mapIso (ea m' n m) ≪≫ e₂ m' _
            triangle := fun c m =>
              ((a ≫ h₂).toFunctor.mapIso (e₁ c m)).symm ≪≫ appIso φ (c ⊙ₗ m)
            coherent := ?_ }⟩
  refine ⟨fun f n x => map_comp_map_comp h₂.toFunctor (ea₁ f n x) (c₂.naturality_left f _),
    fun m _ _ f x => map_comp_map_comp h₂.toFunctor (ea₂ m f x) (c₂.naturality_right m _),
    fun m n _ _ f => map_comp_map_comp h₂.toFunctor (ea₃ m n f) (c₂.naturality_right m _),
    fun m d n x => map_comp_map_comp h₂.toFunctor (ea₄ m d n x) (rightTarget_balance he₂ m d _ _),
    fun m n c x =>
      (map_comp_map_comp h₂.toFunctor (ea₅ m n c x) (c₂.naturality_right m _)).symm.trans
        (map_map_comp_comp h₂.toFunctor a.toFunctor _ _ _),
    fun c m n x => (leftLineator_comp a.toFunctor h₂.toFunctor c (ea₆ c m n x)
      (rightTarget_left he₂ c m _)).trans (comp_map_comp_comp_eq (a ≫ h₂).toFunctor _ _ _ _),
    fun m n x d => rightLineator_comp a.toFunctor h₂.toFunctor d (ea₇ m n x d)
      (rightTarget_right he₂ m _ d _),
    fun f m => map_comp_inv_comp (a ≫ h₂).toFunctor (c₁.naturality_left f m)
      (φ.hom.1.naturality _),
    fun c _ _ f => map_comp_inv_comp (a ≫ h₂).toFunctor (c₁.naturality_right c f)
      (φ.hom.1.naturality _),
    fun c c' m => map_comp_eq_of_map_comp_comp_eq (a ≫ h₂).toFunctor
      (map_comp_map_eq_id (Functor.RightLinear.μᵣ_comp_δᵣ adj.unit.toFunctor c c')
        (cX.functor.functor.flip.obj m))
      (map_comp_inv_comp (a ≫ h₂).toFunctor (leftSource_balance he₁ c c' m)
        (φ.hom.1.naturality _)),
    fun c' c m => comp_comp_comp_eq_of_inv (i := αₗ c' c m)
      ((comp_map_comp_comp_eq (a ≫ h₂).toFunctor _ _ _ _).symm.trans
        (leftLineator_triangle h₁.toFunctor (a ≫ h₂).toFunctor c' (leftSource_left he₁ c' c m)
          (comp_comp_eq_of_comp_id (φ.hom.1.naturality _)
            ((toOtherTransformation φ.hom).left_comm c' (c ⊙ₗ m))))),
    fun c m d => rightLineator_triangle h₁.toFunctor (a ≫ h₂).toFunctor d
      (leftSource_right he₁ c m d) (comp_comp_eq_of_comp_id (φ.hom.1.naturality _)
        ((toOtherTransformation φ.hom).right_comm (c ⊙ₗ m) d))⟩

end Published.Links.IsFullyDualizable
