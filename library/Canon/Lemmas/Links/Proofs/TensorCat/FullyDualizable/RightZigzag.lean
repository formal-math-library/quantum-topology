import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.LeftZigzag

/-!
# The zigzag on the right member of an adjunction of bimodule categories

In an adjunction of finite bimodule categories the composite of the unit, the inverse of the
associativity equivalence and the counit is isomorphic to the identity of the right member. Written
out on the objects `(n, m ⊠ x)`, this is the zigzag of `Canon.BimoduleZigzagRight`.

## Main results

* `Published.Links.IsFullyDualizable.nonempty_bimoduleZigzagRight`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {F : FinBimodCat k A B}
  {G : FinBimodCat k B A}

attribute [local instance] Canon.BimoduleCategory.regular preservesFiniteColimits_tensorLeft
  preservesFiniteColimits_tensorRight

/-- The zigzag on the right member of an adjunction. -/
theorem nonempty_bimoduleZigzagRight (adj : Adjunction F G) :
    Nonempty (Canon.BimoduleZigzagRight (C := A.toOther.carrier) (D := B.toOther.carrier)
      (M := F.toOther.carrier) (N := G.toOther.carrier)
      (P := adj.GF.toOther.carrier) (Q := adj.FG.toOther.carrier) adj.compGF.toOther
      adj.compFG.toOther (toOtherFunctor adj.unit) (toOtherFunctor adj.counit)
      adj.compGF.isRelativeTensor_toOther adj.compFG.isRelativeTensor_toOther) := by
  obtain ⟨X, Y, cX, cY, h₁, a, a', h₂, ⟨e₁, he₁⟩, ha, -, ⟨ψ⟩, ⟨e₂, he₂⟩, ⟨φ⟩⟩ := adj.right_zigzag
  obtain ⟨ea, ea₁, ea₂, ea₃, ea₄, ea₅, ea₆, ea₇⟩ := exists_iso_of_isAssociator_inv ha ψ
  let c₁ := (Composite.rightUnit G).toHorizontalComposite cX e₁ he₁
  let c₂ := cY.toHorizontalComposite (Composite.leftUnit G) e₂ he₂
  refine ⟨{ ext := cX.toOther.postcomp (toOtherFunctor (a' ≫ h₂))
            iso := fun n' m n => h₂.toFunctor.mapIso (ea n' m n) ≪≫ e₂ _ n
            triangle := fun n c =>
              ((a' ≫ h₂).toFunctor.mapIso (e₁ n c)).symm ≪≫ appIso φ (n ⊙ᵣ c)
            coherent := ?_ }⟩
  refine ⟨fun f m n => map_comp_map_comp h₂.toFunctor (ea₁ f m n) (c₂.naturality_left _ n),
    fun n' _ _ f n => map_comp_map_comp h₂.toFunctor (ea₂ n' f n) (c₂.naturality_left _ n),
    fun n' m _ _ f => map_comp_map_comp h₂.toFunctor (ea₃ n' m f) (c₂.naturality_right _ f),
    fun n' c m n => (map_comp_map_comp h₂.toFunctor (ea₄ n' c m n)
      (c₂.naturality_left _ n)).symm.trans (map_map_comp_comp h₂.toFunctor a'.toFunctor _ _ _),
    fun n' m d n => comp_comp_comp_eq_of_comp_eq_id (i := MonoidalLeftAction.actionAssocIso
        (C := B.carrier) (adj.counit.toFunctor.obj ((adj.compFG.functor.functor.obj n').obj m)) d n)
      ?_ (map_comp_map_comp h₂.toFunctor (ea₅ n' m d n) (leftTarget_balance he₂ d _ n)),
    fun d n' m n => leftLineator_comp a'.toFunctor h₂.toFunctor d (ea₆ d n' m n)
      (leftTarget_left he₂ d _ n),
    fun n' m n c => (rightLineator_comp a'.toFunctor h₂.toFunctor c (ea₇ n' m n c)
      (leftTarget_right he₂ _ n c)).trans (comp_map_comp_comp_eq (a' ≫ h₂).toFunctor _ _ _ _),
    fun f c => map_comp_inv_comp (a' ≫ h₂).toFunctor (c₁.naturality_left f c)
      (φ.hom.1.naturality _),
    fun n _ _ f => map_comp_inv_comp (a' ≫ h₂).toFunctor (c₁.naturality_right n f)
      (φ.hom.1.naturality _),
    fun n c' c => comp_comp_comp_eq_of_inv (i := αᵣ n c' c)
      (((a' ≫ h₂).toFunctor.map_comp_assoc _ _ _).symm.trans
        (map_comp_inv_comp (a' ≫ h₂).toFunctor (rightSource_balance he₁ n c' c)
          (φ.hom.1.naturality _))),
    fun d n c => leftLineator_triangle h₁.toFunctor (a' ≫ h₂).toFunctor d
      (rightSource_left he₁ d n c) (comp_comp_eq_of_comp_id (φ.hom.1.naturality _)
        ((toOtherTransformation φ.hom).left_comm d (n ⊙ᵣ c))),
    fun n c c' => comp_comp_comp_eq_of_inv (i := αᵣ n c c')
      ((comp_map_comp_comp_eq (a' ≫ h₂).toFunctor _ _ _ _).symm.trans
        (rightLineator_triangle h₁.toFunctor (a' ≫ h₂).toFunctor c' (rightSource_right he₁ n c c')
          (comp_comp_eq_of_comp_id (φ.hom.1.naturality _)
            ((toOtherTransformation φ.hom).right_comm (n ⊙ᵣ c) c'))))⟩
  exact actionHomLeft_comp_eq_id (C := B.carrier) (comp_comp_comp_eq_id
    (map_comp_map_eq_id (Functor.RightLinear.δᵣ_comp_μᵣ _ m d) adj.counit.toFunctor)
    (Functor.RightLinear.δᵣ_comp_μᵣ adj.counit.toFunctor _ d)) n

end Published.Links.IsFullyDualizable
