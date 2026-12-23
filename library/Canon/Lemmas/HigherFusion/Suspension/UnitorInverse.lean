/-
Values of any inverse of the right unitor of the chosen products.
-/
import Canon.Lemmas.HigherFusion.Suspension.Value
import Canon.Lemmas.TensorCat.Suspension.Unitors

/-!
# Inverses of the right unitor at objects

The monoidal bicategory of chosen products keeps an inverse of each right unitor of which only the
counit is known. The right unitor is fully faithful, so the counit says that such an inverse sends
`x` to `x ⊠ 1`; read in this way the counit is carried.

## Main definitions

* `HigherFusion.Suspension.mapsRightInverse`: the value at an object, with
  `carried_rightCounit`.
-/

universe w v u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory TensorCat TensorCat.Suspension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [IsFiniteAbelian k A] [IsSemisimple A] (P : Products.{w, v, u} k A)
  {X : SemisimpleModuleCat.{v, u} k A}

/-- The right unitor is an equivalence of categories. -/
theorem isEquivalence_rightHom_functor : (P.rightHom X).functor.IsEquivalence :=
  let ⟨G, ⟨e₁⟩, ⟨e₂⟩⟩ := P.isEquivalence_rightHom X
  (CategoryTheory.Equivalence.mk (P.rightHom X).functor G.functor
    ⟨e₁.hom.1, e₁.inv.1, congrArg Subtype.val e₁.hom_inv_id, congrArg Subtype.val e₁.inv_hom_id⟩
    ⟨e₂.hom.1, e₂.inv.1, congrArg Subtype.val e₂.hom_inv_id,
      congrArg Subtype.val e₂.inv_hom_id⟩).isEquivalence_functor

variable {G : X ⟶ P.obj X (regular k A)} (c : G ≫ P.rightHom X ≅ 𝟙 X)

/-- An inverse of the right unitor with counit `c` sends `x` to `x ⊠ 1`. -/
@[instance_reducible]
def mapsRightInverse (x : X.carrier) : Maps G x (P.pure x (𝟙_ A)) :=
  letI := isEquivalence_rightHom_functor P (X := X)
  ⟨(P.rightHom X).functor.preimageIso
    ({ hom := c.hom.1.app x
       inv := c.inv.1.app x
       hom_inv_id := congrArg (fun t : G ≫ P.rightHom X ⟶ G ≫ P.rightHom X => t.1.app x)
         c.hom_inv_id
       inv_hom_id := congrArg (fun t : 𝟙 X ⟶ 𝟙 X => t.1.app x) c.inv_hom_id } ≪≫
      (P.boxRightOne x).symm)⟩

theorem map_mapsRightInverse (x : X.carrier) :
    (P.rightHom X).functor.map (mapsRightInverse P c x).iso.hom ≫ (P.boxRightOne x).hom =
      c.hom.1.app x := by
  let h := isEquivalence_rightHom_functor P (X := X)
  change (P.rightHom X).functor.map ((P.rightHom X).functor.preimage
    (c.hom.1.app x ≫ (P.boxRightOne x).inv)) ≫ _ = _
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id]
  exact Category.comp_id _

/-- The counit is carried. -/
theorem carried_rightCounit (x : X.carrier) :
    letI := mapsRightInverse P c x
    Carried x c.hom :=
  (Category.comp_id _).trans (map_mapsRightInverse P c x).symm

end HigherFusion.Suspension

end
