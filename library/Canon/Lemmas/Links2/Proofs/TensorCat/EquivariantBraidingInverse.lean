/-
The inverse of the braiding of an equivariantization.
-/
import Canon.Lemmas.Links2.Proofs.TensorCat.EquivariantBraiding

/-!
# The inverse of the braiding of an equivariantization

In the proofs `TensorCat.BraidedGCrossed.flipInv` takes an equivariant object back across an object
of a braided `G`-crossed category.  It is the inverse of the official braiding of the
equivariantization, in both of its official forms.

## Main results

* `Published2.Links.EquivariantBraiding.inv_eq_flipInv`: for braidings that satisfy
  `TensorCat.BraidedGCrossed.IsEquivariantBraiding`.
* `Published2.Links.EquivariantBraiding.equivariantBraiding_comp_flipInv`,
  `Published2.Links.EquivariantBraiding.flipInv_comp_equivariantBraiding`: for the morphisms
  `CategoryTheory.MonoidalCategory.GCrossedBraiding.equivariantBraiding`.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Published2.Links.EquivariantBraiding

section Rule

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The inverses of the components of a braiding that is officially induced by the crossed braiding
are the morphisms `TensorCat.BraidedGCrossed.flipInv`. -/
theorem inv_eq_flipInv {b : BraidedCategory (Equivariant S.action)} (h : S.IsEquivariantBraiding b)
    (X Y : Equivariant S.action) : (b.braiding X Y).inv.1 = S.flipInv X.obj Y := by
  rw [← cancel_epi (S.flipIso X.obj Y).hom]
  refine Eq.trans ?_ (S.flipIso X.obj Y).hom_inv_id.symm
  have h1 := congrArg (fun f => f.1) (b.braiding X Y).hom_inv_id
  rwa [show (S.flipIso X.obj Y).hom = (b.braiding X Y).hom.1 from
    ((isEquivariantBraiding_iff_flipHom S b).1 h X Y).symm]

end Rule

section Faithful

attribute [local instance] Fintype.ofFinite

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  [MonoidalPreadditive C] (E : GCrossedBraiding k G C) (X : C)
  (Y : E.toTensorAction.Equivariantization)

/-- The official braiding followed by `TensorCat.BraidedGCrossed.flipInv` is the identity. -/
theorem equivariantBraiding_comp_flipInv :
    E.equivariantBraiding X Y ≫ (crossed E).flipInv X (equivariantEquiv E Y) = 𝟙 (X ⊗ Y.obj) := by
  rw [← flipHom_eq_equivariantBraiding]
  exact ((crossed E).flipIso X (equivariantEquiv E Y)).hom_inv_id

/-- `TensorCat.BraidedGCrossed.flipInv` followed by the official braiding is the identity. -/
theorem flipInv_comp_equivariantBraiding :
    (crossed E).flipInv X (equivariantEquiv E Y) ≫ E.equivariantBraiding X Y = 𝟙 (Y.obj ⊗ X) := by
  rw [← flipHom_eq_equivariantBraiding]
  exact ((crossed E).flipIso X (equivariantEquiv E Y)).inv_hom_id

end Faithful

end Published2.Links.EquivariantBraiding
