import Canon.Lemmas.SharedLemmasB.Proofs.CrossedCategories
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Centralizer
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.TensorCat.Gauging.EquivariantBraiding

/-!
# The braiding of the equivariantization of a crossed braided category

`TensorCat.BraidedGCrossed.flipHom` exchanges an object of a braided `G`-crossed category with an
equivariant one.  These exchanges are the components of the braiding of the equivariantization, in
both of its official forms: the braidings that satisfy
`TensorCat.BraidedGCrossed.IsEquivariantBraiding`, and the morphisms
`CategoryTheory.MonoidalCategory.GCrossedBraiding.equivariantBraiding` of a crossed braiding over a
faithful grading by a finite group.  The condition `TensorCat.BraidedGCrossed.BraidingRule` on a
braiding of the equivariantization is `TensorCat.BraidedGCrossed.IsEquivariantBraiding`.

## Main results

* `Published2.Links.EquivariantBraiding.braidingRule_iff`
* `Published2.Links.EquivariantBraiding.isEquivariantBraiding_iff_flipHom`
* `Published2.Links.EquivariantBraiding.exists_crossed_eq_iff`,
  `Published2.Links.EquivariantBraiding.flipHom_eq_equivariantBraiding`
-/

noncomputable section

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open SharedLemmasB.CrossedCategories (toBraidedGCrossed ofBraidedGCrossed
  toBraidedGCrossed_ofBraidedGCrossed)

namespace Published2.Links.EquivariantBraiding

section Rule

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The condition `TensorCat.BraidedGCrossed.BraidingRule` on a braiding of the equivariantization
is `TensorCat.BraidedGCrossed.IsEquivariantBraiding`. -/
theorem braidingRule_iff [b : BraidedCategory (Equivariant S.action)] :
    S.BraidingRule ↔ S.IsEquivariantBraiding b :=
  Iff.rfl

/-- A braiding of the equivariantization is induced by the crossed braiding, in the sense of
`TensorCat.BraidedGCrossed.IsEquivariantBraiding`, exactly when its components are the exchanges
`TensorCat.BraidedGCrossed.flipHom`. -/
theorem isEquivariantBraiding_iff_flipHom (b : BraidedCategory (Equivariant S.action)) :
    S.IsEquivariantBraiding b ↔
      ∀ X Y : Equivariant S.action, (b.braiding X Y).hom.1 = S.flipHom X.obj Y := by
  constructor
  · intro h X Y
    refine (S.existsUnique_flip X.obj Y).unique (fun g W hW j => ?_)
      fun g W hW j => S.whiskerRight_comp_flipHom hW j Y
    rw [h X Y g W hW j, S.degreeFlipIso_hom, Category.assoc]
  · intro h X Y g W hW j
    rw [h, S.whiskerRight_comp_flipHom hW j Y, S.degreeFlipIso_hom, Category.assoc]

end Rule

section Faithful

attribute [local instance] Fintype.ofFinite

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  [MonoidalPreadditive C] (E : GCrossedBraiding k G C)

/-- A crossed braiding over a faithful grading by a finite group, as a braided `G`-crossed category
in the sense of `TensorCat.BraidedGCrossed`. -/
def crossed : BraidedGCrossed k G C :=
  toBraidedGCrossed E.toBraidedGCrossedCategory

omit [Linear k C] [MonoidalPreadditive C] in
/-- In a category graded by a finite group every object is a direct sum of one homogeneous object
for each degree. -/
theorem exists_iso_biproduct (γ : TensorCat.Grading G C) (X : C) :
    ∃ Y : G → C, (∀ g, γ.component g (Y g)) ∧ Nonempty (X ≅ ⨁ Y) := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine ⟨fun g => ⨁ fun j : {j : Fin n // d j = g} => Y j.1, fun g => ?_,
    ⟨e ≪≫ biproduct.uniqueUpToIso _ hb ≪≫
      biproduct.whiskerEquiv (g := fun p : Σ g, {j : Fin n // d j = g} => Y p.2.1)
        (Equiv.sigmaFiberEquiv d).symm (fun _ => Iso.refl _) ≪≫
      (biproductBiproductIso (fun g => {j : Fin n // d j = g}) fun _ j => Y j.1).symm⟩⟩
  have hYg (j : {j : Fin n // d j = g}) : γ.component g (Y j.1) := by
    have := hY j.1
    rwa [j.2] at this
  exact γ.biproduct_mem g ((biproduct.bicone fun j : {j : Fin n // d j = g} => Y j.1).whisker
    (Fintype.equivFin {j : Fin n // d j = g}).symm)
    ((Bicone.whiskerIsBilimitIff _ _).symm (biproduct.isBilimit _)) fun _ => hYg _

/-- The braided `G`-crossed categories in the sense of `TensorCat.BraidedGCrossed` that come from a
crossed braiding over a faithful grading are those with a faithful grading. -/
theorem exists_crossed_eq_iff (S : BraidedGCrossed k G C) :
    (∃ E : GCrossedBraiding k G C, crossed E = S) ↔ S.grading.IsFaithful := by
  constructor
  · rintro ⟨E, rfl⟩ g
    exact E.exists_not_isZero g
  · intro hS
    let T := ofBraidedGCrossed S
    exact ⟨{
      component := S.grading.component
      isClosedUnderIsomorphisms := S.grading.isClosedUnderIsomorphisms
      hom_eq_zero := fun h _ _ hX hY f => S.grading.eq_zero_of_ne h hX hY f
      exists_iso_biproduct := exists_iso_biproduct S.grading
      tensor_mem := S.grading.tensor_mem
      exists_not_isZero := hS
      toTensorAction := T.toTensorAction
      component_act := T.component_act
      braiding := T.braiding
      braiding_naturality_left := T.braiding_naturality_left
      braiding_naturality_right := T.braiding_naturality_right
      hexagon_right := T.hexagon_right
      hexagon_left := T.hexagon_left
      braiding_act := T.braiding_act }, toBraidedGCrossed_ofBraidedGCrossed S⟩

/-- The equivariant objects in the two forms of a crossed braiding are the same. -/
def equivariantEquiv : E.toTensorAction.Equivariantization ≃ Equivariant (crossed E).action where
  toFun Y := ⟨Y.obj, Y.iso, fun g h => (Y.iso_mul g h).symm⟩
  invFun Y := ⟨Y.obj, Y.u, fun g h => (Y.comm g h).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exchange `TensorCat.BraidedGCrossed.flipHom` of an object with an equivariant one is the
braiding of the equivariantization,
`CategoryTheory.MonoidalCategory.GCrossedBraiding.equivariantBraiding`. -/
theorem flipHom_eq_equivariantBraiding (X : C) (Y : E.toTensorAction.Equivariantization) :
    (crossed E).flipHom X (equivariantEquiv E Y) = E.equivariantBraiding X Y := by
  have hpart (g : G) : (crossed E).grading.component g (E.part X g) :=
    (E.exists_iso_biproduct X).choose_spec.1 g
  have hsum : ∑ g, E.proj X g ≫ E.incl X g = 𝟙 X := by
    calc ∑ g, E.proj X g ≫ E.incl X g = (E.isoBiproduct X).hom ≫
          (∑ g, biproduct.π (E.part X) g ≫ biproduct.ι _ g) ≫ (E.isoBiproduct X).inv := by
          simp only [Grading.proj, Grading.incl, Preadditive.comp_sum, Preadditive.sum_comp,
            Category.assoc]
      _ = 𝟙 X := by
          rw [IsBilimit.total (biproduct.isBilimit (E.part X)), Category.id_comp,
            Iso.hom_inv_id]
  rw [← Category.id_comp ((crossed E).flipHom X (equivariantEquiv E Y)), ← id_whiskerRight,
    ← hsum, sum_whiskerRight, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [comp_whiskerRight, Category.assoc,
    (crossed E).whiskerRight_comp_flipHom (hpart g) (E.incl X g) (equivariantEquiv E Y)]
  rfl

end Faithful

end Published2.Links.EquivariantBraiding
