import Canon.Lemmas.Links2.Proofs.Equivariantization.InducedModule
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedFree
import Canon.Published2.DeEquivariantization.InducedFree

/-!
# Induced modules of equivariant objects

A finite group `G` acts on a linear monoidal category `C`.  For an equivariant object `X` the module
induced from the underlying object of `X` is the free module `A ⊗ X` over the algebra `A` of
functions on `G`.  The proofs write this isomorphism with the points of the algebra; officially its
inverse extends a morphism from `X`.  The two agree when the points are the delta functions.

## Main results

* `Published2.Links.EquivariantInduction.indFreeNatIso_eq`: the natural isomorphisms agree.
* `Published2.Links.EquivariantInduction.indFreeIso_eq`: so they do at each equivariant object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Gauging

universe v u w

noncomputable section

namespace Published2.Links.EquivariantInduction

/-- Let the points `p i` of `A` and the coordinates `v j` of `A` be dual to each other.  The points
take the sum of copies `P i` of an object `Y` to `A ⊗ Y`, and the coordinates take it back. -/
private theorem desc_comp_diagonalAction {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {J : Type w} [DecidableEq J] {P : J → C}
    [HasBiproduct P] {A Y : C} (w : ∀ j, P j ≅ Y) {p : J → (𝟙_ C ⟶ A)} {v : J → (A ⟶ 𝟙_ C)}
    (h : ∀ i j, p i ≫ v j = if i = j then 𝟙 _ else 0) :
    biproduct.desc (fun j => (w j).hom ≫ (λ_ Y).inv ≫ p j ▷ Y) ≫
      A ◁ biproduct.lift (fun j => (w j).inv) ≫ DeEquivariantization.diagonalAction P v =
        𝟙 (⨁ P) := by
  refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
  rw [biproduct.ι_desc_assoc, Category.comp_id, DeEquivariantization.diagonalAction]
  simp only [Category.assoc, biproduct.lift_π]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, biproduct.lift_π,
    MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
    ← comp_whiskerRight_assoc, h]
  obtain rfl | hij := eq_or_ne i j
  · simp
  · simp [biproduct.ι_π_ne _ hij, hij]

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {a : GroupAction G C} {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  {P : RegularPoints T}
  (hP : ∀ x, P.point x = e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single x (1 : k) : G → k))
  [HasFiniteBiproducts C] [MonoidalPreadditive C] [∀ g, (a.F g).Linear k]
  [∀ g, (a.F g).Additive]

/-- **Induced modules of equivariant objects are free, naturally.**  In the setting of
`Published2.Links.EquivariantInduction.indModuleFunctorIso`, which identifies the induced modules of
the proofs with the official ones, the natural isomorphism of the proofs from the induced modules of
the equivariant objects to the free modules is the official one. -/
theorem indFreeNatIso_eq : P.indFreeNatIso =
    Functor.isoWhiskerLeft (Equivariant.forget a) (indModuleFunctorIso he hP) ≪≫
      DeEquivariantization.inducedFreeIso he := by
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  refine (Iso.comp_inv_eq ((DeEquivariantization.inducedFreeIso he).app X)).1 ?_
  exact Mod.hom_ext _ _ (Equivariant.hom_ext (desc_comp_diagonalAction X.u (p := P.point)
    (v := DeEquivariantization.value he) fun x y => copoint_eq_value he hP y ▸ P.point_copoint x y))

/-- **The induced module of an equivariant object is free.**  For each equivariant object the
isomorphism of the proofs from its induced module to the free module is the official one. -/
theorem indFreeIso_eq (X : Equivariant a) : P.indFreeIso X =
    (indModuleFunctorIso he hP).app X.obj ≪≫ (DeEquivariantization.inducedFreeIso he).app X :=
  congrArg (fun i : Equivariant.forget a ⋙ P.indModuleFunctor ≅ _ => i.app X)
    (indFreeNatIso_eq he hP)

end Published2.Links.EquivariantInduction
