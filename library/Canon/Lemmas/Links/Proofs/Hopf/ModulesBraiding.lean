import Canon.Lemmas.SharedLemmasB.Proofs.CentralModules
import Canon.Lemmas.Hopf.DoubleRMatrix

/-!
# The braiding of modules over the central Hopf monad and of representations

The library has two braidings that come from an R-matrix.

* `Hopf.FDRep.braidedCategory` is the braiding of the finite-dimensional representations of a
  quasitriangular Hopf algebra.
* `CategoryTheory.Centralizer.Structure.modulesBraidingIso` is the braiding of the modules over the
  central Hopf monad of a rigid monoidal category.

They agree on the inputs that they have in common.

* Let `(A, R)` be a quasitriangular Hopf algebra. A representation of `A` is a module over the
  central Hopf monad of the representations of `A`, through its half-braiding given by `R`. The
  braiding of two representations is their braiding as modules.
* Let `H` be a finite-dimensional Hopf algebra. The modules over the central Hopf monad of the
  representations of `H` are the representations of the Drinfeld double of `H`, and the two
  categories are equivalent as braided monoidal categories. Here the tensor products are reversed on
  one side, because the double acts by half-braidings on the right.

## Main definitions

* `Published.Links.ModulesBraiding.equivalence`: the equivalence between the representations of the
  Drinfeld double and the modules over the central Hopf monad.

## Main results

* `Published.Links.ModulesBraiding.modulesBraidingIso_ofRep`: the first agreement.
* `Published.Links.ModulesBraiding.equivalenceBraided`: the second agreement, the braided monoidal
  structure of the equivalence.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite CentralMonad Hopf Hopf.DoubleCenter

universe v u

noncomputable section

namespace Published.Links.ModulesBraiding

attribute [local instance] Monad.Algebra.monoidalCategory

/-- The braiding `CategoryTheory.Centralizer.Structure.modulesBraidingIso` of the modules that are
given by two objects of a braided rigid category and their half-braidings is the braiding of the
objects. -/
theorem modulesBraidingIso_ofBraided {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] {Z : Centralizer C} (s : Z.Structure)
    [s.toMonad.IsBimonad] (X Y : C) :
    let F := Center.ofBraided C ⋙ s.toModules
    (s.modulesBraidingIso (F.obj X) (F.obj Y)).hom.f = (β_ X Y).hom :=
  SharedLemmasB.CentralModules.modulesBraidingIso_toModules s _ _

/-- Let `R` be a universal R-matrix of a Hopf algebra `A`. The braiding
`Hopf.FDRep.braidedCategory` of two representations of `A` is the braiding
`CategoryTheory.Centralizer.Structure.modulesBraidingIso` of the modules over the central Hopf monad
of the representations of `A` that are given by the two representations and their half-braidings. -/
theorem modulesBraidingIso_ofRep {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    {R : TensorProduct k A A} (hR : IsUniversalRMatrix k R) [LeftRigidCategory (FDRep k A)]
    {Z : Centralizer (FDRep k A)} (s : Z.Structure) [s.toMonad.IsBimonad] (M N : FDRep k A) :
    letI : RigidCategory (FDRep k A) := {}
    letI := FDRep.braidedCategory hR
    let F := Center.ofBraided (FDRep k A) ⋙ s.toModules
    (s.modulesBraidingIso (F.obj M) (F.obj N)).hom.f = (β_ M N).hom :=
  letI : RigidCategory (FDRep k A) := {}
  letI := FDRep.braidedCategory hR
  modulesBraidingIso_ofBraided s M N

section Opposite

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A functor between monoidal categories as a functor between their monoidal opposites. -/
def opposite (F : C ⥤ D) : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ :=
  unmopFunctor C ⋙ F ⋙ mopFunctor D

/-- A monoidal functor is monoidal for the reversed tensor products. -/
@[instance_reducible]
def oppositeMonoidal (F : C ⥤ D) [F.Monoidal] : (opposite F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := (Functor.Monoidal.εIso F).mop
    μIso X Y := (Functor.Monoidal.μIso F Y.unmop X.unmop).mop
    μIso_hom_natural_left f X :=
      Quiver.Hom.unmop_inj (Functor.LaxMonoidal.μ_natural_right F X.unmop f.unmop)
    μIso_hom_natural_right X f :=
      Quiver.Hom.unmop_inj (Functor.LaxMonoidal.μ_natural_left F f.unmop X.unmop)
    associativity X Y Z :=
      Quiver.Hom.unmop_inj (Functor.LaxMonoidal.associativity_inv F Z.unmop Y.unmop X.unmop)
    left_unitality X := Quiver.Hom.unmop_inj (Functor.LaxMonoidal.right_unitality F X.unmop)
    right_unitality X := Quiver.Hom.unmop_inj (Functor.LaxMonoidal.left_unitality F X.unmop) }

/-- A braided functor is braided for the reversed tensor products. -/
@[instance_reducible]
def oppositeBraided [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] :
    (opposite F).Braided where
  __ := oppositeMonoidal F
  braided X Y := Quiver.Hom.unmop_inj (Functor.LaxBraided.braided Y.unmop X.unmop)

end Opposite

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

section Center

variable (k H) in
/-- The trivial representation of the Drinfeld double is the unit of the centre. -/
def unitIso : 𝟙_ (Center (FDRep k H)ᴹᵒᵖ)ᴹᵒᵖ ≅ (toRightCenter k H).obj (𝟙_ _) :=
  let f : 𝟙_ (Center (FDRep k H)ᴹᵒᵖ) ⟶ ((toRightCenter k H).obj (𝟙_ _)).unmop :=
    ⟨(restrictUnitIso k H).hom.mop, rightHalfBraiding_unit⟩
  have : IsIso f.f := inferInstanceAs (IsIso (restrictUnitIso k H).hom.mop)
  (Center.isoMk f).mop

/-- The tensor product of two representations of the Drinfeld double is their tensor product in the
centre. -/
def tensorIso (M N : FDRep k (DrinfeldDouble k H)) :
    (toRightCenter k H).obj M ⊗ (toRightCenter k H).obj N ≅ (toRightCenter k H).obj (M ⊗ N) :=
  let f : ((toRightCenter k H).obj N).unmop ⊗ ((toRightCenter k H).obj M).unmop ⟶
      ((toRightCenter k H).obj (M ⊗ N)).unmop :=
    ⟨(restrictTensorIso M N).hom.mop, fun Y => rightHalfBraiding_tensorObj M N Y⟩
  have : IsIso f.f := inferInstanceAs (IsIso (restrictTensorIso M N).hom.mop)
  (Center.isoMk f).mop

omit [FiniteDimensional k H] in
/-- Morphisms of the centre with the same underlying linear map are equal. -/
theorem rightCenter_ext {X Y : (Center (FDRep k H)ᴹᵒᵖ)ᴹᵒᵖ} {f g : X ⟶ Y}
    (h : f.unmop.f.unmop.1 = g.unmop.f.unmop.1) : f = g :=
  Quiver.Hom.unmop_inj (Center.ext _ _ (Quiver.Hom.unmop_inj (FDRep.hom_ext h)))

variable (k H) in
/-- The functor from the representations of the Drinfeld double of `H` to the centre of the
representations of `H` is monoidal. -/
@[instance_reducible]
def toRightCenterMonoidal : (toRightCenter k H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := unitIso k H
    μIso := tensorIso
    μIso_hom_natural_left _ _ := rightCenter_ext rfl
    μIso_hom_natural_right _ _ := rightCenter_ext rfl
    associativity X Y Z := by
      refine Quiver.Hom.unmop_inj (Center.ext _ _ ?_)
      rw [unmop_comp (f := (α_ _ _ _).hom), Center.comp_f, unmop_hom_associator,
        Center.associator_inv_f]
      exact Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    left_unitality X := rightCenter_ext
      (congrArg (fun t => (TensorProduct.lid k X.V).toLinearMap ∘ₗ t) TensorProduct.map_id).symm
    right_unitality X := rightCenter_ext
      (congrArg (fun t => (TensorProduct.rid k X.V).toLinearMap ∘ₗ t) TensorProduct.map_id).symm }

variable (k H) in
/-- The functor from the representations of the Drinfeld double of `H` to the centre of the
representations of `H` is braided. -/
@[instance_reducible]
def toRightCenterBraided :
    letI := FDRep.braidedCategory (DrinfeldDouble.isUniversalRMatrix_rMatrix k H)
    (toRightCenter k H).Braided :=
  letI := FDRep.braidedCategory (DrinfeldDouble.isUniversalRMatrix_rMatrix k H)
  { toRightCenterMonoidal k H with
    braided := fun M N => Quiver.Hom.unmop_inj (Center.ext _ _ (Quiver.Hom.unmop_inj
      (braiding_eq_rightHalfBraiding _ M N))) }

end Center

section Modules

variable [RigidCategory (FDRep k H)ᴹᵒᵖ] {Z : Centralizer (FDRep k H)ᴹᵒᵖ} (s : Z.Structure)

/-- The equivalence between the representations of the Drinfeld double of `H` and the modules over
the central Hopf monad of the representations of `H`. A representation goes to a module on its
restriction to `H`, and both composites are equal to the identity. -/
def equivalence : FDRep k (DrinfeldDouble k H) ≌ s.toMonad.Algebraᴹᵒᵖ :=
  have h : (toRightCenter k H ⋙ opposite s.toModules) ⋙ opposite s.toCenter ⋙ ofRightCenter k H =
      𝟭 _ := by
    change toRightCenter k H ⋙ opposite (s.toModules ⋙ s.toCenter) ⋙ ofRightCenter k H = _
    rw [s.toModules_comp_toCenter]
    exact toRightCenter_ofRightCenter
  have h' : (opposite s.toCenter ⋙ ofRightCenter k H) ⋙ toRightCenter k H ⋙
      opposite s.toModules = 𝟭 _ := by
    change opposite s.toCenter ⋙ (ofRightCenter k H ⋙ toRightCenter k H) ⋙
      opposite s.toModules = _
    rw [ofRightCenter_toRightCenter]
    change opposite (s.toCenter ⋙ s.toModules) = _
    rw [s.toCenter_comp_toModules]
    rfl
  CategoryTheory.Equivalence.mk _ _ (eqToIso h.symm) (eqToIso h')

/-- A representation of the Drinfeld double of `H` goes to a module on its restriction to `H`. -/
theorem equivalence_functor_obj (M : FDRep k (DrinfeldDouble k H)) :
    ((equivalence s).functor.obj M).unmop.A = mop (restrictObj M) :=
  rfl

variable [s.toMonad.IsBimonad]

/-- The equivalence between the representations of the Drinfeld double of `H`, braided by
`Hopf.FDRep.braidedCategory`, and the modules over the central Hopf monad of the representations of
`H`, braided by `CategoryTheory.Centralizer.Structure.modulesBraidingIso`, is braided. -/
@[instance_reducible]
def equivalenceBraided :
    letI := FDRep.braidedCategory (DrinfeldDouble.isUniversalRMatrix_rMatrix k H)
    letI := s.modulesBraiding
    (equivalence s).functor.Braided :=
  letI := FDRep.braidedCategory (DrinfeldDouble.isUniversalRMatrix_rMatrix k H)
  letI := s.modulesBraiding
  letI := toRightCenterBraided k H
  letI := s.toModulesBraided
  letI := oppositeBraided s.toModules
  inferInstanceAs (toRightCenter k H ⋙ opposite s.toModules).Braided

end Modules

end Published.Links.ModulesBraiding
