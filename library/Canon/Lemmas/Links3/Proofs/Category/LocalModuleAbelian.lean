import Canon.Lemmas.Links3.Proofs.Category.LocalModuleBraiding
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModulesFusion
import Canon.Published3.TensorCat.LocalModuleAbelian

/-!
# The abelian category of local modules

Let `A` be a separable commutative algebra of a braided fusion category. The proofs make an abelian
category of the local `A`-modules that are direct summands of free modules; the official one is made
of all local modules. The functor that takes a summand to its underlying local module is an
equivalence and respects the addition of morphisms, which is all the data that an abelian category
adds to a category.

## Main results

* `Published3.Links.LocalModuleAbelian.isEquivalence_additive`: the two abelian categories are
  equivalent.
-/

universe w v u

open CategoryTheory MonoidalCategory Canon Canon.CentralAlgebra

namespace Published3.Links.LocalModuleAbelian

variable {k : Type w} [Field k] {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]
  [BraidedCategory Q] [Abelian Q] [Linear k Q] [MonoidalPreadditive Q] [MonoidalLinear k Q]
  {A : Q} [MonObj A]

omit [Linear k Q] [MonoidalLinear k Q] in
/-- The map of underlying objects of a sum of maps of direct summands of free modules. -/
theorem mapHom_add {P R : ModuleCompletion (centralOf A)} (f g : P ⟶ R) :
    LocalModules.mapHom (f + g) = LocalModules.mapHom f + LocalModules.mapHom g := by
  change LocalModules.ι P ≫ (LocalModules.under f.f + LocalModules.under g.f) ≫ LocalModules.π R = _
  rw [Preadditive.add_comp, Preadditive.comp_add]
  rfl

variable [RigidCategory Q] [Canon.IsFusionCategory k Q] [IsCommMonObj A]

/-- **The abelian category of local modules** of the proofs is the official one: the functor that
takes a local direct summand of a free module to its underlying local module is an equivalence and
respects the addition of morphisms. -/
theorem isEquivalence_additive (hA : CentralAlgebra.IsSeparable (centralOf A)) :
    (LocalModuleBraiding.functor A).IsEquivalence ∧
      @Functor.Additive (Canon.LocalModules A) (TensorCat.LocalMod A) _ _
        (Canon.LocalModules.abelian (k := k) hA).toPreadditive (localModAbelian A).toPreadditive
        (LocalModuleBraiding.functor A) := by
  obtain ⟨s, h, hl, hr⟩ := id hA
  refine ⟨LocalModuleBraiding.isEquivalence ⟨s, h, hl.symm, hr.symm⟩,
    @Functor.Additive.mk _ _ _ _ (_) (_) _ ?_⟩
  intro P R f g
  exact TensorCat.LocalMod.hom_ext (mapHom_add f.hom g.hom)

end Published3.Links.LocalModuleAbelian
