/-
The Drinfeld centre of the modules over a commutative ring.
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The Drinfeld centre of the modules over a commutative ring

For a commutative ring `R` every half-braiding on an `R`-module is the flip: the half-braiding
at `R` is determined by the unit laws, and naturality along `R ⟶ U`, `r ↦ r • u`, carries this
to every module `U`.  So the centre of `R`-modules is equivalent to the modules, and for a
field the centre of the vector spaces is the vector spaces.

* `FurtherTheory.halfBraiding_moduleCat_tmul`: every half-braiding sends `x ⊗ u` to `u ⊗ x`.
* `FurtherTheory.halfBraiding_moduleCat_eq`: in the centre, every half-braiding is the symmetry.
* `FurtherTheory.ofBraided_moduleCat_isEquivalence`: the embedding of `R`-modules into their
  centre is an equivalence.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat DrinfeldCenter

universe u

variable {R : Type u} [CommRing R]

/-- A half-braiding on a module, at the ring itself, is the flip. -/
theorem halfBraiding_moduleCat_unit_tmul {M : ModuleCat.{u} R} (b : HalfBraiding M) (x : M) :
    (b.β (𝟙_ (ModuleCat.{u} R))).hom (TensorProduct.tmul R x (1 : R)) =
      TensorProduct.tmul R (1 : R) x := by
  rw [HalfBraiding.β_tensorUnit_hom_eq b]
  change (ModuleCat.Hom.hom (λ_ M).inv) ((1 : R) • x) = _
  rw [one_smul]
  rfl

/-- Every half-braiding on a module over a commutative ring is the flip. -/
theorem halfBraiding_moduleCat_tmul {M : ModuleCat.{u} R} (b : HalfBraiding M)
    (U : ModuleCat.{u} R) (x : M) (u : U) :
    (b.β U).hom (TensorProduct.tmul R x u) = TensorProduct.tmul R u x := by
  have h := congrArg (fun g => g.hom (TensorProduct.tmul R x (1 : R)))
    (b.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton R U u) :
      𝟙_ (ModuleCat.{u} R) ⟶ U))
  have e := halfBraiding_moduleCat_unit_tmul b x
  change (b.β U).hom.hom (TensorProduct.tmul R x ((1 : R) • u)) =
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R U u) ▷ M).hom
      ((b.β (𝟙_ (ModuleCat.{u} R))).hom.hom (TensorProduct.tmul R x (1 : R))) at h
  erw [e] at h
  change (b.β U).hom (TensorProduct.tmul R x ((1 : R) • u)) =
    TensorProduct.tmul R ((1 : R) • u) x at h
  rwa [one_smul] at h

/-- Every half-braiding on a module over a commutative ring is the symmetry. -/
theorem halfBraiding_moduleCat_eq (X : DrinfeldCenter (ModuleCat.{u} R))
    (U : ModuleCat.{u} R) :
    halfBraiding X U = β_ ((DrinfeldCenter.forget (ModuleCat.{u} R)).obj X) U := by
  ext : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x u
  exact halfBraiding_moduleCat_tmul (Sigma.snd X) U x u

/-- The centre of the modules over a commutative ring is equivalent to the modules, through the
embedding given by the symmetry. -/
theorem ofBraided_moduleCat_isEquivalence :
    (ofBraided (ModuleCat.{u} R)).IsEquivalence :=
  have : (ofBraided (ModuleCat.{u} R)).Faithful :=
    ⟨fun h => congrArg (fun g => (DrinfeldCenter.forget (ModuleCat.{u} R)).map g) h⟩
  have : (ofBraided (ModuleCat.{u} R)).Full :=
    ⟨fun g => ⟨(DrinfeldCenter.forget (ModuleCat.{u} R)).map g, DrinfeldCenter.hom_ext rfl⟩⟩
  have : (ofBraided (ModuleCat.{u} R)).EssSurj :=
    ⟨fun X => ⟨(DrinfeldCenter.forget (ModuleCat.{u} R)).obj X, ⟨
      { hom := homMk (X := (ofBraided (ModuleCat.{u} R)).obj _) (Y := X) (𝟙 _) fun U => by
          rw [halfBraiding_moduleCat_eq X U]
          exact ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
            (Category.id_comp _)).trans ((congrArg (_ ≫ ·)
              (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
        inv := homMk (X := X) (Y := (ofBraided (ModuleCat.{u} R)).obj _) (𝟙 _) fun U => by
          rw [halfBraiding_moduleCat_eq X U]
          exact ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
            (Category.id_comp _)).trans ((congrArg (_ ≫ ·)
              (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
        hom_inv_id := DrinfeldCenter.hom_ext (Category.comp_id _)
        inv_hom_id := DrinfeldCenter.hom_ext (Category.comp_id _) }⟩⟩⟩
  { }

end FurtherTheory
