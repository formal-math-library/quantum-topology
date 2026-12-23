import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Group functors and representations for testing isocrystals with `G`-structure

The multiplicative group with its characters, the trivial representation of an arbitrary group
functor, the standard representation of a general linear group, and the representations of a
constant group functor that come from representations of the abstract group.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace FoundationalLemmas.Isocrystal

variable (F : Type) [Field F]

/-- The multiplicative group `𝔾ₘ : R ↦ Rˣ` as a group functor on commutative `F`-algebras. -/
def multiplicative : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

section Scalars

variable (V : Type) [AddCommGroup V] [Module F V]

/-- Multiplication of `R ⊗ V` by the `n`-th power of a unit of `R`. -/
def scaling (n : ℤ) (R : CommAlgCat.{0} F) :
    Rˣ →* LinearMap.GeneralLinearGroup R (R ⊗[F] V) :=
  (Units.map (algebraMap R (Module.End R (R ⊗[F] V))).toMonoidHom).comp (zpowGroupHom n)

/-- The `n`-th power scaling takes `x` to `(gⁿ) • x`. -/
theorem scaling_apply (n : ℤ) (R : CommAlgCat.{0} F) (g : Rˣ) (x : R ⊗[F] V) :
    (scaling F V n R g).1 x = ((g ^ n : Rˣ) : R) • x := rfl

/-- Scaling by powers commutes with a change of algebra. -/
theorem scaling_natural (n : ℤ) {R S : CommAlgCat.{0} F} (f : R ⟶ S) (g : Rˣ) (x : R ⊗[F] V) :
    (scaling F V n S (Units.map (f.hom : R →* S) g)).1 (f.hom.toLinearMap.rTensor V x) =
      f.hom.toLinearMap.rTensor V ((scaling F V n R g).1 x) := by
  rw [scaling_apply, scaling_apply, ← map_zpow, Units.coe_map]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul, AlgHom.toLinearMap_apply,
      map_mul]
    rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- `𝔾ₘ` acting on all of a space through the power `z ↦ zⁿ`. -/
def powerRepresentation (n : ℤ) : AlgebraicGroup.Representation (multiplicative F) V where
  act R := scaling F V n R
  natural f g x := scaling_natural F V n f g x

/-- In the weight-`n` representation `g` multiplies by `gⁿ`. -/
theorem powerRepresentation_act (n : ℤ) (R : CommAlgCat.{0} F) (g : Rˣ) (x : R ⊗[F] V) :
    ((powerRepresentation F V n).act R g).1 x = ((g ^ n : Rˣ) : R) • x := rfl

end Scalars

/-- The character `z ↦ zⁿ` of `𝔾ₘ`, as a representation on a line. -/
def character (n : ℤ) : AlgebraicGroup.Representation (multiplicative F) F :=
  powerRepresentation F F n

/-- The character of weight `n` multiplies `1 ⊗ 1` by `gⁿ`. -/
theorem character_act_one (n : ℤ) (R : CommAlgCat.{0} F) (g : Rˣ) :
    ((character F n).act R g).1 (1 ⊗ₜ (1 : F)) = ((g ^ n : Rˣ) : R) ⊗ₜ (1 : F) := by
  change ((g ^ n : Rˣ) : R) • ((1 : R) ⊗ₜ[F] (1 : F)) = _
  rw [smul_tmul', smul_eq_mul, mul_one]

/-- The trivial representation of a group functor on a vector space. -/
def trivialRepresentation (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) (V : Type) [AddCommGroup V]
    [Module F V] : AlgebraicGroup.Representation G V where
  act _ := 1
  natural _ _ _ := rfl

/-- The standard representation of `GL_V` on `V`. -/
def standard (V : Type) [AddCommGroup V] [Module F V] :
    AlgebraicGroup.Representation (Module.generalLinearGroupFunctor F V) V where
  act _ := MonoidHom.id _
  natural {R S} f g x := by
    change Module.End.baseChangeAlgHom f.hom g.1 (f.hom.toLinearMap.rTensor V x) = _
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      have h : (a ⊗ₜ[F] v : R ⊗[F] V) = a • (1 ⊗ₜ v) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      have hg : ∀ y : R ⊗[F] V, f.hom.toLinearMap.rTensor V (a • y) =
          f.hom a • f.hom.toLinearMap.rTensor V y := fun y => by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul b w => simp [smul_tmul']
        | add y z hy hz => simp only [smul_add, map_add, hy, hz]
      simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, LinearMap.liftBaseChange_tmul]
      conv_rhs => rw [h, LinearMap.map_smul, hg]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The constant group functor at an abstract group. -/
abbrev constant (Γ : Type) [Group Γ] : CommAlgCat.{0} F ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of Γ)

/-- A linear representation of an abstract group, extended to the constant group functor. -/
def ofAbstract {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module F V]
    (r : Γ →* Module.End F V) : AlgebraicGroup.Representation (constant F Γ) V where
  act R := ((Module.End.baseChangeHom F R V).toMonoidHom.comp r).toHomUnits
  natural {R S} f g x := by
    change (r g).baseChange S (f.hom.toLinearMap.rTensor V x) =
      f.hom.toLinearMap.rTensor V ((r g).baseChange R x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp
    | add x y hx hy => simp only [map_add, hx, hy]

end FoundationalLemmas.Isocrystal
