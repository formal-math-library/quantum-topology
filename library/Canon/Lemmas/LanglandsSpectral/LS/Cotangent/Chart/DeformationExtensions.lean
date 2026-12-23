import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationCategoryMaps
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SplitRows

/-!
# The split extension under a deformation of a local system

The algebra of a deformation of a local system over `K` is `K ⊕ V`: it has an inclusion of `K`,
the retraction of its arrow and a copy of `V`, naturally in maps of deformations.

## Main definitions

* `LanglandsSpectral.deformationIncl`, `LanglandsSpectral.deformationRetr`,
  `LanglandsSpectral.deformationInr`

## Main results

* `LanglandsSpectral.isSplitExtension_deformation`
* `LanglandsSpectral.map_deformationIncl`, `LanglandsSpectral.map_deformationInr`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry
open ClassicalLanglands

attribute [local instance] DerivedGeometry.rightModule DerivedGeometry.isCentralScalar_rightModule
  DerivedGeometry.squareZeroAlgebra

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X G}

/-- Deformations of a local system over its algebra. -/
abbrev SystemDeformation (A : LocalSystemPoint X G) :=
  ObjectDeformation A.toBunPoint.algebra (LocalSystemPoint.toAlgebra X G) A

/-- Renamings of an algebra compose to the identity. -/
theorem hom_eqToHom_symm_apply {R S : CommAlgCat.{u} k} (e : R = S) (a : S) :
    (eqToHom e).hom ((eqToHom e.symm).hom a) = a := by
  subst e
  rfl

variable (x : SystemDeformation A)

/-- The constants of the extension of a deformation. -/
def deformationIncl : A.toBunPoint.algebra →ₐ[k] x.obj.toBunPoint.algebra :=
  (eqToHom (ObjectDeformation.obj_algebra x).symm).hom.comp
    { TrivSqZeroExt.inlHom A.toBunPoint.algebra x.module with commutes' := fun _ ↦ rfl }

/-- The retraction of the extension: the algebras of the arrow. -/
abbrev deformationRetr : x.obj.toBunPoint.algebra →ₐ[k] A.toBunPoint.algebra :=
  x.hom.toBunHom.map.hom

/-- The module inside the extension. -/
def deformationInr : x.module →+ x.obj.toBunPoint.algebra :=
  (eqToHom (ObjectDeformation.obj_algebra x).symm).hom.toRingHom.toAddMonoidHom.comp
    (TrivSqZeroExt.inrHom A.toBunPoint.algebra x.module).toAddMonoidHom

/-- **The algebra of a deformation is a split extension by its module.** -/
theorem isSplitExtension_deformation :
    IsSplitExtension (deformationIncl x) (deformationRetr x) (deformationInr x) := by
  obtain ⟨V, ⟨⟨R, P⟩, C⟩, h, hl⟩ := x
  let K := A.toBunPoint.algebra
  obtain rfl : R = (squareZeroOfModule K).obj V :=
    @IsHomLift.domain_eq _ _ _ _ (LocalSystemPoint.toAlgebra X G) _ _ _ _
      ((squareZeroFst K).app V) h hl
  have hh : h.toBunHom.map = (squareZeroFst K).app V := by
    have e := @IsHomLift.fac' _ _ _ _ (LocalSystemPoint.toAlgebra X G) _ _ _ _
      ((squareZeroFst K).app V) h hl
    simp at e
    exact e
  have hr : ∀ y : TrivSqZeroExt K V, h.toBunHom.map.hom y = y.fst := fun y ↦ by rw [hh]; rfl
  exact
    { retract := fun r ↦ hr _
      map_zero := fun v ↦ hr _
      map_smul := fun r v ↦ (TrivSqZeroExt.inl_mul_inr r v).symm
      mul_eq_zero := fun v w ↦ TrivSqZeroExt.inr_mul_inr _ v w
      exists_eq := fun y ↦ ⟨(y : TrivSqZeroExt K V).snd,
        (TrivSqZeroExt.inl_fst_add_inr_snd_eq (y : TrivSqZeroExt K V)).symm.trans
          (congrArg (fun e : K ↦ (TrivSqZeroExt.inl e +
            TrivSqZeroExt.inr (y : TrivSqZeroExt K V).snd : TrivSqZeroExt K V)) (hr y).symm)⟩
      injective := TrivSqZeroExt.inr_injective }

variable {x} {y : SystemDeformation A} (φ : x ⟶ y)

/-- The algebras along a map of deformations. -/
theorem toBunHom_map_eq :
    φ.map.toBunHom.map = eqToHom (ObjectDeformation.obj_algebra x) ≫
      (squareZeroOfModule A.toBunPoint.algebra).map φ.linear ≫
        eqToHom (ObjectDeformation.obj_algebra y).symm :=
  @IsHomLift.fac' _ _ _ _ (LocalSystemPoint.toAlgebra X G) _ _ _ _
    ((squareZeroOfModule A.toBunPoint.algebra).map φ.linear) φ.map φ.isHomLift

/-- Maps of deformations keep the constants. -/
theorem map_deformationIncl (r : A.toBunPoint.algebra) :
    φ.map.toBunHom.map.hom (deformationIncl x r) = deformationIncl y r := by
  rw [toBunHom_map_eq φ]
  show (eqToHom (ObjectDeformation.obj_algebra y).symm).hom
      (((squareZeroOfModule A.toBunPoint.algebra).map φ.linear).hom
        ((eqToHom (ObjectDeformation.obj_algebra x)).hom
          ((eqToHom (ObjectDeformation.obj_algebra x).symm).hom (TrivSqZeroExt.inl r)))) = _
  erw [hom_eqToHom_symm_apply (ObjectDeformation.obj_algebra x)]
  exact congrArg _ (TrivSqZeroExt.map_inl φ.linear.hom r)

/-- Maps of deformations act on the modules by their linear maps. -/
theorem map_deformationInr (v : x.module) :
    φ.map.toBunHom.map.hom (deformationInr x v) = deformationInr y (φ.linear v) := by
  rw [toBunHom_map_eq φ]
  show (eqToHom (ObjectDeformation.obj_algebra y).symm).hom
      (((squareZeroOfModule A.toBunPoint.algebra).map φ.linear).hom
        ((eqToHom (ObjectDeformation.obj_algebra x)).hom
          ((eqToHom (ObjectDeformation.obj_algebra x).symm).hom (TrivSqZeroExt.inr v)))) = _
  erw [hom_eqToHom_symm_apply (ObjectDeformation.obj_algebra x)]
  exact congrArg _ (TrivSqZeroExt.map_inr φ.linear.hom v)

/-- Maps of deformations commute with the retractions. -/
theorem deformationRetr_map (a : x.obj.toBunPoint.algebra) :
    deformationRetr y (φ.map.toBunHom.map.hom a) = deformationRetr x a :=
  DFunLike.congr_fun (congrArg (fun m : x.obj ⟶ A ↦ m.toBunHom.map.hom) φ.comm) a

end LanglandsSpectral

end
