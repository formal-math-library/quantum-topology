import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.SectionsGenerator

/-!
# Extensions with supports by modules of sections over a chart

For sheaves of left D-modules and a locally closed `Z`, if the generator of an open `U` has
extensions by `O` with supports in `Z` only in degree `c`, and a class of sheaves is covered by sums
of it, then the extensions with supports are those of the modules of sections over `U` into the
module of the degree `c` extensions of the generator, shifted by `c`.

## Main definitions

* `LanglandsStatement.localTheta`: the comparison, linear over the constants.
-/

universe u

open CategoryTheory Abelian Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (U : X.left.Opens)

/-- The differential operators on an open as a `k`-algebra. -/
instance : Algebra k ((differentialOperatorSheaf X).obj.obj (op U)) :=
  (constantOperator X (op U)).toAlgebra' (constantOperator_comm (op U))

variable {Z : Set X.left}
  (hZ : IsLocallyClosed Z) (O : SheafOfModules.{u} (differentialOperatorSheaf X)) (q : ℕ)

theorem generatorMul_algebraMap (c : k) :
    generatorMul U (constantOperator X (op U) c) =
      c • 𝟙 (SheafOfModules.freeOn (differentialOperatorSheaf X) U) :=
  sectionHom_ext U (by
    rw [generatorMul, sectionHom_app]
    exact (constantSmul_app c (𝟙 _) (op U) _).symm)

/-- The sections over the open, as a functor. -/
abbrev sectionsAt : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)) :=
  SheafOfModules.evaluation _ (op U)

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]

theorem pullExt_constantOperator (c : k)
    (x : Ext.{u} ((extendByZero hZ).obj (SheafOfModules.freeOn _ U)) O q) :
    pullExt (extendByZero hZ) (generatorMul U (constantOperator X (op U) c)) x = c • x :=
  (congrArg (pullExt _ · x) (generatorMul_algebraMap U c)).trans
    ((pullExt_smul _ c _ x).trans (congrArg (c • ·) (pullExt_id _ x)))

/-- The comparison of extensions with supports with maps of modules of sections. -/
def localTheta (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Ext.{u} ((extendByZero hZ).obj M) O q →ₗ[k]
      ((sectionsAt U).obj M ⟶ localExtModule U hZ O q) where
  toFun := localThetaHom U hZ q
  map_add' := localThetaHom_add U hZ q
  map_smul' c x := ModuleCat.hom_ext (LinearMap.ext fun s =>
    (Ext.comp_smul _ x (zero_add q) c).trans
      (pullExt_constantOperator U hZ O q c (localThetaFun U hZ O q x s)).symm)

/-- The comparison is natural. -/
theorem localTheta_naturality {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ M') (x : Ext.{u} ((extendByZero hZ).obj M') O q) :
    localTheta U hZ O q M ((Ext.mk₀ ((extendByZero hZ).map f)).comp x (zero_add q)) =
      (sectionsAt U).map f ≫ localTheta U hZ O q M' x :=
  localThetaHom_comp U hZ q f x

/-- The comparison is bijective on the generator. -/
theorem bijective_localTheta_generator :
    Function.Bijective (localTheta U hZ O q (SheafOfModules.freeOn _ U)) :=
  bijective_localThetaHom U hZ q

end LanglandsStatement
