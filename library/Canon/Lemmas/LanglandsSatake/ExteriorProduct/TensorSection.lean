import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorSupport
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields
import Canon.Lemmas.DerivedGeometry.VectorFields
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorStalkNatural
import Canon.Lemmas.LanglandsSatake.InverseImage.StalkHom
import Canon.Lemmas.LanglandsSatake.ExternalProduct.SectionTensor

/-!
# Germs of sections of the tensor product over the functions

For D-modules `M` and `N` the germs of the sections `m ⊗ n` identify the stalks of the tensor
product over the functions with the tensor products of the stalks, linearly over the functions and
with the Leibniz rule for vector fields.

## Main definitions

* `LanglandsSatake.tensorStalkMap`

## Main results

* `LanglandsSatake.operatorGerm_smul_tensorStalkMap`: the Leibniz rule on stalks.
* `LanglandsSatake.bijective_tensorStalkMap`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The module of the tensor product over the functions of two D-modules. -/
abbrev tensorOverFunctions : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (bidifferentialBimodule X).sheafTensorOnSheaves.obj (externalModuleOfPair M N)

/-- A module into the degree zero term of its complex. -/
abbrev toSingle : M ⟶ (singlePair M M).1.X 0 :=
  (singleObjXSelf (ComplexShape.up ℤ) 0 M).inv

/-- The germ of `a ⊗ b`. -/
theorem moduleGerm_sectionTensor {U : X.left.Opens} {x : X.left} (hx : x ∈ U)
    (a : DSections M U) (b : DSections N U) :
    moduleGerm (tensorOverFunctions M N).val U x hx (sectionTensor M N U a b) =
      stalkTensorMap (singlePair M N).1 (singlePair M N).2 x
        (stalkProductMap (toSingle M) (toSingle N) x
          (moduleGerm M.val U x hx a ⊗ₜ moduleGerm N.val U x hx b)) := by
  refine (mulTensorStalk_germ (P := (externalModuleOfPair M N).val) hx le_rfl hx _).symm.trans ?_
  refine Eq.trans ?_ (congrArg (stalkTensorMap (singlePair M N).1 (singlePair M N).2 x)
    (congrArg₂ (fun p q => (p ⊗ₜ[X.left.presheaf.stalk x] q :
      StalkProduct ((singlePair M N).1.X 0) ((singlePair M N).2.X 0) x))
      (stalkLinearMap_germ (toSingle M) hx a) (stalkLinearMap_germ (toSingle N) hx b)).symm)
  exact (tensorGermPairing_germ (singlePair M N).1 (singlePair M N).2 hx _ _).symm

/-- The stalks of the tensor product from the tensor products of the stalks. -/
def tensorStalkMap (x : X.left) : StalkProduct M N x →+ stalkObj (tensorOverFunctions M N).val x :=
  (stalkTensorMap (singlePair M N).1 (singlePair M N).2 x).comp
    (stalkProductMap (toSingle M) (toSingle N) x)

theorem tensorStalkMap_germ {U : X.left.Opens} {x : X.left} (hx : x ∈ U) (a : DSections M U)
    (b : DSections N U) :
    tensorStalkMap M N x (moduleGerm M.val U x hx a ⊗ₜ moduleGerm N.val U x hx b) =
      moduleGerm (tensorOverFunctions M N).val U x hx (sectionTensor M N U a b) :=
  (moduleGerm_sectionTensor M N hx a b).symm

/-- The identification is linear over the functions. -/
theorem tensorStalkMap_smul (x : X.left) (r : X.left.presheaf.stalk x) (t : StalkProduct M N x) :
    tensorStalkMap M N x (r • t) = stalkCoeff X x r • tensorStalkMap M N x t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | tmul a b =>
    obtain ⟨U, hx, m, n, f, rfl, rfl, rfl⟩ := exists_two_germs M N a b r
    rw [TensorProduct.smul_tmul', germ_smul_moduleGerm M hx f m, tensorStalkMap_germ,
      tensorStalkMap_germ, stalkCoeff_germ]
    exact (congrArg _ (sectionTensor_functionSMul_left f m n)).trans
      (DerivedTensor.moduleGerm_smul hx _ _)

/-- The coordinate operators are vector fields. -/
theorem isVectorField_op [CharZero k] {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (l : Fin n) :
    IsVectorField ((differentialFrameOn X hV c).op l) :=
  fun W => isVectorField_restrictOperators_op hV c le_rfl l W

/-- **The Leibniz rule on stalks.** -/
theorem operatorGerm_smul_tensorStalkMap {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) {x : X.left} (hx : x ∈ U) (a : stalkObj M.val x)
    (b : stalkObj N.val x) :
    operatorGerm X x hx v • tensorStalkMap M N x (a ⊗ₜ b) =
      tensorStalkMap M N x ((operatorGerm X x hx v • a) ⊗ₜ b +
        a ⊗ₜ (operatorGerm X x hx v • b)) := by
  obtain ⟨U₀, hx₀, m, n, -, rfl, rfl, -⟩ := exists_two_germs M N a b 0
  have hxV : x ∈ U₀ ⊓ U := ⟨hx₀, hx⟩
  let m' := restrictDSection M (inf_le_left : U₀ ⊓ U ≤ U₀) m
  let n' := restrictDSection N (inf_le_left : U₀ ⊓ U ≤ U₀) n
  let v' := restrictOperators X (inf_le_right : U₀ ⊓ U ≤ U) v
  have em : moduleGerm M.val U₀ x hx₀ m = moduleGerm M.val _ x hxV m' :=
    (DerivedTensor.moduleGerm_res (inf_le_left : U₀ ⊓ U ≤ U₀) hxV m).symm
  have en : moduleGerm N.val U₀ x hx₀ n = moduleGerm N.val _ x hxV n' :=
    (DerivedTensor.moduleGerm_res (inf_le_left : U₀ ⊓ U ≤ U₀) hxV n).symm
  have ev : operatorGerm X x hx v = operatorGerm X x hxV v' :=
    (operatorGerm_restrict X x hx (inf_le_right : U₀ ⊓ U ≤ U) hxV v).symm
  have e1 : operatorGerm X x hxV v' • moduleGerm M.val _ x hxV m' =
      moduleGerm M.val _ x hxV (operatorSMul M v' m') :=
    (DerivedTensor.moduleGerm_smul hxV _ _).symm
  have e2 : operatorGerm X x hxV v' • moduleGerm N.val _ x hxV n' =
      moduleGerm N.val _ x hxV (operatorSMul N v' n') :=
    (DerivedTensor.moduleGerm_smul hxV _ _).symm
  have e3 : operatorGerm X x hxV v' • moduleGerm (tensorOverFunctions M N).val _ x hxV
      (sectionTensor M N _ m' n') = moduleGerm (tensorOverFunctions M N).val _ x hxV
      (operatorSMul (tensorOverFunctions M N) v' (sectionTensor M N _ m' n')) :=
    (DerivedTensor.moduleGerm_smul hxV _ _).symm
  rw [em, en, ev, tensorStalkMap_germ, e1, e2, map_add, tensorStalkMap_germ, tensorStalkMap_germ,
    e3, ← map_add]
  exact congrArg _ (operatorSMul_sectionTensor_of_isVectorField (hv.restrict inf_le_right) m' n')

/-- The stalks of a module map bijectively onto those of the degree zero term of its complex. -/
theorem bijective_stalkLinearMap_toSingle (x : X.left) :
    Function.Bijective (stalkLinearMap (toSingle M) x) :=
  ((SheafOfModules.stalkAb _ x).mapIso
    (singleObjXSelf (ComplexShape.up ℤ) 0 M).symm).addCommGroupIsoToAddEquiv.bijective

/-- **The stalks of the tensor product over the functions are the tensor products of the
stalks.** -/
theorem bijective_tensorStalkMap [CharZero k] [Smooth X.hom] (x : X.left) :
    Function.Bijective (tensorStalkMap M N x) := by
  obtain ⟨n, U, -, hxU, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  refine (bijective_stalkTensorMap (singlePair M N).1 (singlePair M N).2
    (fun p hp => isZero_single_obj_X (ComplexShape.up ℤ) 0 M p hp) hU c hxU).comp ?_
  exact (TensorProduct.congr (LinearEquiv.ofBijective _ (bijective_stalkLinearMap_toSingle M x))
    (LinearEquiv.ofBijective _ (bijective_stalkLinearMap_toSingle N x))).bijective

end LanglandsSatake
