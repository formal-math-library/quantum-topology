import Canon.Lemmas.FurtherNotions.DModuleExamples.PairTor
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorSwap
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorUnit

/-!
# The unit of the derived tensor product over the functions

On a smooth scheme over a field of characteristic zero the derived tensor product of two D-modules,
one of which has stalks flat over the functions, is their tensor product over the functions in
degree zero. So the functions are a unit.
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex

open SatakePackage.LanglandsSatake

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkFunctionModule

namespace RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- The derived tensor product of a module without higher Tor is the tensor product. -/
theorem nonempty_derivedTensor_single_iso (E : SheafOfModules.{u} R)
    (h : ∀ x, T.IsTorAcyclicAt x ((DerivedTensor.moduleStalk R.obj (f x)).obj E.val)) :
    Nonempty ((derivedTensor α T).obj ((DerivedCategory.singleFunctor _ 0).obj E) ≅
      (DerivedCategory.singleFunctor _ 0).obj (T.sheafTensorOnSheaves.obj E)) := by
  have : QuasiIso ((tensorResolutionAugmentation α T).app E) :=
    (quasiIso_tensorResolutionAugmentation_iff α T E).2 h
  exact ⟨(derivedTensorSingleIso α T).app E ≪≫
    asIso (DerivedCategory.Q.map ((tensorResolutionAugmentation α T).app E)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm⟩

end RelativeBimodule

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The derived tensor product of two modules comes from their module of pairs. -/
theorem nonempty_derivedTensorProduct_single :
    letI := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
    Nonempty ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
        (DerivedCategory.singleFunctor _ 0).obj N) ≅
      (RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (externalModuleOfPair M N))) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  let T := RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)
  let Q := DerivedCategory.Q (C := SheafOfModules.{u} (differentialOperatorSheaf X))
  let S := DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0
  let e : (S.obj M, S.obj N) ≅ (Q.prod Q).obj (singlePair M N) :=
    Iso.prod ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N)
  exact ⟨(derivedTensorProduct X).mapIso e ≪≫ derivedTensorProductFactors.app (singlePair M N) ≪≫
    T.mapIso (DerivedCategory.Q.mapIso (externalTensorSingleIso M N) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (externalModuleOfPair M N)).symm)⟩

/-- **In degree zero the derived tensor product of two modules is their tensor product over the
functions.** -/
theorem nonempty_homology_zero_derivedTensorProduct :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj ((derivedTensorProduct X).obj
        ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N)) ≅
      tensorOverFunctions M N) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_single M N
  exact ⟨(DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
    (RelativeBimodule.derivedTensorSingleHomologyIso (biConstantsHom X)
      (bidifferentialBimodule X)).app (externalModuleOfPair M N)⟩

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
variable {M} in
/-- Flat stalks of a module are those of its complex. -/
theorem flat_stalk_single {x : X.left}
    (h : Module.Flat (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M.val.presheaf x)) :
    Module.Flat (X.left.presheaf.stalk x)
      ↑(TopCat.Presheaf.stalk ((singlePair M M).1.X 0).val.presheaf x) :=
  Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective _ (bijective_stalkLinearMap_toSingle M x)).symm

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
variable (X) in
/-- The stalks of the functions are flat. -/
theorem flat_stalk_structureModule (x : X.left) :
    Module.Flat (X.left.presheaf.stalk x)
      ↑(TopCat.Presheaf.stalk (structureModule X).val.presheaf x) :=
  Module.Flat.of_linearEquiv (stalkStructureEquiv X x).symm

variable [CharZero k] [Smooth X.hom]

/-- **With one factor flat over the functions the derived tensor product is the tensor product.** -/
theorem nonempty_derivedTensorProduct_single_iso
    (h : ∀ x, Module.Flat (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M.val.presheaf x) ∨
      Module.Flat (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk N.val.presheaf x)) :
    Nonempty ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
        (DerivedCategory.singleFunctor _ 0).obj N) ≅
      (DerivedCategory.singleFunctor _ 0).obj (tensorOverFunctions M N)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_single M N
  obtain ⟨e'⟩ := RelativeBimodule.nonempty_derivedTensor_single_iso (biConstantsHom X)
    (bidifferentialBimodule X) (externalModuleOfPair M N) fun x =>
      isTorAcyclicAt_pairs x (singlePair M N).1 (singlePair M N).2
        (fun p hp => isZero_single_obj_X _ _ _ _ hp) ((h x).imp flat_stalk_single flat_stalk_single)
  exact ⟨e ≪≫ e'⟩

/-- **The functions are a unit**: `M ⊗^L_O O` is `M`. -/
theorem nonempty_derivedTensorProduct_structureModule_iso :
    Nonempty ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
        (DerivedCategory.singleFunctor _ 0).obj (structureModule X)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M) := by
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_single_iso M (structureModule X) fun x =>
    Or.inr (flat_stalk_structureModule X x)
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (tensorFunctorUnit.app M).symm⟩

/-- The functions are a unit on the left: `O ⊗^L_O M` is `M`. -/
theorem nonempty_derivedTensorProduct_structureModule_left_iso :
    Nonempty ((derivedTensorProduct X).obj
        ((DerivedCategory.singleFunctor _ 0).obj (structureModule X),
          (DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj M) := by
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_single_iso (structureModule X) M fun x =>
    Or.inl (flat_stalk_structureModule X x)
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
    ((⟨tensorSwap _ M, tensorSwap M _, tensorSwap_tensorSwap _ M, tensorSwap_tensorSwap M _⟩ :
      tensorOverFunctions (structureModule X) M ≅ tensorOverFunctions M (structureModule X)) ≪≫
        (tensorFunctorUnit.app M).symm)⟩

end ClassicalLanglands
