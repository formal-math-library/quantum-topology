import Canon.Lemmas.FurtherNotions.DModuleExamples.DerivedTensorUnit

/-!
# The stalks of the tensor product of D-modules

The derived tensor product of two D-modules has in degree zero the tensor products of their stalks
over the local rings, on which vector fields act by the Leibniz rule.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct
  SatakePackage.LanglandsSatake
open ClassicalLanglands.DerivedTensor (stalkObj moduleStalk)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left)

variable {M N} in
/-- The stalks of a module isomorphic to the tensor product over the functions. -/
theorem exists_stalk_equiv_of_iso {H : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (i : H ≅ tensorOverFunctions M N) :
    ∃ e : StalkProduct M N x ≃+ stalkObj H.val x,
      (∀ (r : X.left.presheaf.stalk x) t, e (r • t) = stalkCoeff X x r • e t) ∧
      ∀ (U : X.left.Opens) (hx : x ∈ U) (v : differentialOperatorsOn X U), IsVectorField v →
        ∀ (a : stalkObj M.val x) (b : stalkObj N.val x), operatorGerm X x hx v • e (a ⊗ₜ b) =
          e ((operatorGerm X x hx v • a) ⊗ₜ b) + e (a ⊗ₜ (operatorGerm X x hx v • b)) := by
  let j : stalkObj (tensorOverFunctions M N).val x ≃ₗ[OperatorStalk X x] stalkObj H.val x :=
    ((moduleStalk (differentialOperatorSheaf X).obj x).mapIso
      ((SheafOfModules.forget _).mapIso i.symm)).toLinearEquiv
  let e : StalkProduct M N x ≃+ stalkObj (tensorOverFunctions M N).val x :=
    AddEquiv.ofBijective (tensorStalkMap M N x) (bijective_tensorStalkMap M N x)
  refine ⟨e.trans j.toAddEquiv, fun r t => ?_, fun U hx v hv a b => ?_⟩
  · exact (congrArg j (tensorStalkMap_smul M N x r t)).trans (j.map_smul _ _)
  · refine (j.map_smul _ _).symm.trans ((congrArg j
      (operatorGerm_smul_tensorStalkMap M N hv hx a b)).trans ?_)
    exact (congrArg j (map_add (tensorStalkMap M N x) _ _)).trans (j.map_add _ _)

/-- **In degree zero the derived tensor product of two modules is the tensor product over the
functions**: its stalk at `x` is `M_x ⊗ N_x` over the local ring at `x`, where vector fields act by
the Leibniz rule. -/
theorem exists_stalk_equiv_derivedTensorProduct
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    ∃ e : StalkProduct M N x ≃+ stalkObj ((DerivedCategory.homologyFunctor _ 0).obj
        ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
          (DerivedCategory.singleFunctor _ 0).obj N))).val x,
      (∀ (r : X.left.presheaf.stalk x) t, e (r • t) = stalkCoeff X x r • e t) ∧
      ∀ (U : X.left.Opens) (hx : x ∈ U) (v : differentialOperatorsOn X U), IsVectorField v →
        ∀ (a : stalkObj M.val x) (b : stalkObj N.val x), operatorGerm X x hx v • e (a ⊗ₜ b) =
          e ((operatorGerm X x hx v • a) ⊗ₜ b) + e (a ⊗ₜ (operatorGerm X x hx v • b)) :=
  exists_stalk_equiv_of_iso x (nonempty_homology_zero_derivedTensorProduct M N).some

end ClassicalLanglands

end
