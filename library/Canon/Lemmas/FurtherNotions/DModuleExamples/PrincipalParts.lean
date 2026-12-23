import Canon.Lemmas.FurtherNotions.DModuleExamples.PolarFunctions
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorTriangle

/-!
# The derived tensor product with principal parts

Let `f` be a function on a smooth scheme and `P` the D-module of the functions with poles along the
zeros of `f`, modulo the functions. If every germ of a D-module `M` is killed by a power of `f`,
then `M ⊗^L P` is `M[1]`, and the tensor product of `M` and `P` over the functions is zero.

## Main results

* `ClassicalLanglands.nonempty_derivedTensorProduct_principalParts_iso`
* `ClassicalLanglands.isZero_tensorOverFunctions_principalParts`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

open ClassicalLanglands.DerivedTensor (moduleGerm)

open SatakePackage.LanglandsSatake

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {f : Γ(X.left, ⊤)}

variable (X f) in
theorem isTorsionAlong_principalParts : IsTorsionAlong f (principalParts X f) := fun x t => by
  let F := SheafOfModules.stalkAb (differentialOperatorSheaf X) x
  obtain ⟨b, rfl⟩ : ∃ b, stalkLinearMap (cokernel.π (toPolar X f)) x b = t :=
    (AddCommGrpCat.epi_iff_surjective (F.map (cokernel.π (toPolar X f)))).1 inferInstance t
  have := isLocalizedModule_polar f x
  obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalizedModule.surj
    (Submonoid.powers (X.left.presheaf.germ ⊤ x (Opens.mem_top x) f))
    (LinearMap.toSpanSingleton (X.left.presheaf.stalk x) _ (polarOne f x)) b
  refine ⟨n, ((stalkLinearMap (cokernel.π (toPolar X f)) x).map_smul _ b).symm.trans ?_⟩
  refine (congrArg (stalkLinearMap (cokernel.π (toPolar X f)) x) h).trans ?_
  refine ((stalkLinearMap (cokernel.π (toPolar X f)) x).map_smul a (polarOne f x)).trans ?_
  have h₁ : (cokernel.π (toPolar X f)).val.app (op ⊤)
      ((toPolar X f).val.app (op ⊤) (1 : Γ(X.left, ⊤))) = 0 :=
    congrArg (fun g : structureModule X ⟶ principalParts X f => g.val.app (op ⊤) (1 : Γ(X.left, ⊤)))
      (cokernel.condition (toPolar X f))
  have h₂ : (toPolar X f).val.app (op ⊤) (1 : Γ(X.left, ⊤)) =
      (1 : Γ(X.left, X.left.basicOpen f ⊓ ⊤)) := map_one (restrictSections X inf_le_right)
  rw [h₂] at h₁
  have h₃ : stalkLinearMap (cokernel.π (toPolar X f)) x (polarOne f x) = 0 :=
    (stalkLinearMap_germ (cokernel.π (toPolar X f)) (x := x) (U := ⊤) (Opens.mem_top x) _).trans
      ((congrArg _ h₁).trans (map_zero (moduleGerm (principalParts X f).val ⊤ x (Opens.mem_top x))))
  rw [h₃, smul_zero]

/-- The tensor product of a torsion module with the principal parts vanishes. -/
theorem isZero_tensorOverFunctions_principalParts [CharZero k] [Smooth X.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsTorsionAlong f M) :
    IsZero (tensorOverFunctions M (principalParts X f)) :=
  isZero_tensorOverFunctions hM
    ((isDivisibleAlong_polarFunctions X f).of_epi (cokernel.π (toPolar X f)))

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The derived tensor product with the principal parts is the shift of a torsion module. -/
theorem nonempty_derivedTensorProduct_principalParts_iso [CharZero k] [Smooth X.hom]
    [Mono (toPolar X f)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsTorsionAlong f M) :
    Nonempty ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
        (DerivedCategory.singleFunctor _ 0).obj (principalParts X f)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) := by
  let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    ShortComplex.mk (toPolar X f) (cokernel.π _) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  obtain ⟨e⟩ := nonempty_derivedTensorProduct_single_iso M (polarFunctions X f) fun x =>
    Or.inr (flat_stalk_polarFunctions f x)
  obtain ⟨i⟩ := nonempty_derivedTensorProduct_iso_shift ((DerivedCategory.singleFunctor _ 0).obj M)
    hS.singleTriangle_distinguished
    (((DerivedCategory.singleFunctor _ 0).map_isZero (isZero_tensorOverFunctions hM
      (isDivisibleAlong_polarFunctions X f))).of_iso e)
  obtain ⟨j⟩ := nonempty_derivedTensorProduct_structureModule_iso M
  exact ⟨i ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso j⟩

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (e : M ≅ principalParts X f)

include e

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The tensor product over the functions of the principal parts with themselves is zero. -/
theorem isZero_tensorOverFunctions_self [CharZero k] [Smooth X.hom] :
    IsZero (tensorOverFunctions M M) :=
  isZero_tensorOverFunctions ((isTorsionAlong_principalParts X f).of_epi e.inv)
    ((isDivisibleAlong_polarFunctions X f).of_epi (cokernel.π (toPolar X f) ≫ e.inv))

/-- The derived tensor product of the principal parts with themselves is their shift. -/
theorem nonempty_derivedTensorProduct_self_iso [CharZero k] [Smooth X.hom] [Mono (toPolar X f)] :
    Nonempty ((derivedTensorProduct X).obj ((DerivedCategory.singleFunctor _ 0).obj M,
        (DerivedCategory.singleFunctor _ 0).obj M) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) := by
  obtain ⟨i⟩ := nonempty_derivedTensorProduct_principalParts_iso
    (isTorsionAlong_principalParts X f)
  let S := DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0
  exact ⟨(derivedTensorProduct X).mapIso (Iso.prod (S.mapIso e) (S.mapIso e)) ≪≫ i ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (S.mapIso e.symm)⟩

end ClassicalLanglands
