import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.FurtherNotions.WeaklyAffine.TrivialModules
import Canon.FurtherNotions.ModuleImage

/-!
# Affine prestacks are weakly 0-affine

Let `s` be a strongly initial dg point of a prestack `S`, as the identity is for an affine prestack.
Evaluation at `s` is an equivalence from the sheaves on `S` to the modules over the algebra of `s`,
and carries the structure sheaf to a trivial algebra, whose modules are all objects.  So global
sections make the sheaves on `S` the modules over the functions on `S`.

## Main results

* `FurtherNotions.exists_isGlobalSectionsFunctor_id`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

/-- The identity of an infinity-category is left adjoint to itself. -/
theorem isLeftAdjoint_id (X : SSet.{u}) [hX : Quasicategory X] : IsLeftAdjoint (𝟙 X) (𝟙 X) := by
  let Q : SSet.QCat.{u} := ⟨X, hX⟩
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory (𝟙 Q) (𝟙 Q)).2 ⟨Bicategory.Adjunction.id Q⟩
  exact adj.isLeftAdjoint

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- On a prestack with a strongly initial dg point `s` global sections are an equivalence from the
sheaves to the modules over the functions.  They are evaluation at `s`, and the functions are a
trivial algebra, the algebra of `s` as a module over itself. -/
theorem exists_isGlobalSectionsFunctor_id {S : Prestack k} {f : S ⟶ S} (hf : f = 𝟙 S)
    {s : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hs : IsStronglyInitial s) :
    ∃ (A : _) (Φ : (QCoh S : SSet.{u + 1}) ⟶
        underlying (commutativeModulesOver.proj (modProj ((dgPoints.algebra S).app _ s)) A)),
      (∀ e, IsCoCartesianEdge (modProj _) ((algebraSection _ A).app _ e)) ∧
        Φ ≫ moduleForget _ A ≫ (underlying (modProj _)).ι = (QCoh S).ι ≫ evaluation S s ∧
        (∃ (Γ : (QCohTensor S : SSet.{u + 1}) ⟶
              DerivedGeometry.Mod ((dgPoints.algebra S).app _ s)) (𝒪 : _),
          (∃ G : (QCohTensor S : SSet.{u + 1}) ⟶ QCohTensor S,
            IsLeftAdjoint (pullback f) G ∧ G ≫ evaluation S s = Γ) ∧
          (∀ e, IsCoCartesianEdge (qcohProj S) ((algebraSection (qcohProj S) 𝒪).app _ e)) ∧
          ∃ (hΓ : IsOperadMap (qcohProj S) (modProj ((dgPoints.algebra S).app _ s)) Γ)
            (hA : algebraSection (qcohProj S) 𝒪 ≫ Γ =
              algebraSection (modProj ((dgPoints.algebra S).app _ s)) A)
            (M : (underlying (qcohProj S) : SSet.{u + 1}) ⟶
              underlying (commutativeModulesOver.proj (qcohProj S) 𝒪)),
            M ≫ moduleForget (qcohProj S) 𝒪 = 𝟙 _ ∧ Φ = M ≫ moduleImage hΓ hA) ∧
        IsEquivalence Φ := by
  subst hf
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨R, hR⟩ := CoherentNerve.exists_eq_vertexOf ((dgPoints.algebra S).app _ s)
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj S, isSymmetricMonoidal_qcohProj hq S⟩
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj ((dgPoints.algebra S).app _ s), hR ▸ isSymmetricMonoidal_modProj R⟩
  obtain ⟨hΓ, 𝒪, A, M, h𝒪, hAc, hA, hM⟩ :=
    exists_image_trivialAlgebra (C := C) (D := D) (isSymMonFunctor_evaluation hq S s)
  have hA' := trivialFibrations_moduleForget (hAc _)
  have := D.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying D.proj : SSet.{u + 1}) := quasicategory_fibre D.proj _
  have := quasicategory_of_trivialFibrations hA'
  obtain ⟨E, hE', hEι⟩ := exists_isEquivalence_of_isStronglyInitial hq.1 S hs
  have hΦ := comp_moduleImage_ι hΓ hA hM
  have hΦ' : (M ≫ moduleImage hΓ hA) ≫ moduleForget D.proj A = E :=
    (cancel_mono (underlying D.proj).ι).1 (((Category.assoc _ _ _).trans hΦ).trans hEι.symm)
  refine ⟨A, M ≫ moduleImage hΓ hA, hAc, hΦ, ⟨evaluation S s, 𝒪,
    ⟨𝟙 _, ?_, Category.id_comp _⟩, h𝒪, hΓ, hA, M, hM, rfl⟩, .of_comp_right
      (isEquivalence_of_trivialFibration _ fun n => hA' _ (.infer_property _)) (hΦ'.symm ▸ hE')⟩
  have : Quasicategory (QCohTensor S : SSet.{u + 1}) := Operators.quasicategory_total C
  exact (pullback_id S).symm ▸ isLeftAdjoint_id _

end FurtherNotions
