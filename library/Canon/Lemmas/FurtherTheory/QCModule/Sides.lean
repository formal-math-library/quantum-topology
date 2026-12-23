import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafBasics
import Canon.Lemmas.FurtherTheory.QCModule.FreeAction
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# The two sides of the action of sheaves are different

The action of the sheaves on `Y` on those on a point is no right action, and the right one is no
left action: the zero sheaf takes both the zero sheaf and the structure sheaf to the zero sheaf.

## Main results

* `FurtherTheory.QCModule.not_vertexIso_freeSheaf`
* `FurtherTheory.QCModule.not_isEquivalence_of_isEmpty`
* `FurtherTheory.QCModule.not_isLeftTensored_left`
* `FurtherTheory.QCModule.not_isLeftTensored_right`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace FurtherTheory.QCModule

variable {k : Type u} [CommRing k]

/-- The structure sheaf of the point is not the zero sheaf. -/
theorem not_vertexIso_freeSheaf [Nontrivial k] : ¬ (QC (point k) : SSet.{u + 1}).VertexIso
    (freeSheaf PUnit.{u + 1} (point k)) (freeSheaf PEmpty.{u + 1} (point k)) := by
  rintro ⟨i⟩
  have hq := (isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (point k)).isCoCartesianFibration.1
  have := quasicategory_fibre (qcProj (point k)) (NFin.pt 1)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := QC (point k)) i.inv
  exact IntegralKernel.not_isUnitVertex_zero_point (k := k) (IsUnitVertex.of_isInvertibleEdge hq
    (x := freeSheaf PUnit.{u + 1} (point k)) (isUnitVertex_freeSheaves _)
    ((isInvertibleEdge_iff_edge e).2 ((isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ i.isIso_inv))))

variable {X Y : Prestack k} (f : X ⟶ Y) {p : associativeMonoidalTotal (qcProj Y) ⟶ NDelta.{u + 1} 1}
  {q : associativeMonoidalTotal (qcProj X) ⟶ NDelta.{u + 1} 1} {ρ : NDelta.{u + 1} 1 ⟶ NDelta 1}
  {i j : Fin 2}

/-- The objects of the module category are the sheaves on `X`. -/
theorem exists_isEquivalence_underlying (hρ : IsReading ρ i j) (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q (pullbackFunctor f))
    (hρq : associativeMonoidal (qcProj X) ≫ ρ = q) (hρp : associativeMonoidal (qcProj Y) ≫ ρ = p) :
    ∃ U : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)) :
      SSet.{u + 1}) ⟶ QC X, InfinityCat.IsEquivalence U := by
  have hM := hf.isCoCartesianFibration_module hp.isCoCartesianFibration hq.isCoCartesianFibration
  obtain ⟨m, hm⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)))
  obtain ⟨d, hd⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)))
  obtain ⟨U, hU, -⟩ := exists_freeSheaf_value f hρ hp hq hf hρq hρp hm hd
  exact ⟨U, hU⟩

/-- The sheaves on a point are not those on a prestack without points. -/
theorem not_isEquivalence_of_isEmpty [Nontrivial k] (hX : ∀ n, IsEmpty (X.points _⦋n⦌))
    {C : SSet.{u + 1}} {U : C ⟶ QC (point k)} (hU : InfinityCat.IsEquivalence U)
    (V : C ⟶ (QC X : SSet.{u + 1})) : ¬ InfinityCat.IsEquivalence V := fun hV => by
  obtain ⟨_, _, G, -, hG⟩ := id hU
  obtain ⟨t⟩ := nonempty_isTerminal_QC_of_isEmpty X hX
  have hv : ∀ a b : (QC X : SSet.{u + 1}) _⦋0⦌, a = b := fun a b =>
    SSet.yonedaEquiv.symm.injective (t.hom_ext _ _)
  obtain ⟨i⟩ := ModuleObjects.vertexIso_app hG (freeSheaf PUnit.{u + 1} (point k))
  obtain ⟨j⟩ := ModuleObjects.vertexIso_app hG (freeSheaf PEmpty.{u + 1} (point k))
  obtain ⟨e⟩ := nonempty_hoIso_map U (ModuleObjects.vertexIso_of_isEquivalence hV
    (x := G.app _ (freeSheaf PUnit.{u + 1} (point k)))
    (y := G.app _ (freeSheaf PEmpty.{u + 1} (point k))) ⟨eqToIso (congrArg _ (hv _ _))⟩)
  exact not_vertexIso_freeSheaf ⟨i.symm ≪≫ e ≪≫ j⟩

/-- If the sheaves on `X` were also a module category from the other side, each sheaf on `Y` would
act without identifying two inequivalent sheaves on `X`. -/
theorem vertexIso_freeSheaf_of_isLeftTensored (hρ : IsReading ρ i j) (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q (pullbackFunctor f))
    (hρq : associativeMonoidal (qcProj X) ≫ ρ = q) (hρp : associativeMonoidal (qcProj Y) ≫ ρ = p)
    (h : IsLeftTensored (reversedMonoidal p)
      (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f))) {σ τ σ' τ' : Type u}
    (hi : FreeSheafProduct.factors σ τ i = FreeSheafProduct.factors σ' τ' i)
    (e : σ × τ ≃ σ' × τ') :
    (QC X : SSet.{u + 1}).VertexIso (freeSheaf (FreeSheafProduct.factors σ τ j) X)
      (freeSheaf (FreeSheafProduct.factors σ' τ' j) X) := by
  have hM := hf.isCoCartesianFibration_module hp.isCoCartesianFibration hq.isCoCartesianFibration
  obtain ⟨m, hm⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)))
  obtain ⟨d, hd⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)))
  obtain ⟨U, hU, hv⟩ := exists_freeSheaf_value f hρ hp hq hf hρq hρp hm hd
  obtain ⟨z, hz, ⟨a⟩, ⟨b⟩⟩ := hv σ τ
  obtain ⟨z', hz', ⟨a'⟩, ⟨b'⟩⟩ := hv σ' τ'
  have := hρ.isIso
  have hr := eq_of_fst_eq hρp (hz.trans ((congrArg (fun σ => (freeSheaf σ Y).1) hi).trans hz'.symm))
    (((vertex_mem_fibre_iff _ _ _).1 z.2).trans ((vertex_mem_fibre_iff _ _ _).1 z'.2).symm)
  have key := ModuleObjects.vertexIso_of_isLeftTensored_reversedMonoidal hM h (m := m) hd hr
    (ModuleObjects.vertexIso_of_isEquivalence hU ⟨b ≪≫ (vertexIso_freeSheaf e X).some ≪≫ b'.symm⟩)
  obtain ⟨c⟩ := nonempty_hoIso_map U key
  exact ⟨a.symm ≪≫ c ≪≫ a'⟩

/-- **The left action on a point is no right action.** -/
theorem not_isLeftTensored_left [Nontrivial k] (f : point k ⟶ Y) :
    ¬ IsLeftTensored (reversedMonoidal (associativeMonoidal (qcProj Y)))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (point k)))
        (pullbackFunctor f)) := fun h => by
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Y
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) (point k)
  exact not_vertexIso_freeSheaf (vertexIso_freeSheaf_of_isLeftTensored f isReading_id
    (isDeltaMonoidal_associativeMonoidal _) (isDeltaMonoidal_associativeMonoidal _)
    (QCPullback.isMonoidalFunctor_lift f _) (Category.comp_id _) (Category.comp_id _) h
    (σ := PEmpty) (τ := PUnit) (σ' := PEmpty) (τ' := PEmpty) rfl (Equiv.equivOfIsEmpty _ _))

/-- **The right action on a point is no left action.** -/
theorem not_isLeftTensored_right [Nontrivial k] (f : point k ⟶ Y) :
    ¬ IsLeftTensored (associativeMonoidal (qcProj Y))
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal (associativeMonoidal (qcProj (point k))))
        (pullbackFunctor f)) := fun h => by
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Y
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) (point k)
  exact not_vertexIso_freeSheaf (vertexIso_freeSheaf_of_isLeftTensored f isReading_reverse
    (isDeltaMonoidal_associativeMonoidal _).reversedMonoidal
    (isDeltaMonoidal_associativeMonoidal _).reversedMonoidal
    (ModuleReversal.isMonoidalFunctor_reversed (QCPullback.isMonoidalFunctor_lift f _)) rfl rfl
    ((RightTensored.reversedMonoidal_reversedMonoidal (associativeMonoidal (qcProj Y))).symm ▸ h)
    (σ := PUnit) (τ := PEmpty) (σ' := PEmpty) (τ' := PEmpty) rfl (Equiv.equivOfIsEmpty _ _))

end FurtherTheory.QCModule
