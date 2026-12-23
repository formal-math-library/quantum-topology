import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.FurtherTheory.SheafColimits.Modules

/-!
# Sheaves on a prestack have small colimits, which tensor products and pullbacks preserve

Over an algebra over the rational numbers small colimits of quasi-coherent sheaves exist on every
prestack and are computed at the points, where sheaves are modules and transports are left adjoints.
So the tensor product preserves them in each variable, and so does pullback.

## Main results

* `FurtherTheory.SheafColimits.hasColimitsOfShape_qcoh_and_detects`: colimits at the points.
* `FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_qcohProj`: tensor products.
* `FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback`: pullbacks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory.SheafColimits

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u + 1}}

/-- The modules over an algebra, as a fibre of all modules, have small colimits. -/
theorem hasColimitsOfShape_moduleFibre (hK : ∀ n, Small.{u} (K.obj n)) (v : (DGAlgebra k) _⦋0⦌) :
    HasColimitsOfShape K (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  exact (hasColimitsOfShape_moduleCategory R K hK).of_iso (moduleFibreIso _).symm

/-- Along every edge of algebras some transport of modules preserves small colimits. -/
theorem exists_transport_preservesColimits (hK : ∀ n, Small.{u} (K.obj n))
    {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t) :
    ∃ F : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) ⟶
        InfinityCat.fibre (moduleOneProj k) t,
      IsAssociatedFunctor (moduleOneProj k) f F ∧ PreservesColimitsOfShape K F := by
  have := quasicategory_dgAlgebra k
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq t
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq f
  obtain rfl : algebraEdge φ = f := Edge.ext hφ
  obtain ⟨F, F₁, _, hF, -, hF₁, -, hR, hS, ⟨adj⟩⟩ := exists_transport_restriction φ
  obtain ⟨F₂, hF₂, W, W₀, W₁, hW⟩ := exists_isAssociatedFunctor_fibre_one
    (isCoCartesianFibration_moduleFamilyProj k) (algebraEdge φ) hF hF₁
  have := quasicategory_of_iso (moduleFibreIso (algebraVertex S)).symm
  refine ⟨F₂, hF₂, fun c x hc => ?_⟩
  obtain ⟨h, z, hp, hh⟩ := hasColimitsOfShape_moduleFibre hK (algebraVertex S) (ι₀ ≫ c ≫ ι₁ ≫ W)
  rw [← W₁]
  refine IsColimitCocone.of_invertibleTransformation hc.1 W hW ?_ hh hp
  rw [W₀]
  exact PreservesColimitsOfShape.iso_comp_iso (moduleFibreIso (algebraVertex R))
    (moduleFibreIso (algebraVertex S)).symm (fun h x hh => adj.isColimitCocone_comp hh) c x hc

/-- **Sheaves on a prestack have small colimits, detected by the evaluations.** -/
theorem hasColimitsOfShape_qcoh_and_detects (hK : ∀ n, Small.{u} (K.obj n)) (Y : Prestack k) :
    HasColimitsOfShape K (QCoh Y : SSet.{u + 1}) ∧
      ∀ (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
        ι₁ ≫ d = SSet.const x → (IsColimitCocone d x ↔
          ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, IsColimitCocone (d ≫ underlyingEvaluation Y y)
            ((underlyingEvaluation Y y).app _ x)) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  obtain ⟨Ψ, hΨ⟩ := exists_qcohIso hM Y
  refine ⟨HasColimitsOfShape.of_iso Ψ (hasColimitsOfShape_coCartesianSections hq rfl
    (fun v => hasColimitsOfShape_moduleFibre hK v) fun f =>
      exists_transport_preservesColimits hK f), fun d x hx => ?_⟩
  rw [← isColimitCocone_comp_iso_iff Ψ.inv d x, isColimitCocone_coCartesianSections_iff hq rfl
    (fun v => hasColimitsOfShape_moduleFibre hK v)
    (fun f => exists_transport_preservesColimits hK f)
    (fun y => Ψ.hom ≫ underlyingEvaluation Y y ≫ (moduleFibreIso _).inv) hΨ
    (ι₁_comp_comp_eq_const Ψ.inv hx)]
  refine forall_congr' fun y => ?_
  rw [← isColimitCocone_comp_iso_iff (moduleFibreIso ((dgPoints.algebra Y).app _ y)).inv
    (d ≫ underlyingEvaluation Y y) _]
  refine iff_of_eq (congrArg₂ IsColimitCocone
    (by rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]) ?_)
  exact congrArg (fun z => (moduleFibreIso _).inv.app _ ((underlyingEvaluation Y y).app _ z))
    (ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.inv_hom_id (op ⦋0⦌)) x)

/-- **The tensor product of sheaves preserves small colimits** in each variable. -/
theorem isCompatibleWithColimitsOfShape_qcohProj (hK : ∀ n, Small.{u} (K.obj n)) (Y : Prestack k) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (qcohProj Y) :=
  have := quasicategory_dgAlgebra k
  have ⟨hc, hd⟩ := hasColimitsOfShape_qcoh_and_detects hK Y
  Prestack.isCompatibleWithColimitsOfShape_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y K
    (fun R => isCompatibleWithColimitsOfShape_modProj R K hK)
    (fun R => isSymmetricMonoidal_modProj R) hc hd

/-- **Pullback of sheaves preserves small colimits.** -/
theorem preservesSmallColimits_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y) :
    PreservesSmallColimits.{u} (underlyingPullback f) :=
  have := quasicategory_dgAlgebra k
  Prestack.preservesSmallColimits_underlyingPullback (isCoCartesianFamily_moduleFamilyProj k) f
    fun Z _ hK => (hasColimitsOfShape_qcoh_and_detects hK Z).2

end FurtherTheory.SheafColimits
