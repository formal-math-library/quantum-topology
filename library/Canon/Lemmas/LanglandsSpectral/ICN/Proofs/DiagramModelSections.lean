import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramLocality
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsNatural

/-!
# Maps out of a diagram over animated algebras of semifree models

Over a family of semifree models the maps out of a diagram of classical points are the sections
over the diagram of the values at the tensor products of the models with the resolutions of the
algebras of the diagram.  This is strictly natural in the family, so along maps of models.

## Main definitions

* `LanglandsSpectral.diagramModelUnit`: the resolved algebras in what the diagram generates.
* `LanglandsSpectral.diagramModelSections`: the map to sections.

## Main results

* `LanglandsSpectral.isWeakEquivalence_diagramModelSections`
* `LanglandsSpectral.diagramModelSections_natural`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction LanglandsStatement
open DerivedGeometry.RanContractible CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ ReductionPoint X)

/-- The resolved algebras of a diagram, over animated algebras. -/
abbrev diagramModels : Over (animatedAlgebras k : SSet.{u + 1}) :=
  Over.mk (nerveMap (diagramAlgebras F) ≫ resolutionPoints k ≫ toAnimated k)

/-- The resolved algebras of a diagram in what it generates. -/
def diagramModelUnit : diagramModels F ⟶ diagramSupport F :=
  (exists_resolved_diagramUnit F).choose

/-- They generate it. -/
theorem isLocalAlong_diagramModelUnit {V : Over (animatedAlgebras k : SSet.{u + 1})}
    (hV : SSet.leftFibrations V.hom) : SSet.IsLocalAlong (diagramModelUnit F) V :=
  (exists_resolved_diagramUnit F).choose_spec V hV

variable {D : Type (u + 1)} [Category.{u} D] (Q : D ⥤ CommDGAlgCat.{u} k)
  (hQ : ∀ d, IsSemifree (Q.obj d)) {T : Over (animatedAlgebras k : SSet.{u + 1})}
  (t : T.left ⟶ nerve D) (ht : t ≫ modelsPoints Q hQ = T.hom)
  {ρ : arrowTriples (diagramSupport F).hom (𝟙 _) ⟶ (diagramSupport F).left}
  (hρ : ρ ≫ (diagramSupport F).hom = arrowTriples.hom (diagramSupport F).hom (𝟙 _))
  (Z : Prestack k)

/-- **Maps out of a diagram over models, as sections** over the diagram of the values at the
tensor products with the resolutions. -/
def diagramModelSections :
    mapOver T.hom (diagramStack F Z).obj.hom ⟶
      mapOver (tensorArrowLeft Q hQ t (K := diagramModels F) (nerveMap (diagramAlgebras F)) ≫
        arrowTarget (animatedAlgebras k)) Z.obj.hom :=
  toSections (K := diagramModels F) Z.obj ρ hρ (diagramModelUnit F) _ _
    (tensorArrowLeft_source Q hQ t _ ht) (tensorArrowRight_source Q hQ t _ rfl)
    (tensorArrowRight_target Q hQ t _)

/-- **They are all of them.** -/
theorem isWeakEquivalence_diagramModelSections
    (hρc : constTriple (diagramSupport F).hom (𝟙 _) ≫ ρ =
      pullback.fst (diagramSupport F).hom (𝟙 _)) :
    HigherCat.IsWeakEquivalence (diagramModelSections F Q hQ t ht hρ Z) := by
  have := animatedAlgebras.quasicategory k
  have hE := isEquivalence_toAnimated k
  refine isWeakEquivalence_toSections_of_vertices ρ hρ (diagramModelUnit F) _ _ _ _ _ Z.property
    fun v => ?_
  refine isWeakEquivalence_toSections_point ρ hρ (diagramModelUnit F)
    (leftFibrations_diagramSupport F) Z.property hρc
    (fun _ => isLocalAlong_diagramModelUnit F (leftFibrations_hom Z.property)) _
    (SSet.const_comp _ _).symm _ _ _ _ _ fun x => ?_
  obtain ⟨d, hd⟩ := (nerveEquiv (C := D)).symm.surjective (t.app _ v)
  have hv : SSet.const v ≫ t = (SSet.const (nerveEquiv.symm d) : (Δ[0] : SSet.{u + 1}) ⟶ _) := by
    rw [SSet.const_comp, hd]
  refine isInitialOver_tensorSection_family Q hQ (K := diagramModels F) _ hE rfl d _ ?_ _ _ ?_ ?_
    _ _ _ x
  · rw [modelPoint, hd, ← NatTrans.comp_app_apply, ht]
  · exact whiskerRight_tensorArrowLeft Q hQ t _ v d hv
  · exact whiskerRight_tensorArrowRight Q hQ t _ v d hv

/-- **They are natural in the family of models.** -/
theorem diagramModelSections_natural {T' : Over (animatedAlgebras k : SSet.{u + 1})} (j : T' ⟶ T) :
    mapOver.precomp j.left (Over.w j) (diagramStack F Z).obj.hom ≫
        diagramModelSections F Q hQ (j.left ≫ t) (by rw [Category.assoc, ht, Over.w j]) hρ Z =
      diagramModelSections F Q hQ t ht hρ Z ≫
        mapOver.precomp (j.left ▷ (diagramModels F).left) (by
          rw [← Category.assoc]
          exact congrArg (· ≫ arrowTarget (animatedAlgebras k))
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ transformationArrows _ _)
              (whiskerRight_pairPoints (K := diagramModels F) t
                (nerveMap (diagramAlgebras F)) j.left)))) Z.obj.hom :=
  toSections_natural_of_eq (W := Z.obj) (K := diagramModels F) _ _ _ _ _ ρ hρ _ j _ _
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ transformationArrows _ _)
      (whiskerRight_pairPoints (K := diagramModels F) t (nerveMap (diagramAlgebras F)) j.left)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ transformationArrows _ _)
      (whiskerRight_pairPoints (K := diagramModels F) t (nerveMap (diagramAlgebras F)) j.left)))
    _ _ _

end LanglandsSpectral

end
