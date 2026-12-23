import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CechNerveEquivalence

/-!
# Left adjoints preserve Čech conerves

A left adjoint carries colimits of objects under a vertex to colimits of objects under its image
(Lurie, *Higher topos theory*, Propositions 5.2.3.5 and 5.2.5.1), so it carries an augmented Čech
conerve of an edge to one of the image of the edge.

## Main results

* `InfinityCat.Adjunction.isColimitCocone_postcompTo`: colimits under a vertex are preserved.
* `InfinityCat.Adjunction.isAugmentedCechConerve_comp`: conerves are preserved.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Adjunction

attribute [local instance] quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A left adjoint carries colimits of objects under a vertex to colimits under its image. -/
theorem isColimitCocone_postcompTo (adj : InfinityCat.Adjunction F G) {a : C.obj _⦋0⦌}
    {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ underObjects (𝟙 C.obj) a}
    {x : (underObjects (𝟙 C.obj) a) _⦋0⦌} (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ underObjects.postcompTo F.hom (c := F.hom.app _ a) rfl)
      ((underObjects.postcompTo F.hom (c := F.hom.app _ a) rfl).app _ x) :=
  hh.map_underObjects (arrowsFrom.base F.hom) (arrowsFrom.π F.hom) (arrowsFrom.idArrow F.hom)
    arrowsFrom.idArrow_base arrowsFrom.idArrow_π arrowsFrom.isInitialOver_base_idArrow a
    fun y => by
      have hq : ∀ d, ∃ z, (arrowsFrom.π F.hom).app _ z = d ∧
          IsFinalOver (arrowsFrom.π F.hom) z := fun d =>
        (adj.exists_isStronglyFinal_overObjects d).elim fun v hv =>
          arrowsFrom.exists_isFinalOver v hv
      obtain ⟨w, hw, hfin⟩ := underObjects.exists_lift_isFinalOver hq
        (congrArg (fun φ : C.obj ⟶ D.obj => φ.app _ a) arrowsFrom.idArrow_π) y
      exact ⟨w, hw, underObjects.isFinalOver_postcompTo _ hfin⟩

/-- **A left adjoint carries an augmented Čech conerve of an edge to one of its image.** -/
theorem isAugmentedCechConerve_comp (adj : InfinityCat.Adjunction F G) {a b : C.obj _⦋0⦌}
    {f : SSet.Edge a b} {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C.obj}
    (hX : IsAugmentedCechConerve f X) : IsAugmentedCechConerve (f.map F.hom) (X ≫ F.hom) :=
  hX.map fun _ => adj.isColimitCocone_postcompTo

end InfinityCat.Adjunction
