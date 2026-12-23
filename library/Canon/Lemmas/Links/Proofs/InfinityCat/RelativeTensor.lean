import Canon.Bridge.Proofs.HigherCat.Morita.Reindexing
import Canon.Bridge.Proofs.InfinityCat.Rectification.DeltaSpan
import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good

/-!
# Good relative tensor products in two models of monoidal infinity-categories

A monoidal infinity-category is a diagram of quasicategories on `Δᵒᵖ` that satisfies the Segal
condition, `Canon.EnMonoidalQuasicategory 1`, or a coCartesian fibration over the nerve of `Δᵒᵖ`
that satisfies it, `InfinityCat.IsDeltaMonoidal 1`. The relative nerve turns a diagram into a
fibration, `HigherCat.Bridge.diagramBase`, and the rectification turns a fibration into a diagram,
`InfinityCat.Rectification.enMonoidal`. Across both the two conditions of having good relative
tensor products correspond.

## Main results

* `Published.Links.RelativeTensor.exists_span_enMonoidal`: a fibration is equivalent over the base
  to the relative nerve of its rectification.
* `Published.Links.RelativeTensor.hasGoodRelativeTensorProducts_diagram`: the comparison for
  diagrams.
* `Published.Links.RelativeTensor.hasGoodRelativeTensorProducts_fibration`: the comparison for
  fibrations.
-/

universe u

open CategoryTheory InfinityCat

namespace Published.Links.RelativeTensor

/-- A diagram `D` of quasicategories that is a monoidal infinity-category has good relative tensor
products in the sense of `Canon.HasGoodRelativeTensorProducts` exactly when its relative nerve, a
fibration over the nerve of `Δᵒᵖ`, has them in the sense of
`InfinityCat.HasGoodRelativeTensorProducts`. -/
theorem hasGoodRelativeTensorProducts_diagram (D : Canon.EnMonoidalQuasicategory.{u} 1) :
    Canon.HasGoodRelativeTensorProducts D ↔
      InfinityCat.HasGoodRelativeTensorProducts (HigherCat.Bridge.diagramBase D.diagram) :=
  (hasGoodRelativeTensorProducts_diagramBase_iff D).symm

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1} (hp : IsDeltaMonoidal 1 p)

/-- A monoidal infinity-category `p`, as a fibration over the nerve of `Δᵒᵖ`, is equivalent over
that nerve to the relative nerve of its rectification: both receive trivial fibrations, compatible
with the projections, from one simplicial set. -/
theorem exists_span_enMonoidal : ∃ (E : SSet.{u}) (φ : E ⟶ C)
    (ψ : E ⟶ Canon.relativeNerve (Rectification.enMonoidal hp).diagram),
      φ ≫ p = ψ ≫ HigherCat.Bridge.diagramBase (Rectification.enMonoidal hp).diagram ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp φ ∧
          (MorphismProperty.monomorphisms SSet.{u}).rlp ψ := by
  obtain ⟨E, φ, ψ, h, hφ, hψ⟩ := Rectification.exists_straighten_span hp.isCoCartesianFibration
  exact ⟨E, φ, ψ ≫ (HigherCat.Bridge.reindexIso _).inv,
    h.trans (HigherCat.Bridge.comp_reindexIso_inv_diagramBase _ ψ).symm, hφ,
    HigherCat.Bridge.rlp_comp_reindexIso_inv _ hψ⟩

/-- A monoidal infinity-category `p`, as a fibration over the nerve of `Δᵒᵖ`, has good relative
tensor products in the sense of `InfinityCat.HasGoodRelativeTensorProducts` exactly when its
rectification, a diagram of quasicategories, has them in the sense of
`Canon.HasGoodRelativeTensorProducts`. -/
theorem hasGoodRelativeTensorProducts_fibration :
    InfinityCat.HasGoodRelativeTensorProducts p ↔
      Canon.HasGoodRelativeTensorProducts (Rectification.enMonoidal hp) := by
  obtain ⟨E, φ, ψ, h, hφ, hψ⟩ := exists_span_enMonoidal hp
  rw [hasGoodRelativeTensorProducts_diagram, ← hasGoodRelativeTensorProducts_comp_iff_of_rlp hφ, h,
    hasGoodRelativeTensorProducts_comp_iff_of_rlp hψ]

end Published.Links.RelativeTensor
