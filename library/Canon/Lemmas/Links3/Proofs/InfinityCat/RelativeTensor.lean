import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good

/-!
# Two forms of good relative tensor products

Some proofs write a monoidal quasicategory as a diagram of quasicategories on the opposite of `Δ`;
the official notions take a map to the nerve of that category. The relative nerve of the diagram is
such a map, and the monoidal quasicategory has good relative tensor products in the sense of the
proofs exactly when its relative nerve has them officially. For a quasicategory with `n` compatible
tensor products the same holds in each of the `n` directions.

## Main results

* `Published3.Links.RelativeTensor.hasGoodRelativeTensorProducts_iff`
* `Published3.Links.RelativeTensor.hasGoodEnRelativeTensorProducts_iff`
-/

universe u

open CategoryTheory SSet
open HigherCat.Bridge (diagramBase)

namespace Published3.Links.RelativeTensor

/-- **Good relative tensor products.** A monoidal quasicategory `D`, given as a diagram, has bar
constructions with colimits that are preserved by tensoring exactly when its relative nerve has good
relative tensor products in the official sense. -/
theorem hasGoodRelativeTensorProducts_iff (D : Canon.EnMonoidalQuasicategory.{u} 1) :
    Canon.HasBarColimits D.diagram ↔
      InfinityCat.HasGoodRelativeTensorProducts (diagramBase D.diagram) :=
  (InfinityCat.hasGoodRelativeTensorProducts_diagramBase_iff D).symm

/-- **Good relative tensor products in all directions.** An `E_n`-monoidal quasicategory `C`, given
as a diagram, has good relative tensor products exactly when every underlying monoidal
infinity-category of its relative nerve has them officially. -/
theorem hasGoodEnRelativeTensorProducts_iff {n : ℕ} (C : Canon.EnMonoidalQuasicategory.{u} n) :
    Canon.HasGoodEnRelativeTensorProducts C ↔
      ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ InfinityCat.NDelta.{u} 1),
        InfinityCat.IsUnderlyingMonoidal (diagramBase C.diagram) k r →
          InfinityCat.HasGoodRelativeTensorProducts r := by
  refine ⟨fun h k W r hr =>
    (InfinityCat.hasGoodRelativeTensorProducts_iff_hasBarColimits C k hr).2 (h k), fun h k => ?_⟩
  have hk : InfinityCat.IsUnderlyingMonoidal (diagramBase C.diagram) k
      (diagramBase ((Canon.MultiSimplex.lineThrough k).op ⋙ C.diagram)) :=
    ⟨InfinityCat.isDeltaMonoidal_diagramBase C, _, InfinityCat.isPullback_lineNerve C.diagram k⟩
  exact (InfinityCat.hasGoodRelativeTensorProducts_iff_hasBarColimits C k hk).1 (h k _ _ hk)

end Published3.Links.RelativeTensor
