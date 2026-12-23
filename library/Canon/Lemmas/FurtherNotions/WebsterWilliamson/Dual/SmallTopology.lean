import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmallExtension
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.Over

/-!
# The étale topology on the étale schemes over a chart

## Main definitions

* `FurtherNotions.WebsterWilliamson.smallTopology p`: the étale topology on the étale schemes over a
  chart `p`. The functor to the charts over `p` is continuous and cocontinuous.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack QuotientStack.Chart

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (p : Chart S F)

instance : EssentiallySmall.{0} (EtaleSchemes p.ring p.level) :=
  essentiallySmall_of_fully_faithful (smallCharts p)

instance : RepresentablyFlat (smallCharts p) :=
  (ClosedParts.id S F).representablyFlat p

instance : (smallCharts p).LocallyCoverDense ((etaleTopology S F).over p) where
  functorPushforward_functorPullback_mem Z T := by
    rw [GrothendieckTopology.mem_over_iff]
    intro P
    obtain ⟨q, f, hf, hf', hP⟩ := (GrothendieckTopology.mem_over_iff _ _).1 T.2 P
    obtain ⟨Z', g, e, he⟩ := exists_etaleMap f hf'.etale
    have hl : Z'.2.1 = Z.2.1 := (le_antisymm e.hom.level_le e.inv.level_le).trans hf'.level_eq
    refine ⟨etaleChart p Z', etaleMap g, (Sieve.overEquiv_iff _ _).2 ⟨Z', g,
      Over.homMk (𝟙 _) ((Category.id_comp _).trans (etaleMap_comp g).symm), ?_, ?_⟩,
        ⟨sub_self 0, hl, EtaleSchemes.etale_functions g⟩, ?_⟩
    · let f' : Over.mk (f ≫ etaleChartMap p Z) ⟶ (smallCharts p).obj Z := Over.homMk f
      let e' : (smallCharts p).obj Z' ⟶ Over.mk (f ≫ etaleChartMap p Z) :=
        Over.homMk e.hom ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ etaleChartMap p Z) he).trans (etaleMap_comp g)))
      have h : e' ≫ f' = (smallCharts p).map g := Over.OverMorphism.ext he
      change T.1 ((smallCharts p).map g)
      exact h ▸ T.1.downward_closed ((Sieve.overEquiv_iff _ _).1 hf) e'
    · exact Over.OverMorphism.ext (Category.id_comp _).symm
    · obtain ⟨P, rfl⟩ := hP
      refine ⟨P.comap e.inv.algHom.toRingHom, ?_⟩
      have h : e.inv ≫ etaleMap g = f := (Iso.inv_comp_eq e).2 he.symm
      exact congrArg (fun a : q ⟶ etaleChart p Z ↦ P.comap a.algHom.toRingHom) h

/-- The étale topology on the étale schemes over a chart. -/
def smallTopology : GrothendieckTopology (EtaleSchemes p.ring p.level) :=
  (smallCharts p).restrictedTopology ((etaleTopology S F).over p)

instance : (smallCharts p).IsCocontinuous (smallTopology p) ((etaleTopology S F).over p) :=
  inferInstanceAs ((smallCharts p).IsCocontinuous ((smallCharts p).restrictedTopology _) _)

instance : (smallCharts p).IsContinuous (smallTopology p) ((etaleTopology S F).over p) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    ((smallCharts p).coverPreserving_restrictedTopology _)

instance : (smallCharts p ⋙ Over.forget p).IsContinuous (smallTopology p) (etaleTopology S F) :=
  Functor.isContinuous_comp _ _ _ ((etaleTopology S F).over p) _

instance : (smallCharts p ⋙ Over.forget p).IsCocontinuous (smallTopology p) (etaleTopology S F) :=
  isCocontinuous_comp (smallCharts p) (Over.forget p) _ ((etaleTopology S F).over p)

end FurtherNotions.WebsterWilliamson
