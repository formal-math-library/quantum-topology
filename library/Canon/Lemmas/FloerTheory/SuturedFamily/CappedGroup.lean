/-
Groups of capped systems and cappings that keep the linked generators.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping

/-!
# Groups of capped systems

A group is one of the capped diagrams of a balanced diagram when, around every large compact set,
every capping has for all data a system with that hat group for generic paths.  It is this
property that is carried along the moves to transfer a coherent system: a capped system gives one
on the diagram, and a system on the diagram comes from one capped system as soon as the capping
links no further generators.

## Main definitions

* `FarFloer.Sutured.IsLinkedCapping`: the capping links only linked generators.
* `FarFloer.Sutured.HasCappedGroup`: the group is one of the capped diagrams.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Two generators that a class of discs joins on the capped surface are joined by one on the
diagram. -/
def IsLinkedCapping {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
    (C : D.Capping K) : Prop :=
  ∀ x y : D.Generator,
    Nonempty (WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1) →
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)

open Based in
/-- The group is the integers if there are no circles, and otherwise every capping around a large
compact set has, for all data, a system whose hat group is this group for generic paths. -/
def HasCappedGroup (G : Type) [AddCommGroup G] (D : BalancedDiagram γ) : Prop :=
  (D.size = 0 → Nonempty (G ≃+ ℤ)) ∧
    ∀ [Nonempty D.Surface] (h : 0 < D.size), ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
      ∀ {K : Set D.Surface} (C : D.Capping K), IsCompact K → K₀ ⊆ K →
        ∀ A : AnalyticData (cappedDiagram C h), ∃ oC : Systems A,
          A.HoldsForGenericPath fun J => Nonempty (hatGroup oC J ≃+ G)

end FarFloer.Sutured

end
