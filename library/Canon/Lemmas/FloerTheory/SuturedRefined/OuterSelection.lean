/-
Groups of the outer generators on the cappings of a balanced diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerTheory.SuturedJoined.CappedClasses
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedGroups
import Canon.Sutured.DecomposingSurface

/-!
# Outer generators of capped diagrams

A class of discs on a capping joins generators of one `Spin^c` structure, so the generators of
the structures that are outer for a decomposing surface give on every capping a set closed under
the hat classes.  A group is one of the outer generators of a diagram when every capping around a
large compact set has a system with this group of the set for generic paths.  It passes from one
diagram to another as soon as the large cappings of the second have selected partners among the
cappings of the first.

## Main definitions

* `FarFloer.Sutured.outerGenerators`, `FarFloer.Sutured.cappedOuter`: the sets.
* `FarFloer.Sutured.HasCappedOuterGroup`: the group.
* `FarFloer.Sutured.CarriesOuterGroups`: the large cappings of the second diagram have partners.
* `FarFloer.Sutured.HasOuterCore`: the cappings around a core are partners.

## Main results

* `FarFloer.Sutured.isClassClosed_cappedOuter`: the sets are closed.
* `FarFloer.Sutured.HasCappedOuterGroup.of_carries`, `FarFloer.Sutured.HasCappedOuterGroup.of_core`:
  transfer.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured
open FarFloer.Based (AnalyticData Systems cappedDiagram NearlySymmetricData)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {D D' : BalancedDiagram γ}

/-- The generators whose structure is outer for the surface. -/
def outerGenerators (S : DecomposingSurface γ) (D : BalancedDiagram γ) : Set D.Generator :=
  {x | ∀ s, D.IsGeneratorSpinc x s → S.IsOuter s}

/-- Whether a generator is outer is read from any structure of it. -/
theorem mem_outerGenerators_iff {x : D.Generator} {s : γ.Spinc} (hs : D.IsGeneratorSpinc x s) :
    x ∈ outerGenerators S D ↔ S.IsOuter s :=
  ⟨fun h => h s hs, fun h _ ht => (D.existsUnique_isGeneratorSpinc x).unique hs ht ▸ h⟩

/-- Generators with one structure are outer together. -/
theorem mem_outerGenerators_congr {x : D.Generator} {x' : D'.Generator} {s : γ.Spinc}
    (hs : D.IsGeneratorSpinc x s) (hs' : D'.IsGeneratorSpinc x' s) :
    x ∈ outerGenerators S D ↔ x' ∈ outerGenerators S D' :=
  (mem_outerGenerators_iff hs).trans (mem_outerGenerators_iff hs').symm

variable [Nonempty D.Surface]

/-- The outer generators on a capping. -/
def cappedOuter (S : DecomposingSurface γ) {K : Set D.Surface} (C : D.Capping K)
    (h : 0 < D.size) : Set (cappedDiagram C h).Generator :=
  C.generatorEquiv '' outerGenerators S D

/-- **The outer generators are closed** under the hat classes of every capping. -/
theorem isClassClosed_cappedOuter {K : Set D.Surface} (C : D.Capping K) (h : 0 < D.size) :
    IsClassClosed (cappedOuter S C h) := fun u v φ _ => by
  obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective u
  obtain ⟨y, rfl⟩ := C.generatorEquiv.surjective v
  obtain ⟨s, hx, hy⟩ := exists_isGeneratorSpinc_of_capped_class C φ
  exact (C.generatorEquiv.injective.mem_set_image).trans
    ((mem_outerGenerators_congr hx hy).trans C.generatorEquiv.injective.mem_set_image.symm)

omit [Nonempty D.Surface] in
/-- The group is that of the outer generators if there are no circles, and otherwise every capping
around a large compact set has, for all data, a system with this group of the outer generators
for generic paths. -/
def HasCappedOuterGroup (S : DecomposingSurface γ) (G : Type) [AddCommGroup G]
    (D : BalancedDiagram γ) : Prop :=
  (D.size = 0 → Nonempty (G ≃+ (↥(outerGenerators S D) →₀ ℤ))) ∧
    ∀ [Nonempty D.Surface] (h : 0 < D.size), ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
      ∀ {K : Set D.Surface} (C : D.Capping K), IsCompact K → K₀ ⊆ K →
        ∀ A : AnalyticData (cappedDiagram C h), ∃ oC : Systems A,
          A.HoldsForGenericPath fun J => Nonempty (hatGroupOn oC J (cappedOuter S C h) ≃+ G)

omit [Nonempty D.Surface] in
/-- Around every compact set of the first diagram there is a capping with selected partners in
both directions, for the outer generators, with a given capping of the second around a large
compact set. -/
def CarriesOuterGroups (S : DecomposingSurface γ) (D D' : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D.Surface] [Nonempty D'.Surface] (h : 0 < D.size) (h' : 0 < D'.size)
    {K : Set D.Surface}, IsCompact K → ∃ L : Set D'.Surface, IsCompact L ∧
      ∀ {L' : Set D'.Surface} (C' : D'.Capping L'), IsCompact L' → L ⊆ L' →
        ∃ C : D.Capping K,
          HasSelectedPartners (cappedDiagram C' h') (cappedDiagram C h) (cappedOuter S C' h')
              (cappedOuter S C h) ∧
            HasSelectedPartners (cappedDiagram C h) (cappedDiagram C' h') (cappedOuter S C h)
              (cappedOuter S C' h')

omit [Nonempty D.Surface] in
/-- All cappings around a compact core are partners of each other for the outer generators. -/
def HasOuterCore (S : DecomposingSurface γ) (D : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D.Surface] (h : 0 < D.size), ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
    ∀ {K K' : Set D.Surface} (C : D.Capping K) (C' : D.Capping K'), K₀ ⊆ C.map.source →
      K₀ ⊆ C'.map.source →
        HasSelectedPartners (cappedDiagram C h) (cappedDiagram C' h) (cappedOuter S C h)
          (cappedOuter S C' h)

omit [Nonempty D.Surface] in
open FarFloer.Based in
/-- A group of a system passes back to selected partners. -/
theorem exists_systems_of_selectedPartners {P Q : BasedDiagram} {U : Set P.Generator}
    {U' : Set Q.Generator} (h : HasSelectedPartners P Q U U') {G : Type} [AddCommGroup G]
    {A' : AnalyticData Q} (o' : Systems A')
    (hG : A'.HoldsForGenericPath fun J => Nonempty (hatGroupOn o' J U' ≃+ G))
    (A : AnalyticData P) :
    ∃ oP : Systems A, A.HoldsForGenericPath fun J => Nonempty (hatGroupOn oP J U ≃+ G) := by
  obtain ⟨oP, hiso⟩ := h A A' o'
  obtain ⟨J', hJ', ⟨e⟩⟩ := A'.exists_of_holdsForGenericPath hiso hG
  exact ⟨oP, NearlySymmetricData.HoldsForGenericPath.mono hJ' fun J ⟨f⟩ => ⟨f.symm.trans e⟩⟩

/-- **The group is carried** to a diagram with circles whose large cappings have partners. -/
theorem HasCappedOuterGroup.of_carries {G : Type} [AddCommGroup G]
    (hG : HasCappedOuterGroup S G D) (h : 0 < D.size) (h' : 0 < D'.size)
    (hcar : CarriesOuterGroups S D D') : HasCappedOuterGroup S G D' := by
  refine ⟨fun h0 => absurd h0 h'.ne', fun _ => ?_⟩
  obtain ⟨K, hK, hgroup⟩ := hG.2 h
  obtain ⟨L, hL, hpartner⟩ := hcar h h' hK
  refine ⟨L, hL, fun {L'} C' hL' hLL' A' => ?_⟩
  obtain ⟨C, hC, -⟩ := hpartner C' hL' hLL'
  obtain ⟨A⟩ := Based.nonempty_analyticData (cappedDiagram C h)
  obtain ⟨oC, hoC⟩ := hgroup C hK Subset.rfl A
  exact exists_systems_of_selectedPartners hC oC hoC A'

/-- **The group is carried to a diagram with a core**, some capping of which has partners on a
capping of the first diagram around any compact sets. -/
theorem HasCappedOuterGroup.of_core [Nonempty D'.Surface] {G : Type} [AddCommGroup G]
    (hG : HasCappedOuterGroup S G D) (h : 0 < D.size) (h' : 0 < D'.size)
    (hcore : HasOuterCore S D')
    (hcap : ∀ {K : Set D.Surface} (_ : IsCompact K) {K₁ : Set D'.Surface} (_ : IsCompact K₁),
      ∃ (C : D.Capping K) (C' : D'.Capping K₁), HasSelectedPartners (cappedDiagram C' h')
        (cappedDiagram C h) (cappedOuter S C' h') (cappedOuter S C h)) :
    HasCappedOuterGroup S G D' := by
  refine ⟨fun h0 => absurd h0 h'.ne', fun _ => ?_⟩
  obtain ⟨K, hK, hgroup⟩ := hG.2 h
  obtain ⟨K₁, hK₁, hsame⟩ := hcore h'
  refine ⟨K₁, hK₁, fun {L} C'' _ hL A' => ?_⟩
  obtain ⟨C, C', hC⟩ := hcap hK hK₁
  obtain ⟨A⟩ := Based.nonempty_analyticData (cappedDiagram C h)
  obtain ⟨oC, hoC⟩ := hgroup C hK Subset.rfl A
  exact exists_systems_of_selectedPartners
    ((hsame C'' C' (hL.trans C''.subset_source)
      C'.subset_source).trans hC) oC hoC A'

end FarFloer.Sutured

end
