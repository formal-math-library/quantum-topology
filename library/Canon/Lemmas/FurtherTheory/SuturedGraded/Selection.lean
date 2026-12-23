/-
Groups of the generators with chosen Spin^c structures on the cappings of a balanced diagram.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.OuterCore

/-!
# Generators with chosen structures

Let `O` be a set of `Spin^c` structures.  The generators with a structure in `O` give on every
capping of the diagram a set closed under the hat classes, as a class of disks joins generators of
one structure.  A group belongs to `O` on a diagram when every capping around a large compact set
has, for all data, a system with this group of these generators for generic paths.  For the outer
structures of a decomposing surface this is `FarFloer.Sutured.HasCappedOuterGroup`; here `O` is
any set, in particular a single structure.

## Main definitions

* `FurtherTheory.SuturedGraded.generatorsIn`: the generators.
* `FurtherTheory.SuturedGraded.HasGroupIn`: the group.
* `FurtherTheory.SuturedGraded.CarriesGroupsIn`: the large cappings of the second diagram have
  partners among those of the first.
* `FurtherTheory.SuturedGraded.HasCoreIn`: the cappings around a core are partners.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured FarFloer.Sutured
open FarFloer.Based (AnalyticData Systems cappedDiagram)

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D' D'' : BalancedDiagram γ}

/-- The generators whose structure lies in the set. -/
def generatorsIn (O : Set γ.Spinc) (D : BalancedDiagram γ) : Set D.Generator :=
  {x | ∀ s, D.IsGeneratorSpinc x s → s ∈ O}

/-- Membership is read from any structure of the generator. -/
theorem mem_generatorsIn_iff {x : D.Generator} {s : γ.Spinc} (hs : D.IsGeneratorSpinc x s) :
    x ∈ generatorsIn O D ↔ s ∈ O :=
  ⟨fun h => h s hs, fun h _ ht => (D.existsUnique_isGeneratorSpinc x).unique hs ht ▸ h⟩

/-- Generators with one structure are chosen together. -/
theorem mem_generatorsIn_congr {x : D.Generator} {x' : D'.Generator} {s : γ.Spinc}
    (hs : D.IsGeneratorSpinc x s) (hs' : D'.IsGeneratorSpinc x' s) :
    x ∈ generatorsIn O D ↔ x' ∈ generatorsIn O D' :=
  (mem_generatorsIn_iff hs).trans (mem_generatorsIn_iff hs').symm

/-- The generators of one structure. -/
theorem generatorsIn_singleton (s : γ.Spinc) :
    generatorsIn {s} D = {x | D.IsGeneratorSpinc x s} :=
  Set.ext fun x => by
    obtain ⟨t, ht, -⟩ := D.existsUnique_isGeneratorSpinc x
    rw [mem_generatorsIn_iff ht]
    exact ⟨fun h => (show t = s from h) ▸ ht,
      fun h => (D.existsUnique_isGeneratorSpinc x).unique ht h⟩

variable [Nonempty D.Surface]

/-- The chosen generators on a capping. -/
def cappedIn (O : Set γ.Spinc) {K : Set D.Surface} (C : D.Capping K) (h : 0 < D.size) :
    Set (cappedDiagram C h).Generator :=
  C.generatorEquiv '' generatorsIn O D

/-- **The chosen generators are closed** under the hat classes of every capping. -/
theorem isClassClosed_cappedIn {K : Set D.Surface} (C : D.Capping K) (h : 0 < D.size) :
    IsClassClosed (cappedIn O C h) := fun u v φ _ => by
  obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective u
  obtain ⟨y, rfl⟩ := C.generatorEquiv.surjective v
  obtain ⟨s, hx, hy⟩ := exists_isGeneratorSpinc_of_capped_class C φ
  exact (C.generatorEquiv.injective.mem_set_image).trans
    ((mem_generatorsIn_congr hx hy).trans C.generatorEquiv.injective.mem_set_image.symm)

omit [Nonempty D.Surface] in
/-- The group is free on the chosen generators if there are no circles, and otherwise every
capping around a large compact set has, for all data, a system with this group of the chosen
generators for generic paths. -/
def HasGroupIn (O : Set γ.Spinc) (G : Type) [AddCommGroup G] (D : BalancedDiagram γ) : Prop :=
  (D.size = 0 → Nonempty (G ≃+ (↥(generatorsIn O D) →₀ ℤ))) ∧
    ∀ [Nonempty D.Surface] (h : 0 < D.size), ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
      ∀ {K : Set D.Surface} (C : D.Capping K), IsCompact K → K₀ ⊆ K →
        ∀ A : AnalyticData (cappedDiagram C h), ∃ oC : Systems A,
          A.HoldsForGenericPath fun J => Nonempty (hatGroupOn oC J (cappedIn O C h) ≃+ G)

omit [Nonempty D.Surface] in
/-- Around every compact set of the first diagram there is a capping with selected partners in
both directions, for the chosen generators, with a given capping of the second around a large
compact set. -/
def CarriesGroupsIn (O : Set γ.Spinc) (D D' : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D.Surface] [Nonempty D'.Surface] (h : 0 < D.size) (h' : 0 < D'.size)
    {K : Set D.Surface}, IsCompact K → ∃ L : Set D'.Surface, IsCompact L ∧
      ∀ {L' : Set D'.Surface} (C' : D'.Capping L'), IsCompact L' → L ⊆ L' →
        ∃ C : D.Capping K,
          HasSelectedPartners (cappedDiagram C' h') (cappedDiagram C h) (cappedIn O C' h')
              (cappedIn O C h) ∧
            HasSelectedPartners (cappedDiagram C h) (cappedDiagram C' h') (cappedIn O C h)
              (cappedIn O C' h')

omit [Nonempty D.Surface] in
/-- All cappings around a compact core are partners of each other for the chosen generators. -/
def HasCoreIn (O : Set γ.Spinc) (D : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D.Surface] (h : 0 < D.size), ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
    ∀ {K K' : Set D.Surface} (C : D.Capping K) (C' : D.Capping K'), K₀ ⊆ C.map.source →
      K₀ ⊆ C'.map.source →
        HasSelectedPartners (cappedDiagram C h) (cappedDiagram C' h) (cappedIn O C h)
          (cappedIn O C' h)

/-- **The group is carried** to a diagram with circles whose large cappings have partners. -/
theorem HasGroupIn.of_carries {G : Type} [AddCommGroup G] (hG : HasGroupIn O G D)
    (h : 0 < D.size) (h' : 0 < D'.size) (hcar : CarriesGroupsIn O D D') : HasGroupIn O G D' := by
  refine ⟨fun h0 => absurd h0 h'.ne', fun _ => ?_⟩
  obtain ⟨K, hK, hgroup⟩ := hG.2 h
  obtain ⟨L, hL, hpartner⟩ := hcar h h' hK
  refine ⟨L, hL, fun {L'} C' hL' hLL' A' => ?_⟩
  obtain ⟨C, hC, -⟩ := hpartner C' hL' hLL'
  obtain ⟨A⟩ := FarFloer.Based.nonempty_analyticData (cappedDiagram C h)
  obtain ⟨oC, hoC⟩ := hgroup C hK Subset.rfl A
  exact exists_systems_of_selectedPartners hC oC hoC A'

/-- **The group is carried to a diagram with a core**, some capping of which has partners on a
capping of the first diagram around any compact sets. -/
theorem HasGroupIn.of_core [Nonempty D'.Surface] {G : Type} [AddCommGroup G]
    (hG : HasGroupIn O G D) (h : 0 < D.size) (h' : 0 < D'.size) (hcore : HasCoreIn O D')
    (hcap : ∀ {K : Set D.Surface} (_ : IsCompact K) {K₁ : Set D'.Surface} (_ : IsCompact K₁),
      ∃ (C : D.Capping K) (C' : D'.Capping K₁), HasSelectedPartners (cappedDiagram C' h')
        (cappedDiagram C h) (cappedIn O C' h') (cappedIn O C h)) :
    HasGroupIn O G D' := by
  refine ⟨fun h0 => absurd h0 h'.ne', fun _ => ?_⟩
  obtain ⟨K, hK, hgroup⟩ := hG.2 h
  obtain ⟨K₁, hK₁, hsame⟩ := hcore h'
  refine ⟨K₁, hK₁, fun {L} C'' _ hL A' => ?_⟩
  obtain ⟨C, C', hC⟩ := hcap hK hK₁
  obtain ⟨A⟩ := FarFloer.Based.nonempty_analyticData (cappedDiagram C h)
  obtain ⟨oC, hoC⟩ := hgroup C hK Subset.rfl A
  exact exists_systems_of_selectedPartners
    ((hsame C'' C' (hL.trans C''.subset_source) C'.subset_source).trans hC) oC hoC A'

omit [Nonempty D.Surface] in
/-- Carrying groups composes through a diagram with circles. -/
theorem CarriesGroupsIn.trans [Nonempty D'.Surface] (h' : 0 < D'.size)
    (h₁ : CarriesGroupsIn O D D') (h₂ : CarriesGroupsIn O D' D'') : CarriesGroupsIn O D D'' := by
  intro _ _ hs hs'' K hK
  obtain ⟨L, hL, hp₁⟩ := h₁ hs h' hK
  obtain ⟨L₂, hL₂, hp₂⟩ := h₂ h' hs'' hL
  refine ⟨L₂, hL₂, fun {L'} C'' hL' hsub => ?_⟩
  obtain ⟨C', hC', hC''⟩ := hp₂ C'' hL' hsub
  obtain ⟨C, hC, hback⟩ := hp₁ C' hL Subset.rfl
  exact ⟨C, hC'.trans hC, hback.trans hC''⟩

/-- **The core passes** to a diagram whose large cappings have partners among the cappings of a
diagram with a core. -/
theorem HasCoreIn.of_carries (hs : 0 < D.size) (hcore : HasCoreIn O D)
    (hcar : CarriesGroupsIn O D D') : HasCoreIn O D' := by
  intro _ hs'
  obtain ⟨K₀, hK₀, hsame⟩ := hcore hs
  obtain ⟨L, hL, hp⟩ := hcar hs hs' hK₀
  refine ⟨L, hL, fun {K K'} C C' hC hC' => ?_⟩
  obtain ⟨E, hE, -⟩ := hp (cappingAround C hC) hL Subset.rfl
  obtain ⟨E', -, hE'⟩ := hp (cappingAround C' hC') hL Subset.rfl
  exact (hE.trans (hsame E E' E.subset_source E'.subset_source)).trans hE'

end FurtherTheory.SuturedGraded

end
