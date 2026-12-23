/-
Cores for the groups of outer generators pass along moves.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.OuterSelection

/-!
# Cores pass along moves

Carrying outer groups composes.  When the large cappings of a diagram have partners among the
cappings of a diagram with a core around any compact set, it has a core as well: a capping whose
open piece holds a compact set is a capping around this set.

## Main results

* `FarFloer.Sutured.CarriesOuterGroups.trans`: composition.
* `FarFloer.Sutured.HasOuterCore.of_carries`: the core.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured
open FarFloer.Based (cappedDiagram)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {D D' D'' : BalancedDiagram γ}

/-- A capping whose open piece holds a set seen as one around this set. -/
@[reducible] def cappingAround {K L : Set D.Surface} (C : D.Capping K) (h : L ⊆ C.map.source) :
    D.Capping L where
  Closed := C.Closed
  map := C.map
  isCapOff :=
    { subset_source := union_subset h (subset_union_right.trans C.isCapOff.subset_source)
      isCompact_closure := C.isCapOff.isCompact_closure
      mdifferentiableOn := C.isCapOff.mdifferentiableOn
      mdifferentiableOn_symm := C.isCapOff.mdifferentiableOn_symm
      isConnected_compl := C.isCapOff.isConnected_compl
      interior_compl_nonempty := C.isCapOff.interior_compl_nonempty }
  base := C.base
  base_notMem := C.base_notMem

/-- Carrying outer groups composes through a diagram with circles. -/
theorem CarriesOuterGroups.trans [Nonempty D'.Surface] (h' : 0 < D'.size)
    (h₁ : CarriesOuterGroups S D D') (h₂ : CarriesOuterGroups S D' D'') :
    CarriesOuterGroups S D D'' := by
  intro _ _ hs hs'' K hK
  obtain ⟨L, hL, hp₁⟩ := h₁ hs h' hK
  obtain ⟨L₂, hL₂, hp₂⟩ := h₂ h' hs'' hL
  refine ⟨L₂, hL₂, fun {L'} C'' hL' hsub => ?_⟩
  obtain ⟨C', hC', hC''⟩ := hp₂ C'' hL' hsub
  obtain ⟨C, hC, hback⟩ := hp₁ C' hL Subset.rfl
  exact ⟨C, hC'.trans hC, hback.trans hC''⟩

/-- **The core passes** to a diagram whose large cappings have partners among the cappings of
a diagram with a core. -/
theorem HasOuterCore.of_carries [Nonempty D.Surface] (hs : 0 < D.size)
    (hcore : HasOuterCore S D) (hcar : CarriesOuterGroups S D D') : HasOuterCore S D' := by
  intro _ hs'
  obtain ⟨K₀, hK₀, hsame⟩ := hcore hs
  obtain ⟨L, hL, hp⟩ := hcar hs hs' hK₀
  refine ⟨L, hL, fun {K K'} C C' hC hC' => ?_⟩
  obtain ⟨E, hE, -⟩ := hp (cappingAround C hC) hL Subset.rfl
  obtain ⟨E', -, hE'⟩ := hp (cappingAround C' hC') hL Subset.rfl
  exact (hE.trans (hsame E E' E.subset_source E'.subset_source)).trans hE'

end FarFloer.Sutured

end
