/-
Charts of bends off a dual tube, seen in the manifold of the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.ToBase

/-!
# Charts of bends seen in the manifold of the knot

A chart of the surgered manifold off the tube of the dual knot is a chart of the manifold of the
knot.  So the chart of a bend is one in both manifolds.

## Main results

* `FurtherProofs.ContactClass.exists_isBendChart_toBase`.
-/

open Set Filter Metric Topology FloerAnalysis Canon Canon.BirthModel
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {U V : Set X₀.carrier} {ψ : OpenPartialHomeomorph X₀.carrier Space}

/-- **The chart of a bend off the dual tube** is one in the manifold of the knot. -/
theorem exists_isBendChart_toBase
    (h : MOV.IsBendChart (M := (reversed X₀).toClosed) E.tube.closedTube U V ψ) :
    ∃ φ : OpenPartialHomeomorph X.carrier Space,
      MOV.IsBendChart (M := (reversed X).toClosed) ∅ (E.toBase '' U) (E.toBase '' V) φ ∧
        φ.source = E.toBase '' ψ.source ∧ ∀ z, φ.symm z = E.toBase (ψ.symm z) := by
  obtain ⟨hψ, hball, hin, hout, hT⟩ := h
  have hd : ∀ y ∈ ψ.source, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E.toBase y := fun y hy =>
    E.isLocalDiffeomorphAt_toBase
      (notMem_range_of_notMem_closedTube fun h => Set.disjoint_left.1 hT hy h)
  have hd' : ∀ y ∈ ψ.source, ContMDiffAt (𝓡 3) (𝓡 3) ∞ E.toBase.symm (E.toBase y) := fun y hy =>
    DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (by
      rw [E.toBase.symm_apply_apply]
      exact hd y hy)
  let χ : OpenPartialHomeomorph X.carrier X₀.carrier :=
    { toPartialEquiv := (E.toBase.toPartialEquivOfImageEq ψ.source (E.toBase '' ψ.source) rfl).symm
      open_source := isOpen_iff_mem_nhds.2 (by
        rintro _ ⟨y, hy, rfl⟩
        change E.toBase '' ψ.source ∈ 𝓝 (E.toBase y)
        rw [← (hd y hy).map_nhds_eq']
        exact image_mem_map (ψ.open_source.mem_nhds hy))
      open_target := ψ.open_source
      continuousOn_toFun := by
        rintro _ ⟨y, hy, rfl⟩
        exact (hd' y hy).continuousAt.continuousWithinAt
      continuousOn_invFun := fun y hy => (hd y hy).contMDiffAt.continuousAt.continuousWithinAt }
  have hsource : (χ.trans ψ).source = E.toBase '' ψ.source := by
    refine inter_eq_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    show E.toBase.symm (E.toBase y) ∈ ψ.source
    rwa [E.toBase.symm_apply_apply]
  have htarget : (χ.trans ψ).target = ψ.target := inter_eq_left.2 fun y hy => ψ.map_target hy
  have hval : ∀ y, (χ.trans ψ) (E.toBase y) = ψ y := fun y =>
    congrArg ψ (E.toBase.symm_apply_apply y)
  refine ⟨χ.trans ψ, ⟨(χ.trans ψ).mem_maximalAtlas_of_contMDiffOn ?_ ?_, htarget ▸ hball, ?_, ?_,
    disjoint_empty _⟩, hsource, fun z => rfl⟩
  · rw [hsource]
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (E.toBase.symm (E.toBase y)) := by
      rw [E.toBase.symm_apply_apply]
      exact (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hy)
    exact (h1.comp (E.toBase y) (hd' y hy)).contMDiffWithinAt
  · rw [htarget]
    exact fun q hq => (hd _ (ψ.map_target hq)).contMDiffAt.comp_contMDiffWithinAt q
      (contMDiffOn_symm_of_mem_maximalAtlas hψ q hq)
  · rw [hsource]
    rintro _ ⟨y, hy, rfl⟩
    rw [hval, E.toBase.injective.mem_set_image, E.toBase.injective.mem_set_image]
    exact hin y hy
  · rw [hsource]
    intro x hx
    obtain ⟨y, rfl⟩ := E.toBase.surjective x
    rw [E.toBase.injective.mem_set_image] at hx ⊢
    rw [E.toBase.injective.mem_set_image]
    exact hout y hx

end FurtherProofs.ContactClass

end
