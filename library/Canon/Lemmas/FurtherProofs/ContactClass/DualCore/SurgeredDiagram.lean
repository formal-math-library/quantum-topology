/-
The surgered manifold with its diagram, seen in the manifold of the knot.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.DualTube
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.System

/-!
# The two diagrams of a turned two-handle triple in one manifold

The surgered manifold is identified with that of the knot off the cores.  The identification
carries the common surface and the two pieces of one splitting to those of the other.

## Main results

* `FurtherProofs.ContactClass.DualCore.toBase_diagram`: for a given identification.
* `FurtherProofs.ContactClass.DualCore.exists_dualTube`
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- A point is in the upper body when it is off the lower one or on the surface. -/
theorem mem_upperBody_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (y : M) :
    y ∈ D.upperBody ↔ y ∉ D.lowerBody ∨ y ∈ range D.inclusion := by
  have h1 := D.isDiagram.complexStructure.range_eq
  have h2 : y ∈ D.lowerBody ∪ D.upperBody :=
    D.isDiagram.complexStructure.isHeegaardSplitting.union_eq_univ ▸ mem_univ y
  rw [h1, mem_inter_iff]
  rw [mem_union] at h2
  tauto

/-- The identification off the cores carries the common surface and the two pieces of one splitting
to those of the other. -/
theorem toBase_diagram (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {E : DualTube X X₀ T}
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)) :
    (∀ x, E.toBase (D₀.inclusion x) = surfaceMap σ x) ∧
      (∀ y, y ∈ D₀.lowerBody ↔ E.toBase y ∈ D.lowerBody) ∧
      ∀ y, y ∈ D₀.upperBody ↔ E.toBase y ∈ D.upperBody := by
  obtain ⟨⟨-, -, hsurf, -, hlow, -⟩, htube, -⟩ := σ.surfaceEquiv.2
  have hout : Injective W.bordism.outEnd := fun _ _ h' =>
    congrArg Prod.snd (W.bordism.injective_outCollar h')
  have hoff : ∀ x ∈ D.lowerBody, W.bordism.outEnd (E.toBase.symm x) = c (x, 1) := fun x hx => by
    rw [hE _ (by rw [Equiv.apply_symm_apply]; exact fun h' => (htube h').2 hx),
      Equiv.apply_symm_apply]
  have h1 : ∀ x, E.toBase (D₀.inclusion x) = surfaceMap σ x := fun x => by
    have hx : surfaceMap σ x ∈ D.lowerBody :=
      (D.isDiagram.complexStructure.range_eq.subset ⟨_, rfl⟩).1
    rw [← Equiv.eq_symm_apply]
    exact hout ((hsurf x).trans (hoff _ hx).symm)
  have h2 : ∀ y, y ∈ D₀.lowerBody ↔ E.toBase y ∈ D.lowerBody := fun y => by
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hlow.subset ⟨y, hy, rfl⟩
      rwa [← hout ((hoff x hx).trans hxy), Equiv.apply_symm_apply]
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hlow.superset ⟨_, hy, rfl⟩
      have h3 := hoff _ hy
      rw [Equiv.symm_apply_apply] at h3
      rwa [← hout (hxy.trans h3.symm)]
  refine ⟨h1, h2, fun y => ?_⟩
  rw [mem_upperBody_iff, mem_upperBody_iff, h2]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (h1 x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨σ.surfaceEquiv.1.symm x, E.toBase.injective ?_⟩
    rw [h1, ← hx, surfaceMap, comp_apply, Homeomorph.apply_symm_apply]

/-- The surgered manifold with its diagram, identified with that of the knot off the cores. -/
theorem exists_dualTube (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    ∃ E : DualTube X X₀ T, (∀ x, E.toBase (D₀.inclusion x) = surfaceMap σ x) ∧
      (∀ y, y ∈ D₀.lowerBody ↔ E.toBase y ∈ D.lowerBody) ∧
      ∀ y, y ∈ D₀.upperBody ↔ E.toBase y ∈ D.upperBody :=
  let ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle h
  ⟨E, toBase_diagram σ hE⟩

end FurtherProofs.ContactClass.DualCore

end
