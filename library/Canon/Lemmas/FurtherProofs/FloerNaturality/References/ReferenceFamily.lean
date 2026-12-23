/-
Reference families for finitely many families of circles on one surface.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleData
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily

/-!
# Reference families

Finitely many families of circles on one surface, not in general position to one another, have a
common reference: a family isotopic to a given one that crosses them all and has tips in the
complement of all of them.  Every admissible multi-diagram made of some of these families stays
admissible when the reference joins it.

## Main results

* `FurtherProofs.FloerNaturality.exists_tipped_family`: families with tips.
* `FurtherProofs.FloerNaturality.exists_reference`: the reference.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {ι : Type*} [Finite ι] {c : ι → Fin D.d → Circle → D.Surface}
  {a₀ : Fin D.d → Circle → D.Surface} {K X : Set D.Surface}

/-- **Families with tips.**  A family that can be the circles of a diagram is isotopic, off a finite
set with the basepoints, to one that crosses finitely many families transversally, misses finitely
many points and has tips in the complement of a given closed set without basepoints. -/
theorem exists_tipped_family (hc : ∀ j, IsDiagramFamily D (c j)) (ha₀ : IsDiagramFamily D a₀)
    (hKf : K.Finite) (hw : range D.w ⊆ K) (hK : Disjoint K (circleSet a₀)) {C : Set D.Surface}
    (hC : IsClosed C) (hCw : Disjoint (range D.w) C) (hX : X.Finite) :
    ∃ a : Fin D.d → Circle → D.Surface, IsDiagramFamily D a ∧ IsSmoothCircleIsotopy K a₀ a ∧
      (∀ j, CurveFamily.Crosses (c j) a) ∧ Disjoint X (circleSet a) ∧ HasTips (range D.w) C a := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  -- a diagram whose lower circles are the given ones
  obtain ⟨a', -, hemb, hdis, -, hiso, hcr, -, -, -, -⟩ := MOV.exists_transverse_translate
    ha₀.isSmoothEmbedding ha₀.disjoint hKf.isClosed (fun k => (hK.mono_right
      (subset_iUnion (fun i => range (a₀ i)) k)).symm) (b := a₀)
    fun j => (ha₀.isSmoothEmbedding j).contMDiff
  have ha' : IsDiagramFamily D a' := ha₀.move hKf.isClosed hw hiso hemb hdis
  obtain ⟨a, Q, ha, haiso, hac, hXa, -, -, F, hF, hQF, htips⟩ :=
    HS.exists_tipped_lower (withCircles ha₀ ha' (crosses_swap hcr)) hKf hw hK hC hCw
      (c := fun p : ι × Fin D.d => c p.1 p.2)
      (fun p => ((hc p.1).isSmoothEmbedding p.2).contMDiff) hX
  refine ⟨a, ⟨ha.isSmoothEmbedding, ha.disjoint, ha.w_notMem, ha.component⟩, haiso,
    fun j => crosses_swap fun i k => hac i (j, k), hXa, F, hF, fun i e he => ?_⟩
  obtain ⟨m, y, hy, γ, hγ, h⟩ := htips i e he
  exact ⟨_, mem_range_self m, y, disjoint_left.1 hQF hy, γ, hγ, h⟩

/-- **Reference families** have tips in the complement of the given families. -/
theorem exists_reference (hc : ∀ j, IsDiagramFamily D (c j)) (ha₀ : IsDiagramFamily D a₀)
    (hKf : K.Finite) (hw : range D.w ⊆ K) (hK : Disjoint K (circleSet a₀)) (hX : X.Finite) :
    ∃ a : Fin D.d → Circle → D.Surface, IsDiagramFamily D a ∧ IsSmoothCircleIsotopy K a₀ a ∧
      (∀ j, CurveFamily.Crosses (c j) a) ∧ Disjoint X (circleSet a) ∧
      HasTips (range D.w) (⋃ j, circleSet (c j)) a :=
  exists_tipped_family hc ha₀ hKf hw hK (isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((hc j).isSmoothEmbedding i).isEmbedding.continuous).isClosed)
    (disjoint_iUnion_right.2 fun j => disjoint_left.2 (by
      rintro _ ⟨m, rfl⟩ h
      exact (hc j).w_notMem m h)) hX

omit [Finite ι] in
/-- The crossings of finitely many families of which some cross. -/
def crossings (c : ι → Fin D.d → Circle → D.Surface) : Set D.Surface :=
  ⋃ i, ⋃ j, ⋃ (_ : CurveFamily.Crosses (c i) (c j)), circleSet (c i) ∩ circleSet (c j)

/-- There are finitely many crossings. -/
theorem finite_crossings (hc : ∀ j, IsDiagramFamily D (c j)) : (crossings c).Finite :=
  finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun h => finite_curves_inter
    (Diag.isCurveFamily_of_isSmoothEmbedding (hc i).isSmoothEmbedding (hc i).disjoint)
    (Diag.isCurveFamily_of_isSmoothEmbedding (hc j).isSmoothEmbedding (hc j).disjoint) h

end FurtherProofs.FloerNaturality
