/-
The triple diagram of a change of circles and its data for holomorphic triangles.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticTriple
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# The triple diagram of triangle data

Triangle data on a diagram with analytic data and at least one circle of each kind give a triple
diagram, the families numbered `lower`, `upper`, `third`, and data for its holomorphic polygons
with the same marked points, open set and metric.

## Main definitions

* `FloerTheory.TriangleEdges.triple`, `FloerTheory.TriangleEdges.tripleData`: the diagram and its data.

## Main results

* `FloerTheory.TriangleEdges.basepoint_notMem_third`: the basepoint is off the third family.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FloerTheory.TriangleEdges

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- The basepoint is off the third family. -/
theorem basepoint_notMem_third (τ : TripleData D) :
    D.basepoint ∉ ⋃ i, range (τ.third i) := by
  obtain ⟨p, hp⟩ := (dense_compl_iUnion_range
    (Diag.isCurveFamily_of_isSmoothEmbedding τ.third_isSmoothEmbedding τ.third_disjoint)).nonempty
  exact connectedComponentIn_subset _ _ (τ.third_component p hp)

/-- The triple diagram `(lower, upper, third)` of triangle data. -/
abbrev triple (τ : TripleData D) (hd : 0 < D.genus + 1 - 1) : MultiDiagram 3 :=
  AnalyticBridge.tripleOf hd τ.third_isSmoothEmbedding τ.third_disjoint τ.transverse_lower
    τ.transverse_upper τ.no_triple_point (basepoint_notMem_third τ) τ.third_component

/-- The data of the triple diagram: those of the triangle data. -/
def tripleData (τ : TripleData D) (hd : 0 < D.genus + 1 - 1) :
    MultiAnalyticData (triple τ hd) where
  marked := τ.marked
  nearDiagonal := τ.nearDiagonal
  metric := τ.metric
  exists_isNearlySymmetric := by
    obtain ⟨J, ⟨⟨hfin, hlu, hV⟩, hpath⟩, ⟨⟨-, hut, hV'⟩, -⟩, -⟩ := τ.exists_isNearlySymmetric
    obtain ⟨h₁, h₂, h₃, hVlu, h₅⟩ := hV
    have hcirc : ∀ i : Fin 3,
        Disjoint τ.marked (⋃ k, range ((triple τ hd).curve i k)) := by
      simp only [iUnion_union_distrib, disjoint_union_right] at hlu hut
      intro i
      fin_cases i <;> [exact hlu.1; exact hlu.2; exact hut.2]
    have htori : ∀ i : Fin 3,
        Disjoint τ.nearDiagonal (torus (range ∘ (triple τ hd).curve i)) := by
      have hVut := hV'.2.2.2.1
      rw [disjoint_union_right] at hVlu hVut
      intro i
      fin_cases i <;> [exact hVlu.1; exact hVlu.2; exact hVut.2]
    refine ⟨J, fun i j => ⟨⟨hfin, ?_, h₁, h₂, h₃, ?_, h₅⟩, hpath⟩⟩
    · simp only [iUnion_union_distrib, disjoint_union_right]
      exact ⟨hcirc i, hcirc j⟩
    · exact disjoint_union_right.2 ⟨htori i, htori j⟩
  meetsEveryRegion := by
    show ∀ p ∉ ⋃ i, ⋃ c, range (![D.lower, D.upper, τ.third] i c), ∃ q ∈ τ.marked,
      q ∈ connectedComponentIn (⋃ i, ⋃ c, range (![D.lower, D.upper, τ.third] i c))ᶜ p
    rw [AnalyticBridge.iUnion_three]
    exact τ.meetsEveryRegion
  w_mem _ := τ.basepoint_mem
  disjoint_closure := by
    have h := τ.disjoint_closure
    rw [disjoint_union_right, disjoint_union_right] at h
    intro i
    fin_cases i <;> [exact h.1.1; exact h.1.2; exact h.2]

end FloerTheory.TriangleEdges

end
