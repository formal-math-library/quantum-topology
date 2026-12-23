/-
Products of paths of almost complex structures.
-/
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Setting

/-!
# Products of paths of almost complex structures

A product of smooth paths of almost complex structures is smooth, and the complex structure of a
product is the product of the complex structures.  So that of a Kähler submanifold times a pair of
planes is smooth.

## Main results

* `SeidelSmith.isAlmostComplexPath_prodPath`
* `SeidelSmith.isAlmostComplexPath_complexStructurePath_suspension`
-/

open Set HeegaardFloer EmbeddedKahler
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]

/-- The range of a chart of the product. -/
theorem mem_extChartAt_target_join {x : M × B} {z : Fin (d + n) → ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).target) :
    (joinSplitting d n).fst z ∈ (chartAt (Fin d → ℂ) x.1).target ∧
      (joinSplitting d n).snd z ∈ (chartAt (Fin n → ℂ) x.2).target :=
  hz.2

/-- The complex structure of a product. -/
theorem complexStructurePath_prod : complexStructurePath (d := d + n) (M × B) =
    prodPath (complexStructurePath (d := d) M) (complexStructurePath (d := n) B) := by
  funext s p
  refine ContinuousLinearMap.ext fun v => ?_
  exact (congrArg (Complex.I • ·) ((joinEquiv d n).apply_symm_apply v).symm).trans
    (joinEquiv_smul Complex.I _).symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- A product of paths of almost complex structures is one. -/
theorem isAlmostComplexPath_prodPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J') :
    IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (prodPath J J') := by
  refine FloerAnalysis.isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs p v => ?_)
    fun x => ?_
  · obtain ⟨w, rfl⟩ := (joinEquiv d n).surjective v
    have h (w : (Fin d → ℂ) × (Fin n → ℂ)) : prodPath J J' s p (joinEquiv d n w) =
        joinEquiv d n (J s p.1 w.1, J' s p.2 w.2) :=
      congrArg (fun w : (Fin d → ℂ) × (Fin n → ℂ) =>
        joinEquiv d n (J s p.1 w.1, J' s p.2 w.2)) ((joinEquiv d n).symm_apply_apply w)
    exact (congrArg _ (h w)).trans ((h _).trans ((congrArg (joinEquiv d n)
      (Prod.ext (hJ.1 s hs p.1 w.1) (hJ'.1 s hs p.2 w.2))).trans (map_neg (joinEquiv d n) w)))
  · have h := (FloerAnalysis.contDiffOn_pathInChart hJ x.1).comp
      (contDiff_fst.prodMk ((joinSplitting d n).fst.contDiff.comp contDiff_snd)).contDiffOn
      fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).target) =>
        ⟨hq.1, (mem_extChartAt_target_join hq.2).1⟩
    have h' := (FloerAnalysis.contDiffOn_pathInChart hJ' x.2).comp
      (contDiff_fst.prodMk ((joinSplitting d n).snd.contDiff.comp contDiff_snd)).contDiffOn
      fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).target) =>
        ⟨hq.1, (mem_extChartAt_target_join hq.2).2⟩
    refine ((joinBlock d n).contDiff.comp_contDiffOn (h.prodMk h')).congr fun q hq => ?_
    rw [← FloerAnalysis.pathInChart_eq_coefficients]
    exact pathInChart_prodPath J J' q.1 (mem_extChartAt_target_join hq.2).1
      (mem_extChartAt_target_join hq.2).2

/-- The complex structure of a pair of planes is smooth. -/
theorem isAlmostComplexPath_complexStructurePath_planePair :
    IsAlmostComplexPath 𝓘(ℝ, Fin (1 + 1) → ℂ) (complexStructurePath (d := 1 + 1) PlanePair) := by
  have h : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) puncturedPlane) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  rw [complexStructurePath_prod]
  exact isAlmostComplexPath_prodPath h h

/-- The complex structure of a Kähler submanifold times a pair of planes is smooth. -/
theorem isAlmostComplexPath_complexStructurePath_suspension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (complexStructurePath (d := d + (1 + 1)) (M × PlanePair)) := by
  rw [complexStructurePath_prod]
  exact isAlmostComplexPath_prodPath (isAlmostComplexPath_complexStructurePath hι)
    isAlmostComplexPath_complexStructurePath_planePair

end SeidelSmith
