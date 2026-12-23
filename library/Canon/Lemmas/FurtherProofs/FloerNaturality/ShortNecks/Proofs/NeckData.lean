/-
Analytic data of a short neck with uniform metrics.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric.Basic
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.NeckMetric

/-!
# The data of a short neck

The sewn surface of a short neck has a metric whose area constant does not depend on the size of the
neck.  With the standard open set of the model it gives analytic data.

## Main results

* `FurtherProofs.FloerNaturality.exists_isNeckMetric`: the metric.
* `FurtherProofs.FloerNaturality.exists_modelData_metric`: data of the model with a given metric.
* `FurtherProofs.FloerNaturality.exists_isNeckData`: the data.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend
open scoped Manifold ContDiff NNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} (N : NeckPlace D) (A : AnalyticData D)

/-- The coordinate of the torus on the inner side of a neck is determined by its properties. -/
theorem eqOn_innerChart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {c c₀ : BoundaryCoordinates X 1} {l : ℝ} (hc : IsShrunkCoordinate c c₀ l)
    {e e' : AngleTorus → ModelSurface c} (he : EqOn e (newMap c) (newMap c).source)
    (he' : EqOn e' (newMap c) (newMap c).source)
    (h : ∀ ζ : ℂ, l < ‖ζ‖ → ‖ζ‖ < 1 →
      e (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) = oldMap c ((c₀.coord 0).symm ζ))
    (h' : ∀ ζ : ℂ, l < ‖ζ‖ → ‖ζ‖ < 1 →
      e' (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) = oldMap c ((c₀.coord 0).symm ζ)) :
    EqOn e e' {y | l / 4 < ‖centredLift y‖} := fun y hy => by
  have hl := hc.pos
  by_cases hn : y ∈ (newMap c).source
  · rw [he hn, he' hn]
  have hy4 : 4 * ‖centredLift y‖ ≤ 1 / 4 := by
    rw [newMap_source c hc.target, mem_compl_iff, not_not, mem_torusDisc_iff (by norm_num)] at hn
    exact hn
  have h0 : 0 < ‖centredLift y‖ := (by linarith : (0 : ℝ) < l / 4).trans hy
  have hb0 : ((l / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hζ : ((l / 4 : ℝ) : ℂ) / (((l / 4 : ℝ) : ℂ) / centredLift y) = centredLift y :=
    div_div_cancel₀ hb0
  have hn : ‖((l / 4 : ℝ) : ℂ) / centredLift y‖ = l / 4 / ‖centredLift y‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : l < ‖((l / 4 : ℝ) : ℂ) / centredLift y‖ := by
    rw [hn, lt_div_iff₀ h0]; nlinarith
  have h2 : ‖((l / 4 : ℝ) : ℂ) / centredLift y‖ < 1 := by
    rw [hn, div_lt_one h0]; exact hy
  have key := (h _ h1 h2).trans (h' _ h1 h2).symm
  rwa [hζ, centredProj_centredLift] at key

/-- **The metric of a short neck.**  All data with this metric are data of a short neck. -/
theorem exists_isNeckMetric : ∃ K : ℝ≥0, ∀ (l : ℝ) (c : BoundaryCoordinates D.Surface 1)
    (hc : IsShrunkCoordinate c N.coord l), 64 * l ≤ 1 →
      ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
          fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p,
        IsInvariantI g ∧ ∀ A' : AnalyticData (N.model hc), A'.metric = g →
          IsNeckData N hc A K A' := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨J₀, ⟨-, -, -, -, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨K, hK⟩ := exists_neckMetric N.target hg (gT := AngleTorus.flatMetric)
    AngleTorus.flatMetric_mul_I (κ := 1) fun y v => by
      rw [NNReal.coe_one, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      exact (AngleTorus.flatForm_apply v v).ge
  refine ⟨K, fun l c hc hl => ?_⟩
  obtain ⟨e, hes, het, he, he', hen, hed⟩ := hc.exists_innerChart (by linarith [hc.pos])
  obtain ⟨g, hg', hold, -, hle, harea⟩ := hK l c hc hl e hes het he he' hed
  refine ⟨g, hg', ?_⟩
  rintro A' rfl
  refine ⟨harea, hold, fun f hfs hfn hfd y hy v => ?_⟩
  have heq : EqOn f e {y | l / 4 < ‖centredLift y‖} := eqOn_innerChart hc hfn hen hfd hed
  have hev : f =ᶠ[𝓝 y] e := heq.eventuallyEq_of_mem (hfs ▸ f.open_source.mem_nhds hy)
  have key : ∀ p q : ModelSurface c, p = q → ∀ w w' : ℂ, w = w' →
      A'.metric.inner p w w = A'.metric.inner q w' w' := by
    rintro p _ rfl w _ rfl
    rfl
  exact (hle y (hes ▸ hfs ▸ hy) v).trans_eq (congrArg ((K : ℝ) * ·) (key _ _ hev.self_of_nhds.symm
    _ _ (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hev.mfderiv_eq.symm)))

variable {N A} in
/-- **Data of the model with a given metric**: every Hermitian metric belongs to analytic data with
the standard marked points and the standard open set. -/
theorem exists_modelData_metric {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (hA : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∈ (c.coord 0).source) →
      x ∈ A.nearDiagonal)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p} (hg : IsInvariantI g) :
    ∃ A' : AnalyticData (modelDiagram D c hc hdis), A'.marked = modelMarked c A.marked ∧
      A'.nearDiagonal = neckNearDiagonal c A.nearDiagonal ∧ A'.metric = g := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (ModelSurface c) := compactSpace_modelSurface c hc
  obtain ⟨J, ⟨-, -, -, -, -, -, hgA⟩, hJ⟩ := A.exists_isNearlySymmetric
  obtain ⟨χ, hχ, hχI, hχ0, -⟩ := exists_torusCutoff
  obtain ⟨g₁, hg₁, hgf⟩ := exists_hermitianMetric_agreeing (oldPiece c) (contMDiffOn_oldPiece c).1
    (contMDiffOn_oldPiece c).2 A.metric hgA (isCompact_wideCore hc) (wideCore_subset c)
  obtain ⟨-, ⟨h1, h2, h3, h4, h5, h6, -⟩, hmeet, hcl⟩ :=
    isNearlySymmetric_neckBasePath D c hc hdis A hA hχ hχI hχ0 hg₁ hgf hJ
  exact ⟨{ marked := modelMarked c A.marked
           nearDiagonal := neckNearDiagonal c A.nearDiagonal
           metric := g
           isData := ⟨h1, h2, h3, h4, h5, h6, hg⟩
           meetsEveryRegion := hmeet
           disjoint_closure := hcl
           w_mem := fun m => Or.inr ⟨D.w m, ⟨A.w_mem m, (notMem_coord_source D c hdis).2.2 m⟩,
             rfl⟩ }, rfl, rfl, rfl⟩

/-- **The data of a short neck**, when the tuples with a point in the disc are in the open set of
the data. -/
theorem exists_isNeckData (hA : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (N.coord.coord 0).source) → x ∈ A.nearDiagonal) :
    ∃ K : ℝ≥0, ∀ (l : ℝ) (c : BoundaryCoordinates D.Surface 1)
      (hc : IsShrunkCoordinate c N.coord l), 64 * l ≤ 1 → ∃ A' : AnalyticData (N.model hc),
        A'.marked = modelMarked c A.marked ∧ A'.nearDiagonal = neckNearDiagonal c A.nearDiagonal ∧
          IsNeckData N hc A K A' := by
  obtain ⟨K, hK⟩ := exists_isNeckMetric N A
  refine ⟨K, fun l c hc hl => ?_⟩
  obtain ⟨g, hg, h⟩ := hK l c hc hl
  obtain ⟨A', hm, hd, rfl⟩ := exists_modelData_metric hc.target
    (disjoint_source_of_shrunk hc N.disjoint)
    (fun x ⟨a, ha, hac⟩ => hA x ⟨a, ha, ((hc.mem_source a).1 hac).1⟩) hg
  exact ⟨A', hm, hd, h A' rfl⟩

end FurtherProofs.FloerNaturality
