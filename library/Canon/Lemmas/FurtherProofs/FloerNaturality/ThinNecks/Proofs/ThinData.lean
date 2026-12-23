/-
Data of a stabilised diagram with a thin pair of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.ThinNeck
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.NeckTriplesExist

/-!
# Data with a thin pair of circles

The region between two thin circles of the torus needs marked points.  The standard open set of a
neck, with the tuples with a point near one of them, and any invariant metric are analytic data.

## Main results

* `FurtherProofs.FloerNaturality.MultiPlace.exists_thinData`: the data.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : MultiDiagram 3} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1} {l : ℝ}
  (hc : IsShrunkCoordinate c N.coord l) (T : MarkedCircles)

/-- **Data with marked points between thin circles**, for any invariant metric. -/
theorem MultiPlace.exists_thinData {Δ : MultiAnalyticData D}
    (hΔ : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (N.coord.coord 0).source) → x ∈ Δ.nearDiagonal)
    {a : ℝ} (ha : 0 < a) (haT : a ≤ 2 * T.radius)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p} (hg : IsInvariantI g) :
    ∃ A' : AnalyticData (N.thinModel hc T), A'.nearDiagonal =
      neckNearDiagonal c Δ.nearDiagonal ∪ markedTuples c T.mark a (D.d + 1) ∧ A'.metric = g := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (ModelSurface c) := compactSpace_modelSurface c hc.target
  have hdis := disjoint_source_of_shrunk hc N.disjoint
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨g₁, hg₁, hgf⟩ := exists_hermitianMetric_agreeing (oldPiece c) (contMDiffOn_oldPiece c).1
    (contMDiffOn_oldPiece c).2 Δ.metric (hJ₀ 0 1).1.2.2.2.2.2.2 (isCompact_wideCore hc.target)
    (wideCore_subset c)
  have key := fun i j => by
    obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6, -⟩, -⟩, hcl⟩ := isNearlySymmetric_modelBase Δ hc.target hdis
      T.isTorusSystem (fun x ⟨b, hb, hbc⟩ => hΔ x ⟨b, hb, ((hc.mem_source b).1 hbc).1⟩)
      (χ := fun _ => 0) contMDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => rfl) hg₁ hgf
      (hJ₀ 0 1).2 i j
    exact isData_union_markedTuples (T := T) (i := i) (j := j) ha haT hc.target hdis
      ⟨h1, h2, h3, h4, h5, h6, hg⟩ hcl
  let Δ' : MultiAnalyticData (N.model hc T.isTorusSystem) :=
    ⟨_, _, g, ⟨_, fun i j => ⟨(key i j).1,
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I (key i j).1.2.2.2.1 g⟩⟩, fun p hp =>
        exists_mark_mem_model_component hc.target hdis T.isTorusSystem
          (fun e he => (T.exists_mem_component e he).imp_right fun ⟨i, hi⟩ =>
            ⟨_, mem_range_self i, hi⟩) Δ.meetsEveryRegion hp, fun m => Or.inl (Or.inr
      ⟨D.w m, ⟨Δ.w_mem m, (curve_notMem_coord_source hdis).2 m⟩, rfl⟩),
      fun i => (key i i).2.mono_right subset_union_left⟩
  exact ⟨Δ'.pairData 0 1 (by decide), rfl, rfl⟩

end FurtherProofs.FloerNaturality

end
