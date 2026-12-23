/-
The top generator of a system of circles and a small translate of it.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusRelation
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideQuadrupleModels
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.ISO.Assembly
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramPlaced
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar
import Canon.Lemmas.FloerAnalysis.Stab.ModelData
import Canon.Lemmas.FloerAnalysis.Stab.ModelGradings
import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.BDC.BandPairTorsion
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.SphereHomology
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.BDC.FloerInputs
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.HAT.RealisationOne
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Canon.Topology.FiberBundle.Classical

/-!
# A system of circles and a small translate

In bands round the circles of a diagram the graphs of two small waves form an admissible pair.
One function gives its relative degrees, it has its largest value at one generator only, and at
some regular path the hat differential vanishes.

## Main results

* `FurtherTheory.FloerNaturality.exists_bands`: bands round the circles.
* `FurtherTheory.FloerNaturality.exists_top_of_waves`: the top generator of two waves.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {c : Fin D.d → Circle → D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {v v' : ℝ × ℝ}

/-- The circles of a diagram are the cores of bands off the basepoints. -/
theorem exists_bands (hc : IsDiagramFamily D c) :
    ∃ G, IsBandFamily (range D.w) G ∧ ∀ i, range (bandCurve G 0 i) = range (c i) := by
  have hK : ∀ i, Disjoint (range (c i)) (range D.w) := fun i => disjoint_right.2 <| by
    rintro _ ⟨j, rfl⟩ hj
    exact hc.w_notMem j (mem_iUnion.2 ⟨i, hj⟩)
  have hsys := isCircleSystem_comp_exp hc.isSmoothEmbedding hc.disjoint hK
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := exists_isBand hsys.contMDiff hsys.periodic
    hsys.velocity_ne_zero hsys.injective hsys.disjoint (finite_range D.w).isClosed fun i =>
      disjoint_left.2 fun x ⟨t, ht⟩ hx => hsys.notMem i t (ht.symm ▸ hx)
  have hB : IsBandFamily (range D.w) G := ⟨hG, hGd, hGK⟩
  refine ⟨G, hB, fun i => ?_⟩
  rw [hB.range_bandCurve_zero]
  simp only [hG0, comp_apply]
  exact Circle.exp_surjective.range_comp (c i)

/-- The graph of a small wave in bands round the circles of a diagram. -/
theorem isDiagramFamily_bandCurve (hG : IsBandFamily (range D.w) G) (hv : |v.1| + |v.2| < 1)
    (hc : IsDiagramFamily D c) (h0 : ∀ i, range (bandCurve G 0 i) = range (c i)) :
    IsDiagramFamily D (bandCurve G v) := by
  have hs := hG.isCircleSystem_waveGraph hv
  have h0s := hG.isCircleSystem_waveGraph (v := 0) (by simp)
  refine (hc.of_range_eq h0s.isSmoothEmbedding_circleDescent h0).move (finite_range D.w).isClosed
    subset_rfl (hG.isSmoothCircleIsotopy_bandCurve (by simp) hv) hs.isSmoothEmbedding_circleDescent
    fun i j hij => ?_
  simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
  exact hs.disjoint hij

/-- **The top generator of two waves.**  Two different small waves form an admissible pair in which
one function gives the relative degrees, with its largest value at the top generator alone, and the
hat differential vanishes at some regular path. -/
theorem exists_top_of_waves (hk : D.k = 1) (hG : IsBandFamily (range D.w) G)
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hb : IsDiagramFamily D (bandCurve G v)) (hb' : IsDiagramFamily D (bandCurve G v'))
    (hx : CurveFamily.Crosses (bandCurve G v) (bandCurve G v')) :
    (withCircles hb hb' hx).IsAdmissible ∧
      ∃ (gr : (withCircles hb hb' hx).Generator → ℤ) (θ : (withCircles hb hb' hx).Generator),
        θ.1 = SymmetricProductSpace.mk (topPoint G v v') ∧
        (∀ x y m, (withCircles hb hb' hx).HasDegreeDifference x y m ↔ m = gr x - gr y) ∧
        (∀ y, y ≠ θ → gr y < gr θ) ∧
        ∀ A : AnalyticData (withCircles hb hb' hx), ∃ J, IsPlusRegular A J ∧
          (withCircles hb hb' hx).hatDifferential J = 0 := by
  obtain ⟨G', hG', htop⟩ := exists_isBandPair_wave (D := withCircles hb hb' hx) hG hv hv' hne
    (fun _ => rfl) fun _ => rfl
  obtain ⟨R, hR⟩ := hG'.exists_pairRealisation
  have := (withCircles hb hb' hx).finite_generator
  let _ := Fintype.ofFinite (withCircles hb hb' hx).Generator
  obtain ⟨gr, hgr, -⟩ := BDC.hasDegreeDifference_iff_of_isBandPair' hG' hk
  refine ⟨INV.isAdmissible_of_pairRealisation' R, gr, R.generator fun _ => true,
    congrArg SymmetricProductSpace.mk (funext fun i => (hR (i, true)).1.trans (htop i)), hgr,
    fun y hy => ?_, fun A => ?_⟩
  · obtain ⟨y, rfl⟩ := R.bijective_generator.surjective y
    have h := BDC.eq_sum_choiceDiff_of_hasDegreeDifference' R hk
      ((hgr (R.generator fun _ => true) (R.generator y) _).2 rfl)
    have hnn : ∀ i, 0 ≤ choiceDiff (fun _ => true) y i := fun i => by
      cases hy : y i <;> simp [choiceDiff, hy]
    obtain ⟨i, hi⟩ : ∃ i, y i = false := by
      by_contra hall
      push Not at hall
      exact hy (congrArg R.generator (funext fun i => by simpa using hall i))
    have : 0 < ∑ i, choiceDiff (fun _ => true) y i :=
      Finset.sum_pos' (fun i _ => hnn i) ⟨i, Finset.mem_univ i, by simp [choiceDiff, hi]⟩
    omega
  · obtain ⟨J, hJ, hJc⟩ := INV.exists_and A.toNearlySymmetricData
      (holdsForGenericPath_isPlusRegular A) (BDC.countsPolygons_of_nice' _ A R.isNiceDiagram)
    exact ⟨J, hJ, hG'.hatDifferential_eq_zero
      (CodeCells.indexOneDomainsArePolygons' R.isNiceDiagram) hJc⟩

end FurtherTheory.FloerNaturality

end
