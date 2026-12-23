import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TopCycle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingMinusDiscs
import Canon.Lemmas.FloerAnalysis.SURG.WindingAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.WindingSelection
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaDifferential
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.Proofs.TranslateCounts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.WindingLargeMap

/-!
# The counts of the minus map of a large surgery

Let the periodic domains of the diagram of the surgery and of that of the knot vanish.  At regular
paths and a regular family with bounded charts the selected classes of a winding triple satisfy
`HasMinusCounts` for the levels of the cores: the distinguished point has greatest degree and is a
cycle of the hat complex where the path counts as in a nice diagram, so it is a cycle of the minus
complex.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.minus_theta_cycle`: the cycle.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.hasMinusCounts_of_regular`: the
  counts. -/

noncomputable section

open Set Metric HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Surgery.WindingFrame

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} (Δ : MultiAnalyticData (F.tripleW a b))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJ01 : Δ.IsRegularPath p 0 1 (by decide) (J 0 1))
  (hJ12 : Δ.IsRegularPath p 1 2 (by decide) (J 1 2))
  (hJ02 : Δ.IsRegularPath p 0 2 (by decide) (J 0 2))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ (F.tripleW a b).curve 0)
    (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2)
    Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ (F.tripleW a b).curve 0)
    (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2)
    Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T p)
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hK : Δ.IsRegularFamily p J 0 1 2 K)
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) ∞
    (Fin (F.tripleW a b).d → ℂ)
    fun q : SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d =>
      TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) q)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d → W}
  (he : ∀ i j, i ≠ j → IsStripTarget (E := Fin (F.tripleW a b).d → ℂ)
    (torus (range ∘ (F.tripleW a b).curve j)) (torus (range ∘ (F.tripleW a b).curve i)) e)
  (hcharts : (F.tripleW a b).HasBoundedCharts 0 1 2 G e (J 0 1) (J 1 2) (J 0 2) K 1)
  (hnullY : ∀ f : S → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower)
    (Manifold3.circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
      ∀ q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.winding a b), f q = 0)
  (hnullK : ∀ f : S → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower)
    (Manifold3.circleSet F.core) (range fun _ : Fin 1 => F.wPoint) f →
      ∀ q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet F.core, f q = 0)
  {t : ℤ}
  {Hb H : Fin d → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  (hθ : CodeCells.CountsPolygons
    (F.thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num)) (J 1 2))

include hθ in
/-- **The distinguished point is a cycle of the minus complex.** -/
theorem minus_theta_cycle :
    minusDifferential (range ∘ F.winding a b) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) (J 1 2)
      (Finsupp.single ⟨F.theta a b, F.theta_mem a b⟩ 1) = 0 := by
  set D := F.thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num)
  have : Finite ↥(torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core)) := D.finite_generator
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  have : Subsingleton (Fin D.k) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨M, hM⟩ := F.exists_grading_thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num)
  refine MinusTriangle.minusDifferential_eq_zero_of_top (M := M) (fun x y φ μ nw hμ hn => ?_)
    (F.grading_le_theta a b _ _ hM) ?_
  · simpa [maslovDifference] using (hM x y φ μ (nw 0) hμ (hn 0)).symm
  · have h := (F.hatDifferential_theta a b (t := -(1 / 4)) (by norm_num) (by norm_num)
      (CodeCells.indexOneDomainsArePolygons (F.isNiceDiagram_winding_core a b _ _)) hθ).2
    exact (LinearMap.congr_fun
      (Grid.hatDifferential_eq_one (D := D) (J := J 1 2) ⟨0, one_pos⟩) _).symm.trans h

include Δ hp hp' hJ01 hJ12 hJ02 hfred hindex hK he hcharts hnullY hnullK hW hθ in
/-- **The counts of the minus map** of the classes of level `t`: selected classes with one
difference of multiplicities agree on the index less twice the multiplicity at `w`. -/
theorem hasMinusCounts_of_regular :
    F.HasMinusCounts a b (F.coreGrading Hb) t (J 0 1) (J 1 2) (J 0 2) K
      ⟨F.theta a b, F.theta_mem a b⟩ :=
  have : Subsingleton (Fin (F.tripleW a b).k) := inferInstanceAs (Subsingleton (Fin 1))
  F.isTranslateTriple.hasCounts_of_regular (fun _ => rfl) ⟨0, one_pos⟩ Δ hp hp' hJ01 hJ12 hJ02
    hfred hindex hK G he hcharts hnullY hnullK hW (level_theta_eq hW)
    (finite_minus_discs Δ hp hp' hJ01.path hJ12.path hJ02.path hJ01.isMinusRegular
      hJ12.isMinusRegular hJ02.isMinusRegular hnullY hnullK).2.1 (minus_theta_cycle hθ) t

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame
