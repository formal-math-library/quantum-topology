/-
One regular orbit at the complex structure for every polygon of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CountAtProduct
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ModelRegular
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Embedded
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Variation

/-!
# One regular orbit for each polygon

At the complex structure of the symmetric product the classes with the domain of a polygon with
`2 * n` corners have together one orbit of discs, and all its discs are regular.  Basepoints may lie
in the polygon.

## Main results

* `FurtherProofs.TautFoliation.ncard_eq_one_and_isRegularDisc_of_isPolygonDomain`.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric HeegaardFloer SymmetricProductSpace
open FloerAnalysis FloerAnalysis.NICE FloerAnalysis.Cells
open scoped Manifold ContDiff ENNReal

/-- **The model of a polygon domain.** -/
theorem exists_polygonModel_of_isPolygonDomain {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [PreconnectedSpace S] [Nonempty S] {d n : ℕ} (P : CurvePair S d)
    {x y : SymmetricProductSpace S d} {f : S → ℤ} (hn : 0 < n)
    (h : IsPolygonDomain (P.circles false) (P.circles true) n x y f)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) :
    ∃ M : PolygonModel n (P.circles false) (P.circles true) x y,
      (∀ q ∈ P.off, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ P.off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  obtain ⟨C, e, he, hp, hm, hne⟩ := P.exists_polygonDisc_of_isEmptyPolygon h
  obtain ⟨φ, hφ⟩ := h.1
  have hC : P.IsPolygonDisc f C.param :=
    { he with
      continuousOn := C.continuous_param.continuousOn
      injOn := C.injOn
      image_closedBall := hp.image_closedBall.trans he.image_closedBall
      image_sphere := hp.image_sphere.trans he.image_sphere }
  obtain ⟨M, rfl⟩ := exists_polygonModel hC hn hm hxT hyT (P.hasDefect_of_isDomain hφ) hne
  exact ⟨M, fun q hq => hC.eq_one_of_mem_image_ball hq, fun q hq => hC.eq_zero_of_notMem_image hq⟩

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **One regular orbit for each polygon.** -/
theorem ncard_eq_one_and_isRegularDisc_of_isPolygonDomain (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p) {x y : D.Generator} {f : D.Surface → ℤ} {n : ℕ} (hn : 0 < n)
    (h : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) n x.1 y.1 f) :
    (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 ∧
    ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ,
        TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
  set J₀ : A.PathsOf := ⟨_, A.isPath_complexStructurePath⟩
  obtain ⟨M, h₁, h₀⟩ := exists_polygonModel_of_isPolygonDomain (cellPair D) hn h x.2 y.2
  obtain ⟨u, hW, hu, -, hone, g, hg, hpts⟩ := M.exists_singleton
    (isClosed_circles (cellPair D) false) (isClosed_circles (cellPair D) true)
    (pairwise_disjoint_circles (cellPair D) false)
    (pairwise_disjoint_circles (cellPair D) true) (cellPair D).dense_off h₁ h₀
  obtain ⟨hsm, hends⟩ := holomorphicDisk_isSmooth_and_decays_proved D A J₀.1 J₀.2 x y
    (Quot.mk _ ⟨u, hW⟩) u ⟨J₀.2.1, hW, rfl, hu⟩
  obtain ⟨W, hvar⟩ := M.exists_isVariationFamily D.isCurveFamily_lower D.isCurveFamily_upper hg hpts
    hsm hends
  exact ncard_eq_one_and_isRegularDisc A hp hp' hindex hone hvar

end FurtherProofs.TautFoliation
