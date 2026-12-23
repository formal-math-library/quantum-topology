/-
At a generic path of a diagram with analytic data every disc is regular.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Generic paths are regular

A generic path of a diagram with analytic data is nearly symmetric and cuts out the moduli space
of every class transversally.  Every disc of such a path is a section of a chart family in which
its linearised equation is Fredholm, so every disc is regular and the path is a regular path of
the pointed diagram.

## Main results

* `FloerTheory.GenericPaths.isRegularDisc_of_isTransverse`: transversality gives regular discs.
* `FloerTheory.GenericPaths.isRegular_of_mem`: a generic path is regular.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer
open FloerAnalysis

noncomputable section

namespace FloerTheory.GenericPaths

variable {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Transversally cut out discs are regular**, in every class, constant discs included. -/
theorem isRegularDisc_of_isTransverse (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    (J : A.PathsOf)
    (htr : FloerAnalysis.GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J.1)
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : TR.IsDisc A J x y u) :
    TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y J u hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ := GLUA.hasDiscCharts A p J x y u hu
  obtain ⟨r, hr, hrm, hl, hs⟩ := htr x y _ u ⟨J.2.1, hu.1, rfl, hu.2⟩
  exact isRegularDisc_of_surjOn hp hp' J.2.1 hu.1 hu.2 hsm hends h
    (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J) hξ
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A) J x y u hu Φ Ψ V W ρ R h ξ hξ).1
    hr hrm hl hs

/-- A path with transversally cut out moduli spaces is regular for the minus complex. -/
theorem isMinusRegular_of_isTransverse (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J)
    (htr : FloerAnalysis.GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J) : D.IsMinusRegular p J :=
  fun _ _ _ _ hu _ => isRegularDisc_of_isTransverse A hp hp' ⟨J, hJ⟩ htr
    (TR.mem_moduliSpace_iff_isDisc.1 hu).1

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {A : AnalyticDiagram o} (hd : 0 < A.genus + 1 - 1)

/-- **A generic path is regular**: it is a path of the data of the pointed diagram and all its
discs between generators are regular. -/
theorem isRegular_of_mem {J : A.StructurePath} (hJ : J ∈ FloerAnalysis.GenericPaths A) :
    AnalyticBridge.IsRegular A hd J :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ⟨hJ.1, isMinusRegular_of_isTransverse (AnalyticBridge.data A hd) (by norm_num)
    ENNReal.ofNat_ne_top hJ.1 hJ.2.2⟩

end FloerTheory.GenericPaths
