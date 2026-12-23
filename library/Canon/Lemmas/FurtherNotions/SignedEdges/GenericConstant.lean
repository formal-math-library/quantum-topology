/-
The family that stays at a generic path.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.ContinuationTests.ConstantFamily
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Transversality

/-!
# The family that stays at a generic path
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherNotions.SignedEdges

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {J : D.StructurePath}

/-- The discs of all paths are smooth up to the boundary with exponential ends. -/
theorem hasSmoothDiscs {D : PointedDiagram} (A : AnalyticData D) : TR.HasSmoothDiscs A :=
  fun _ _ J _ hv => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A J.2 hv.1 hv.2

/-- The discs of a generic path are regular. -/
theorem isRegularDisc_of_mem_genericPaths [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < D.genus + 1 - 1)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) {x y : (pointed D hd).Generator}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : TR.IsDisc (data D hd) ⟨J, hJ.1⟩ x y u) :
    TR.IsRegularDisc 3 J (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd))
      x.1 y.1 u := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let P : (data D hd).PathsOf := ⟨J, hJ.1⟩
  have hs := hasSmoothDiscs (data D hd)
  obtain ⟨hsm, hends⟩ := hs x y P u hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ :=
    GLUA.exists_sectionChart_diagram (data D hd) 3 P x y hu.1 hsm hends
  obtain ⟨r, hr, hrm, hl, hsurj⟩ := hJ.2.2 x y _ u ⟨hJ.1.1, hu.1, rfl, hu.2⟩
  exact FloerTheory.GenericPaths.isRegularDisc_of_surjOn hp hp' hJ.1.1 hu.1 hu.2 hsm hends h
    (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) P) hξ
    (TR.hasDiscIndex_of_smooth hp hp' hs P x y u hu Φ Ψ V W ρ R h ξ hξ).1 hr hrm hl hsurj

/-- At a generic path the discs in the classes of index zero are constant. -/
theorem constantInIndexZero_of_mem_genericPaths (hJ : J ∈ FloerAnalysis.GenericPaths D) :
    FloerTheory.ContinuationTests.ConstantInIndexZero D J := by
  rcases Nat.eq_zero_or_pos D.genus with h0 | hg
  · intro x y φ _ u _ c c'
    have hd : D.genus + 1 - 1 = 0 := by omega
    have : Subsingleton D.SymProduct := ⟨fun p q => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective p
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective q
      exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)⟩
    exact Subsingleton.elim _ _
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < D.genus + 1 - 1 := by omega
  intro x y φ hμ u hu c c'
  by_contra hne
  obtain ⟨μ, hμ', h0, -⟩ := TR.moduli_of_regular (by norm_num) ENNReal.ofNat_ne_top
    (TR.hasDiscIndex_of_smooth (by norm_num) ENNReal.ofNat_ne_top
      (hasSmoothDiscs (data D hd))) (hasSmoothDiscs (data D hd)) (J := ⟨J, hJ.1⟩)
    (fun x y u hu _ => isRegularDisc_of_mem_genericPaths hd hJ hu) x y φ
  exact (h0 ((hμ' 0).1 hμ).ge).le ⟨hu, c, c', hne⟩

/-- The family that stays at a generic path is regular. -/
theorem isRegularStripFamily_const (hJ : J ∈ FloerAnalysis.GenericPaths D) :
    IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) fun r _ => J r := by
  refine ⟨GenericPaths.isTransverseStripFamily_const_iff.2 hJ.2.2, fun x hx y hy φ hφ =>
    Set.Subsingleton.finite fun u hu v hv => ?_⟩
  have key : ∀ w ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (fun r _ => J r)
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y φ, ∀ c, w c = x := by
    rintro w ⟨hK, hW, hwφ, hsm, heq⟩ c
    exact (constantInIndexZero_of_mem_genericPaths hJ ⟨x, hx⟩ ⟨y, hy⟩ φ hφ w
      ⟨hJ.1.1, hW, hwφ, hsm, heq⟩ c StripPath.bottomPoint).trans (hW.1 StripPath.bottomPoint rfl)
  exact ContinuousMap.ext fun c => (key u hu c).trans (key v hv c).symm

end FurtherNotions.SignedEdges

end
