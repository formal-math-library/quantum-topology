/-
Transversality of a single strip of a family over the strip.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.StripJoining
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerTheory.StripFrames.FrameIndependence
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCharts
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FurtherProofs.LightFloer.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FurtherProofs.LightFloer.FloerApplications.Signs.MemberSign
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.CONT.Continuation.MemberJoining

/-!
# One transversally cut out strip

Transversality of a family over the strip is asked of each of its strips, so it can be asked of the
strips between some of the intersection points only.  It depends on the family over the strip
`[0, 1] × ℝ` alone, and a transversally cut out solution of a joining of paths of the data is a
regular member of the joining.

## Main definition

* `FurtherTheory.FloerNaturality.IsTransverseStrip K φ u`: one strip is cut out transversally.

## Main results

* `FurtherTheory.FloerNaturality.IsTransverseStrip.congr`: only the family over the strip matters.
* `FurtherTheory.FloerNaturality.IsTransverseStrip.isRegularMember`: regularity.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {K K' : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The strip `u` in the class `φ` is *cut out transversally* by the family `K` over the strip: the
linearised equation at `u` is onto. -/
def IsTransverseStrip (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ x y)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ r : StripRep d X, r.IsOver φ ∧
    (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) ∧
      IsFamilyLinearization r K ∧ SurjOn (familyOperator r K) (stripSections d) (stripTargets d)

/-- Transversality of a strip does not depend on the values of the family elsewhere. -/
theorem IsTransverseStrip.congr (H : IsTransverseStrip K φ u)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = K' s t) : IsTransverseStrip K' φ u := by
  obtain ⟨r, hr, hm, hl, hs⟩ := H
  have hop : familyOperator r K = familyOperator r K' := by
    funext ξ p
    simp only [familyOperator, StripRep.operator]
    split_ifs with hp
    · rw [h _ hp.1]
    · rfl
  refine ⟨r, hr, hm, fun ξ hξ p hp => ?_, hop ▸ hs⟩
  have hp1 := Ioo_subset_Icc_self hp.1
  have := hl ξ hξ p hp
  rw [hop, h _ hp1] at this
  simpa only [pathInChart, h _ hp1] using this

section Member

open FloerAnalysis.Orientation (stripRealisation)
open FloerAnalysis.Continuation (IsPathJoining IsStraightJoining' IsRegularMember discs)

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- A joining of paths of the data is straight. -/
theorem isStraightJoining_of_isPathJoining (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) :
    IsStraightJoining' (TR.lowerTorus D) (TR.upperTorus D) K T where
  tamed t := by
    obtain ⟨J, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
    exact Orientation.isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
      D.isCurveFamily_upper D.contMDiff_lower D.contMDiff_upper hVT (hK t)
  eq_bot t ht := (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm
  eq_top t ht := (h.eq_top t ht).trans (h.eq_top T le_rfl).symm
  contDiffOn := h.contDiffOn
  straightα t _ hz := TorusChart.exists_straightening_lower A.toNearlySymmetricData (hK t) hz
  straightβ t _ hz := TorusChart.exists_straightening_upper A.toNearlySymmetricData (hK t) hz

/-- **Transversally cut out solutions are regular**, for a joining of paths of the data. -/
theorem IsTransverseStrip.isRegularMember (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) {x y : D.Generator}
    {φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ)
    (htr : IsTransverseStrip (fun s t => K t s) φ u) :
    IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  have hS := isStraightJoining_of_isPathJoining A h hK
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  obtain ⟨hsm, hends⟩ := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ :=
    Continuation.exists_sectionChart_disc (A := A) (p := p) h hK hu
  have hf := Continuation.isDecayingSection_rep hc hsm hends hξ
  have hab := Continuation.isStripCoeff_of_joining h hK hc
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ,
    Continuation.equation_eq_zero_of_isSectionOf h hc hu hξ, ?_⟩
  have hr := FarFloer.Signs.isMemberRep_chartMember' (τ := 0) hS hc hu hf
    (by rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  simp only [add_zero] at hr
  have hder := (((TR.contDiffOn_stripMap hp hp' hab).contDiffAt
    ((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
      (show ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ TR.stripDomain univ ρ from
        ⟨mem_univ _, hξ.1⟩))).differentiableAt (by simp)).hasFDerivAt.comp ξ
    (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) ξ)
  have hfred := (Continuation.isFredholm_index_equation h hK hp hp' hu hc hξ).1
  rw [← hder.fderiv]
  show Function.Surjective (fderiv ℝ (Continuation.equation Φ K) ξ)
  rw [hS.fderiv_eq hp hp' hc hu.2.choose hf fun q hq => hξ.2 q hq] at hfred ⊢
  have hR := hS.toIsTamedJoining.realises hp hp' hF hr.isOver
  refine FloerTheory.GenericPaths.surjective_of_targetEmb_mem_range hp' hfred.isClosed_range
    fun g => ?_
  obtain ⟨r, hover, hmap, hlin, hsurj⟩ := htr
  obtain ⟨η, hη, hηg⟩ := FloerTheory.StripFrames.surjOn_familyOperator_of_surjOn hover hr.isOver
    (fun q hq => (hr.map_eq q hq).trans (by
      rw [hmap q hq, Transverse.diskExtension_stripPoint, add_zero]))
    hu.1 hlin (by simpa using hr.linearization) hsurj g.2
  refine ⟨(stripRealisation hp hp').emb ⟨η, hη⟩, (hR.comm ⟨η, hη⟩).trans ?_⟩
  rw [Orientation.familyOperator_eq_fieldOperator] at hηg
  exact congrArg (stripRealisation hp hp').tgt (Subtype.ext hηg)

end Member

end FurtherTheory.FloerNaturality

end
