/-
Transversally cut out joinings have regular members.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerTheory.Naturality.ContinuationTransverse
import Canon.Lemmas.FloerTheory.StripFrames.FrameIndependence
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCharts
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex

/-!
# Transverse joinings have regular members

When the strips of a joining of paths of the data are cut out transversally on decaying sections,
the linearised equation in a chart family along a strip has closed range containing the decaying
right-hand sides, so every solution of the joining is a regular member.  This is the converse of
`FloerTheory.ContinuationEdge.isTransverseStripFamily`.

## Main results

* `FloerTheory.ContinuationEdge.isRegularMember_of_isTransverseStripFamily`: the regularity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ContinuationEdge

open FloerAnalysis.Orientation (stripRealisation)
open FloerAnalysis.Continuation (IsPathJoining IsStraightJoining IsRegularMember discs)

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- **Transverse joinings have regular members**: every solution of a transversally cut out
straight joining of paths of the data is a regular member. -/
theorem isRegularMember_of_isTransverseStripFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hS : IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K T)
    (htr : IsTransverseStripFamily (fun s t => K t s) (TR.lowerTorus D) (TR.upperTorus D))
    (x y : D.Generator) {φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ) :
    IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  obtain ⟨hsm, hends⟩ := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := Continuation.exists_sectionChart_disc (A := A) (p := p) h hK hu
  have hf := Continuation.isDecayingSection_rep hc hsm hends hξ
  have hab := Continuation.isStripCoeff_of_joining h hK hc
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ,
    Continuation.equation_eq_zero_of_isSectionOf h hc hu hξ, ?_⟩
  have hr := FarFloer.Signs.isMemberRep_chartMember (τ := 0) hS hc hu hf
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
  refine GenericPaths.surjective_of_targetEmb_mem_range hp' hfred.isClosed_range fun g => ?_
  obtain ⟨-, hall⟩ := StripFrames.isTransverseStripFamily_iff_forall.1 htr x.1 x.2 y.1 y.2 φ u hu
  obtain ⟨η, hη, hηg⟩ := hall _ hr.isOver (fun q hq => by
    rw [hr.map_eq q hq, Transverse.diskExtension_stripPoint, add_zero])
    (by simpa using hr.linearization) g.2
  refine ⟨(stripRealisation hp hp').emb ⟨η, hη⟩, (hR.comm ⟨η, hη⟩).trans ?_⟩
  rw [Orientation.familyOperator_eq_fieldOperator] at hηg
  exact congrArg (stripRealisation hp hp').tgt (Subtype.ext hηg)

end FloerTheory.ContinuationEdge

end
