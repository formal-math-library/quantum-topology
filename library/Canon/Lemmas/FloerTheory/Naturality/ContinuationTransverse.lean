/-
Regular members of a joining are cut out transversally on decaying sections.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantMember
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Transversality of joining families

A member of a joining is regular when, in a chart family, the linearised equation is onto `L^p`
from the sections of class `W^{1,p}`.  The representative of its section realises that operator on
exponentially decaying sections, so it maps them onto the decaying right-hand sides.  Hence a
joining of paths of the data of a diagram with regular members has transversally cut out moduli
spaces.

## Main results

* `FloerTheory.ContinuationEdge.surjOn_familyOperator`: a surjective realised operator is onto on
  decaying sections.
* `FloerTheory.ContinuationEdge.isTransverseStripFamily`: joinings with regular members are
  transverse.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ContinuationEdge

open FloerAnalysis.Orientation (stripRealisation fieldOperator)
open FloerAnalysis.Continuation (IsStraightJoining IsRegularMember discs)

section Operator

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {T : ℝ} {F : Orientation.FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Where the operator of a tamed joining along a representative is onto `L^p`, it maps the
decaying sections onto the decaying right-hand sides. -/
theorem surjOn_familyOperator (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (hK : Orientation.IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
    (hsurj : Function.Surjective (TR.linOperator (Orientation.familyLead r K) r.potential :
      TR.StripSections d p →L[ℝ] MeasureTheory.Lp (Fin d → ℂ) p Orientation.stripVolume)) :
    SurjOn (familyOperator r fun s t => K t s) (stripSections d) (stripTargets d) := by
  intro g hg
  obtain ⟨w, hw⟩ := hsurj ((stripRealisation hp hp').tgt ⟨g, hg⟩)
  have hR := hK.realises hp hp' hF hr
  obtain ⟨u, rfl⟩ := hR.regular w ⟨g, hg⟩ hw
  refine ⟨u.1, u.2, ?_⟩
  rw [Orientation.familyOperator_eq_fieldOperator]
  exact congrArg Subtype.val ((stripRealisation hp hp').tgt_injective ((hR.comm u).symm.trans hw))

end Operator

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- **Joinings with regular members are transverse**: at every solution of a straight joining of
paths of the data, whose non-constant solutions are regular, the linearised equation is onto. -/
theorem isTransverseStripFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : Continuation.IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hS : IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K T)
    (hreg : ∀ (a b : D.Generator) (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1),
      ∀ u ∈ discs K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 φ, (∃ z z', u z ≠ u z') →
        IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u) :
    IsTransverseStripFamily (fun s t => K t s) (TR.lowerTorus D) (TR.upperTorus D) := by
  intro x hx y hy φ u hu
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  have hmem : IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x y u :=
    Continuation.isRegularMember_of_nonconstant (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (Continuation.isRegularMember_const A.toNearlySymmetricData hp hp' h hK ⟨x, hx⟩) hu (hreg ⟨x, hx⟩ ⟨y, hy⟩ φ u hu)
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hzero⟩ := hmem
  obtain ⟨hsm, hends⟩ := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) A h hK hu
  have hf := Continuation.isDecayingSection_rep hc hsm hends hξ
  have hsurj := Continuation.surjective_fderiv_equation_of_isRegularMember (x := ⟨x, hx⟩)
    (y := ⟨y, hy⟩) h hK hp hp' hu ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hzero⟩ hc hξ
  rw [hS.fderiv_eq hp hp' hc hu.2.choose hf fun q hq => hξ.2 q hq] at hsurj
  have hr := FarFloer.Signs.isMemberRep_chartMember (τ := 0) hS hc hu hf
    (by rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  simp only [add_zero] at hr
  refine ⟨Continuation.memberRep Φ K (CR.rep ξ), hr.isOver, fun q hq => ?_,
    by simpa using hr.linearization, surjOn_familyOperator hp hp' hF hS.toIsTamedJoining hr.isOver hsurj⟩
  rw [hr.map_eq q hq, Transverse.diskExtension_stripPoint, add_zero]

end FloerTheory.ContinuationEdge

end
