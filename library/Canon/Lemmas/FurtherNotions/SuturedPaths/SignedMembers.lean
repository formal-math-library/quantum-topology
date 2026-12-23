/-
The signs of the solutions of a family of paths of a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerApplications.Based.CONT.JoiningFamily
import Canon.Lemmas.FloerApplications.Based.GLUA.RegularKernel
import Canon.Lemmas.FloerApplications.Signs.EndPairs
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FurtherNotions.SuturedPaths.HatRegular

/-!
# Signed solutions of a family

Let a family of paths of the data of a based diagram be regular at the solutions of a class.  In
index one the coordinates of positive sign orient the solutions, and in index zero every solution
has the sign `1` or `-1`.  A rigid regular disc of an end path and a regular solution of index zero
follow one another: an injective half line of solutions that breaks into them runs, in the
coordinates of positive sign, in the direction of the product of their signs when the disc comes
first, and against it when it comes second.

## Main results

* `FurtherNotions.SuturedPaths.isOrientingFamily_based`: the orientation in index one.
* `FurtherNotions.SuturedPaths.memberSign_eq_one_or`: the signs in index zero.
* `FurtherNotions.SuturedPaths.isDirectedAt_disc_member`, `isDirectedAt_member_disc`: the ends.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)
open FarFloer FarFloer.Based FarFloer.Signs

noncomputable section

namespace FurtherNotions.SuturedPaths

/-- A path of the data of a based diagram is tamed for its two tori. -/
theorem isTamedPath {D : BasedDiagram} (A : Based.NearlySymmetricData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    Orientation.IsTamedPath (Based.TR.lowerTorus D) (Based.TR.upperTorus D) J := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact Orientation.isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
    D.isCurveFamily_upper
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp) hVT hJ

/-- The complex structure is a path of the data as soon as there is one. -/
theorem isPath_complexPath {D : BasedDiagram} (A : Based.NearlySymmetricData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    A.IsPath (Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d)) :=
  Orientation.scaledPath_zero (d := D.d) (X := SymmetricProductSpace D.Surface D.d) J ▸
    A.isPath_scaledPath hJ (left_mem_Icc.2 zero_le_one)

/-- **A joining family of paths of the data is a straight joining.** -/
theorem isStraightJoining {D : BasedDiagram} (A : Based.NearlySymmetricData D)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) :
    IsStraightJoining (Based.TR.lowerTorus D) (Based.TR.upperTorus D) K T where
  tamed t := isTamedPath A (hK t)
  eq_bot t ht := (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm
  eq_top t ht := (h.eq_top t ht).trans (h.eq_top T le_rfl).symm
  contDiffOn := h.contDiffOn
  straightα t _ hz := Based.TorusChart.exists_straightening_lower A (hK t) hz
  straightβ t _ hz := Based.TorusChart.exists_straightening_upper A (hK t) hz

section Members

variable {D : BasedDiagram} {A : Based.AnalyticData D}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D)}
  {F : Orientation.FramedTori (d := D.d) (Based.TR.lowerTorus D) (Based.TR.upperTorus D)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : D.Generator}
  {χ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1}
  (hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥)
  (hF : F.ExtendsLocally)
  (hS : IsStraightJoining (Based.TR.lowerTorus D) (Based.TR.upperTorus D) K T)
  (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
include hI hF hS h hK hp hp'

/-- **The positive coordinates orient the solutions of a class of index one** at which the family
is regular. -/
theorem isOrientingFamily_based
    (hreg : ∀ u ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1 χ,
      IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1 u)
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1) :
    GLUB.IsOrientingFamily (positiveCoordinates (a := a) (a' := b) o p K χ) := by
  refine isOrientingFamily_positiveCoordinates hI hF hS hp hp'
    (fun τ w hw => Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add τ)
      (fun t => hK _) hw)
    fun w => ?_
  have hw := hreg _ w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hw
  have hs := Based.Continuation.surjective_fderiv_equation_of_isRegularMember h hK hp hp' w.2 hw
    hc hξ
  have hk := (Based.Continuation.finrank_ker_of_surjective h hK hp hp' w.2 hc hξ hs hχ).2
  refine ⟨0, Φ, Ψ, V, W, ρ, R, hc, ξ, ?_, ?_⟩
  · rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]
  · have e : (fun t => K (t + 0)) = K := funext fun t => by rw [add_zero]
    rw [e]
    exact ⟨hs, by exact_mod_cast hk⟩

/-- **A regular solution of index zero has the sign `1` or `-1`.** -/
theorem memberSign_eq_one_or
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1 χ)
    (hreg : IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) a.1 b.1 u)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0) :
    memberSign (a := a) (b := b) o K χ u = 1 ∨ memberSign (a := a) (b := b) o K χ u = -1 := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hreg
  obtain ⟨hsm, hends⟩ := Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu
  exact memberSign_eq_one_or_chartMember hI hF hS hp hp' hc hu
    (isDecayingSection_rep hc hsm hends hξ) hξ
    (Based.Continuation.bijective_fderiv_equation_of_isRegularMember h hK hp hp' hu hreg
      (fun _ _ _ _ _ _ hc _ hξ hs => (Based.Continuation.finrank_ker_of_surjective h hK hp hp' hu
        hc hξ hs hμ).imp id Nat.cast_eq_zero.1) hc hξ)

end Members

section Ends

variable {D : BasedDiagram} {A : Based.AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Type*} [MetricSpace E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D)}
  {F : Orientation.FramedTori (d := D.d) (Based.TR.lowerTorus D) (Based.TR.upperTorus D)}
  {x y v : D.Generator}
  {χ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 v.1}
  {φ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1}
  {ψ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) y.1 v.1}
  {r q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {T₀ l₀ : ℝ}
  {γ : ℝ → discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 v.1 χ}

variable (hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥)
  (hF : F.ExtendsLocally)
  (hS : IsStraightJoining (Based.TR.lowerTorus D) (Based.TR.upperTorus D) K T)
  (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
  (he : Topology.IsEmbedding e)
  (hC : GLUB.IsOrientingFamily (positiveCoordinates (a := x) (a' := v) o p K χ))
  (hχ : juxtapose φ ψ = χ) (hc : ContinuousOn γ (Ioi l₀)) (hi : InjOn γ (Ioi l₀))
include hI hF hS h hK hp hp' he hC hχ hc hi

/-- **A disc of `J₀` and a solution.** -/
theorem isDirectedAt_disc_member (hJm : J₀ ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J₀ ∈ 𝒥)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0)
    (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
      x.1 y.1 φ)
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus D)
      (Based.TR.upperTorus D) x.1 y.1 φ)
    (hrO : r ∈ O) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) r)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) r x.1 y.1)
    (hregr : IsRegularDisc p J₀ (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 r)
    (hq : q ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) y.1 v.1 ψ)
    (hregq : IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) y.1 v.1 q)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve e r) (stripCurve e q) ε
      (-(T₀ + l)) 0 (stripCurve e (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates (a := x) (a' := v) o p K χ) γ
      (o.diskSign (x := x) (y := y) J₀ φ O * memberSign (a := y) (b := v) o K ψ q) l := by
  have hJ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
  obtain ⟨-, hrW, hrφ, hhol⟩ := id hr
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁, -⟩, ξ₂, hξ₂, hb₂, -⟩ :=
    Based.Continuation.exists_joinedChart_disc_member h hK hp hp' hrW hhol hsm hends hregr hq hregq
  obtain ⟨hsmq, hendsq⟩ :=
    Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hq
  exact forall_isDirectedAt_diskSign_memberSign_of_charts hI hF hS h hp hp' he
    (fun τ w hw => Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add τ)
      (fun t => hK _) hw)
    hC hj hχ hc hi hJm hs hr hO hrO hsm hends
    (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 hμ one_ne_zero hrW hrφ)
    hξ₁ hb₁
    (fun hW => Based.GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J₀, hJ⟩) hp hp'
      (hasDiscIndex A hp hp') hμ hr hregr hj.fst hW (half_lt_self hj.fst.radius_pos)
      fun a ha => mem_and_norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := a) ha)
    hq hsmq hendsq hξ₂ hb₂ (Based.Continuation.isStripCoeff_of_joining h hK hj.snd)
    (fun ξ hξ => Based.Continuation.bijective_fderiv_equation_of_isRegularMember h hK hp hp' hq
      hregq (fun _ _ _ _ _ _ hc _ hξ hs => (Based.Continuation.finrank_ker_of_surjective h hK hp
        hp' hq hc hξ hs hμ₀).imp id Nat.cast_eq_zero.1) hj.snd hξ)
    hsp hl

/-- **A solution and a disc of `J₁`.** -/
theorem isDirectedAt_member_disc (hJm : J₁ ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J₁ ∈ 𝒥)
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1)
    (hq : q ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 φ)
    (hregq : IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 q)
    (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
      y.1 v.1 ψ)
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₁ (Based.TR.lowerTorus D)
      (Based.TR.upperTorus D) y.1 v.1 ψ)
    (hrO : r ∈ O) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) r)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) r y.1 v.1)
    (hregr : IsRegularDisc p J₁ (Based.TR.lowerTorus D) (Based.TR.upperTorus D) y.1 v.1 r)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve e q) (stripCurve e r) ε
      0 (T₀ + l) (stripCurve e (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates (a := x) (a' := v) o p K χ) γ
      (-(memberSign (a := x) (b := y) o K φ q * o.diskSign (x := y) (y := v) J₁ ψ O)) l := by
  have hJ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
  obtain ⟨-, hrW, hrψ, hhol⟩ := id hr
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁, -⟩, ξ₂, hξ₂, hb₂, -⟩ :=
    Based.Continuation.exists_joinedChart_member_disc h hK hp hp' hq hregq hrW hhol hsm hends hregr
  obtain ⟨hsmq, hendsq⟩ :=
    Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hq
  exact forall_isDirectedAt_memberSign_diskSign_of_charts hI hF hS h hp hp' he
    (fun τ w hw => Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add τ)
      (fun t => hK _) hw)
    hC hj hχ hc hi hJm hs hq hsmq hendsq hξ₁ hb₁
    (Based.Continuation.isStripCoeff_of_joining h hK hj.fst)
    (fun ξ hξ => Based.Continuation.bijective_fderiv_equation_of_isRegularMember h hK hp hp' hq
      hregq (fun _ _ _ _ _ _ hc _ hξ hs => (Based.Continuation.finrank_ker_of_surjective h hK hp
        hp' hq hc hξ hs hμ₀).imp id Nat.cast_eq_zero.1) hj.fst hξ)
    hr hO hrO hsm hends
    (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      y.2 hμ one_ne_zero hrW hrψ)
    hξ₂ hb₂
    (fun hW => Based.GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J₁, hJ⟩) hp hp'
      (hasDiscIndex A hp hp') hμ hr hregr hj.snd hW (half_lt_self hj.snd.radius_pos)
      fun a ha => mem_and_norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := a) ha)
    hsp hl

end Ends

end FurtherNotions.SuturedPaths
