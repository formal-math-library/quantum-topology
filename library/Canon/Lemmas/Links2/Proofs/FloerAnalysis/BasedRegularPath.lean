/-
Lemmas on regular paths of almost complex structures for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.ConstantMember
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberCharts
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.GenericPaths
import Canon.Lemmas.FloerTheory.Naturality.ContinuationRegular

/-!
# Regular paths of almost complex structures, for based diagrams

The proofs treat diagrams on closed surfaces whose circles need not be `genus + k - 1` in number. A
path of almost complex structures has regular discs there when the linearised equation in a chart
along each of its non-constant holomorphic discs is onto `L^p`. Officially its moduli spaces are cut
out transversally when, read as a family over the strip that does not depend on the second
coordinate, the linearised equation at each of its holomorphic strips is onto, between sections that
decay exponentially.

## Main results

* `Published2.Links.FloerAnalysis.Based.forall_isRegularDisc_iff`: the two agree for the paths of
  the data of a based diagram.
* `Published2.Links.FloerAnalysis.Based.hasRegularDiscs_iff`: the same for a pair of families of a
  multi-diagram.
* `Published2.Links.FloerAnalysis.Based.isRegularPath_iff`: a path is regular exactly when it and
  its reversal, with the tori in the other order, are cut out transversally.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (stripRealisation)
open FloerAnalysis.Continuation (IsPathJoining IsStraightJoining IsRegularMember discs memberRep
  isDecayingSection_rep)
open FarFloer.Based (BasedDiagram AnalyticData)
open FarFloer.Based.TR (lowerTorus upperTorus IsDisc)

namespace Published2.Links.FloerAnalysis.Based

section Diagram

variable {D : BasedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- A straight joining of paths of the data of a based diagram whose non-constant holomorphic strips
are regular officially has transversally cut out moduli spaces. -/
theorem isTransverseStripFamily_of_isRegularMember (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hS : IsStraightJoining (lowerTorus D) (upperTorus D) K T)
    (hreg : ∀ (a b : D.Generator) (φ : WhitneyClass (lowerTorus D) (upperTorus D) a.1 b.1),
      ∀ u ∈ discs K (lowerTorus D) (upperTorus D) a.1 b.1 φ, (∃ z z', u z ≠ u z') →
        IsRegularMember p K (lowerTorus D) (upperTorus D) a.1 b.1 u) :
    IsTransverseStripFamily (fun s t => K t s) (lowerTorus D) (upperTorus D) := by
  intro x hx y hy φ u hu
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  have hmem : IsRegularMember p K (lowerTorus D) (upperTorus D) x y u :=
    FarFloer.Based.Continuation.isRegularMember_of_nonconstant (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (FarFloer.Based.Continuation.isRegularMember_const A.toNearlySymmetricData hp hp' h hK
        ⟨x, hx⟩) hu (hreg ⟨x, hx⟩ ⟨y, hy⟩ φ u hu)
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hzero⟩ := hmem
  obtain ⟨hsm, hends⟩ := FarFloer.Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) A h hK hu
  have hf := isDecayingSection_rep hc hsm hends hξ
  have hsurj := FarFloer.Based.Continuation.surjective_fderiv_equation_of_isRegularMember
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h hK hp hp' hu ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hzero⟩ hc hξ
  rw [hS.fderiv_eq hp hp' hc hu.2.choose hf fun q hq => hξ.2 q hq] at hsurj
  have hr := FarFloer.Signs.isMemberRep_chartMember (τ := 0) hS hc hu hf
    (by rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  simp only [add_zero] at hr
  refine ⟨memberRep Φ K (CR.rep ξ), hr.isOver, fun q hq => ?_, by simpa using hr.linearization,
    FloerTheory.ContinuationEdge.surjOn_familyOperator hp hp' hF hS.toIsTamedJoining hr.isOver hsurj⟩
  rw [hr.map_eq q hq, Transverse.diskExtension_stripPoint, add_zero]

/-- The holomorphic strips of a straight joining of paths of the data of a based diagram are regular
when its moduli spaces are officially cut out transversally. -/
theorem isRegularMember_of_isTransverseStripFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hS : IsStraightJoining (lowerTorus D) (upperTorus D) K T)
    (htr : IsTransverseStripFamily (fun s t => K t s) (lowerTorus D) (upperTorus D))
    (x y : D.Generator) {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ) :
    IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u := by
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  obtain ⟨hsm, hends⟩ :=
    FarFloer.Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ :=
    FarFloer.Based.Continuation.exists_sectionChart_disc (A := A) (p := p) h hK hu
  have hf := isDecayingSection_rep hc hsm hends hξ
  have hab := FarFloer.Based.Continuation.isStripCoeff_of_joining h hK hc
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ,
    FloerAnalysis.Continuation.equation_eq_zero_of_isSectionOf h hc hu hξ, ?_⟩
  have hr := FarFloer.Signs.isMemberRep_chartMember (τ := 0) hS hc hu hf
    (by rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  simp only [add_zero] at hr
  have hder := (((FloerAnalysis.TR.contDiffOn_stripMap hp hp' hab).contDiffAt
    ((FloerAnalysis.TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
      (show ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ FloerAnalysis.TR.stripDomain univ ρ from
        ⟨mem_univ _, hξ.1⟩))).differentiableAt (by simp)).hasFDerivAt.comp ξ
    (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) ξ)
  have hfred := (FarFloer.Based.Continuation.isFredholm_index_equation h hK hp hp' hu hc hξ).1
  rw [← hder.fderiv]
  show Function.Surjective (fderiv ℝ (FloerAnalysis.Continuation.equation Φ K) ξ)
  rw [hS.fderiv_eq hp hp' hc hu.2.choose hf fun q hq => hξ.2 q hq] at hfred ⊢
  have hR := hS.toIsTamedJoining.realises hp hp' hF hr.isOver
  refine FloerTheory.GenericPaths.surjective_of_targetEmb_mem_range hp' hfred.isClosed_range
    fun g => ?_
  obtain ⟨-, hall⟩ :=
    FloerTheory.StripFrames.isTransverseStripFamily_iff_forall.1 htr x.1 x.2 y.1 y.2 φ u hu
  obtain ⟨η, hη, hηg⟩ := hall _ hr.isOver (fun q hq => by
    rw [hr.map_eq q hq, Transverse.diskExtension_stripPoint, add_zero])
    (by simpa using hr.linearization) g.2
  refine ⟨(stripRealisation hp hp').emb ⟨η, hη⟩, (hR.comm ⟨η, hη⟩).trans ?_⟩
  rw [Orientation.familyOperator_eq_fieldOperator] at hηg
  exact congrArg (stripRealisation hp hp').tgt (Subtype.ext hηg)

/-- Let `J` be a path of the analytic data of a based diagram. Its non-constant discs are regular in
the sense of the proofs exactly when `J`, as a family over the strip, officially has transversally
cut out moduli spaces. -/
theorem forall_isRegularDisc_iff (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    (∀ x y u, IsDisc A ⟨J, hJ⟩ x y u → (∃ z z', u z ≠ u z') →
      FloerAnalysis.TR.IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 y.1 u) ↔
      IsTransverseStripFamily (fun s _ => J s) (lowerTorus D) (upperTorus D) := by
  have hjoin : IsPathJoining (fun _ : ℝ => J) J J 0 :=
    ⟨fun _ => hJ.1, fun _ _ => rfl, fun _ _ => rfl, fun x₀ =>
      (PathCoefficients.contDiffOn_coefficients hJ.1.2 x₀).comp contDiff_snd.contDiffOn
        fun _ hb => hb.2⟩
  have hS := FarFloer.Based.isStraightJoining_const A.toNearlySymmetricData hJ 0
  constructor
  · intro h
    refine isTransverseStripFamily_of_isRegularMember A hp hp' hjoin (fun _ => hJ) hS ?_
    rintro x y φ u ⟨-, hw, -, hol⟩ hne
    exact h x y u ⟨hw, hol⟩ hne
  · rintro h x y u ⟨hw, hol⟩ -
    exact isRegularMember_of_isTransverseStripFamily A hp hp' hjoin (fun _ => hJ) hS h x y
      (φ := Quot.mk _ ⟨u, hw⟩) ⟨hjoin.isAlmostComplexFamily, hw, rfl, hol⟩

end Diagram

variable {N : ℕ} {D : FarFloer.Based.MultiDiagram N} (Δ : FarFloer.Based.MultiAnalyticData D)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {i j : Fin N} (hij : i ≠ j)
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- A path of the pair `(i, j)` has regular discs in the sense of the proofs exactly when it
officially has transversally cut out moduli spaces. -/
theorem hasRegularDiscs_iff (hp : 2 < p) (hp' : p ≠ ⊤) (hP : (Δ.pairData i j hij).IsPath P) :
    Δ.HasRegularDiscs p i j hij P ↔
      IsTransverseStripFamily (fun s _ => P s) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) :=
  ⟨fun h => (forall_isRegularDisc_iff _ hp hp' hP).1 (h hP),
    fun h _ => (forall_isRegularDisc_iff _ hp hp' hP).2 h⟩

/-- A path of the pair `(i, j)` is regular in the sense of the proofs exactly when it is a path of
nearly symmetric structures and both it and its reversal officially have transversally cut out
moduli spaces. -/
theorem isRegularPath_iff (hp : 2 < p) (hp' : p ≠ ⊤) :
    Δ.IsRegularPath p i j hij P ↔
      (Δ.pairData i j hij).IsPath P ∧
        IsTransverseStripFamily (fun s _ => P s) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) ∧
        IsTransverseStripFamily (fun s _ => Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) P s)
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) := by
  have hrev : (Δ.pairData i j hij).IsPath P →
      (Δ.pairData j i hij.symm).IsPath (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) P) := by
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact fun h => ⟨Duality.isAlmostComplexPath_reversePath _ h.1, fun s hs => h.2.1 _ (hmem s hs),
      fun s hs => h.2.2 _ (hmem s hs)⟩
  exact ⟨fun h => ⟨h.path, (hasRegularDiscs_iff Δ hij hp hp' h.path).1 h.regular,
      (hasRegularDiscs_iff Δ hij.symm hp hp' (hrev h.path)).1 h.regular_reverse⟩,
    fun h => ⟨h.1, (hasRegularDiscs_iff Δ hij hp hp' h.1).2 h.2.1,
      (hasRegularDiscs_iff Δ hij.symm hp hp' (hrev h.1)).2 h.2.2⟩⟩

end Published2.Links.FloerAnalysis.Based
