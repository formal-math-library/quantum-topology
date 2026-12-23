/-
The sign of a regular disc of index one on a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.PairPieces
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberPiece
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FurtherNotions.SuturedPaths.SignedMembers

/-!
# Signs of regular discs of index one

A regular disc of index one has a kernel of dimension one, spanned by its velocity, so its
linearisation has a framing that is positive on the velocity.  Hence every coherent system of
orientations gives its orbit the sign `1` or `-1` (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Definition 3.11).

## Main results

* `FurtherNotions.SuturedPaths.diskSign_eq_one_or`: the sign is `1` or `-1`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis FloerAnalysis.Continuation FarFloer FarFloer.Based

noncomputable section

namespace FurtherNotions.SuturedPaths

variable {D : BasedDiagram}

/-- The constant family of a path of the data is a straight joining. -/
theorem isStraightJoining_const (A : NearlySymmetricData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (S : ℝ) :
    IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) (fun _ => J) S :=
  ⟨(isTamedPath A hJ).isTamedJoining S,
    fun _ _ hz => TorusChart.exists_straightening_lower A hJ hz,
    fun _ _ hz => TorusChart.exists_straightening_upper A hJ hz⟩

/-- **A regular disc of index one has a sign**: every coherent system over a set holding the paths
of the data gives its orbit `1` or `-1`. -/
theorem diskSign_eq_one_or (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {x y : D.Generator}
    {φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
      FloerAnalysis.TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
      x.1 y.1 φ) :
    o.diskSign (x := x) (y := y) J φ O = 1 ∨ o.diskSign (x := x) (y := y) J φ O = -1 := by
  obtain ⟨r, hr, hOr⟩ := id hO
  obtain ⟨hJc, hrW, hrφ, hhol⟩ := id hr
  have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hr
  obtain ⟨hsm, hends⟩ := hasSmoothDiscs A x y ⟨J, hJ⟩ r hd.1
  have hne := FloerAnalysis.GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses x.2 hμ one_ne_zero hrW hrφ
  -- a chart family with the disc well inside
  obtain ⟨e, he, hye, hy0, heflat⟩ := GLUA.exists_generatorChart A.toNearlySymmetricData hJ y
  obtain ⟨T, hT, hTinj, hT₀, hT₁⟩ := FloerAnalysis.GLUA.exists_rotation D.d
  obtain ⟨hy, hx⟩ := FloerAnalysis.GLUA.stripForm_limits hrW
  obtain ⟨G, U, R, hG, -⟩ := GLUA.exists_discCoordinates_diagram A ⟨J, hJ⟩ x y
    (FloerAnalysis.TR.contMDiffOn_stripForm_of_smooth hsm) (StripDisc.stripForm_mem_of_zero hrW)
    (StripDisc.stripForm_mem_of_one hrW) hy hx he ⟨hye, hy0⟩ heflat hT hTinj hT₀ hT₁
  obtain ⟨ρ, hρ, h⟩ := hG.exists_sectionChart (p := p) hrW hsm hends x.2 y.2
    (GLUA.isFlattened_upperTorus A.toNearlySymmetricData hJ)
    (GLUA.isFlattened_lowerTorus A.toNearlySymmetricData hJ)
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨δ, hδ, h⟩ := h (R₀ + 1) (lt_add_one R₀)
  obtain ⟨Φ, Ψ, W, hc, -, ξ, hξ, hb⟩ := h δ ⟨hδ, le_rfl⟩
  have hnear := fun q hq => mem_and_norm_le_of_isSectionOf hc hξ hb (q := q) hq
  obtain ⟨Kj, hW⟩ := FloerAnalysis.GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ)
    hp hp' (CR.realSubspace D.d) (CR.realSubspace D.d)
  obtain ⟨N, em, Tg⟩ := A.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    Tg.isClosedEmbedding.isEmbedding.comapMetricSpace em
  have hreg' := GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J, hJ⟩) hp hp'
    (hasDiscIndex A hp hp') hμ hr (hreg r hr) hc hW (half_lt_self hρ) hnear
  obtain ⟨P, Φc, hP⟩ := FloerAnalysis.GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) hp hp' hc
    (half_pos hρ) (half_lt_self hρ) hJc hrW hhol hsm hends hne hnear hreg'
  have hco := isFamilyCoefficients_of_isClampedChart hc (half_lt_self hρ) hP.isClamped
  have hsec : FloerAnalysis.TR.IsSectionOf Φ ρ P.sol r :=
    (Orientation.eq_of_rep_eqOn fun q hq => (hP.rep_sol hq).trans (hξ.eq_inverse hc hq).2 :
      P.sol = ξ) ▸ hξ
  obtain ⟨hsur, hker⟩ := hreg' P.coeff hP.isClamped P.sol P.inBall (by
    filter_upwards [hW.coeFn_jets P.sol, CR.rep_ae_eq P.sol,
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z h₁ h₂ hz
    exact h₁.1.trans (h₂.trans (hP.rep_sol hz)))
  rw [← Signs.fderiv_equation_sol P hco] at hsur hker
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  have hI := h𝒥 _ (isPath_complexPath A.toNearlySymmetricData hJ)
  have hL := isStraightJoining_const A.toNearlySymmetricData hJ 0
  have hne' : ∃ z, r z ≠ (x : SymmetricProductSpace D.Surface D.d) := by
    obtain ⟨z, z', hz⟩ := hne
    by_contra! hne'
    exact hz (by rw [hne' z, hne' z'])
  obtain ⟨p₀, hp₀, ℓ, -, -, -, hbij, e⟩ := Signs.exists_diskSign_eq_familySign (o := o) (a := x)
    (b := y) hI hF hp hp' hL (h𝒥 J hJ) (fun c hc => h𝒥 _ (A.isPath_scaledPath hJ hc)) hc
    (half_lt_self hρ) hr hsm hends hne' hO
    (hOr ▸ ⟨0, by simp, fun z z' h => congrArg r (Subtype.ext (by simpa using h.symm))⟩) P hco
    hsec hsur hker
  rw [e]
  exact Orientation.familySign_eq_one_or hI hF hL.toIsTamedJoining
    (hrφ ▸ hL.isOver hc (isDecayingSection_rep hc hsm hends hsec) hrW hsec.2)
    (hL.isFraming_memberRep_eval hp hp' hF hc hrW (isDecayingSection_rep hc hsm hends hsec) hsec.2
      ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩ hbij)

end FurtherNotions.SuturedPaths
