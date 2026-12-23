/-
The sign of a regular disc of index one, from the regularity of discs as hypotheses.
-/
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.TR.Transversality

/-!
# Signs of regular discs

A coherent system of orientations gives the orbit of a regular disc of index one the sign one or
minus one.  The smoothness of discs and the index of their linearisations are hypotheses here, so
that examples, which know them for their diagrams, can use the statement.

## Main results

* `FurtherTheory.OrientationSystems.diskSign_eq_one_or`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR FarFloer.Signs

noncomputable section

namespace FurtherTheory.OrientationSystems

variable {D : PointedDiagram}

/-- **A regular disc of index one has a sign**: every coherent system over a set holding the paths
of the data gives its orbit one or minus one. -/
theorem diskSign_eq_one_or (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hsmooth : HasSmoothDiscs A) (hindex : HasDiscIndex A p)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {x y : D.Generator}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ,
      IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 y.1 u)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ) :
    o.diskSign (x := x) (y := y) J φ O = 1 ∨ o.diskSign (x := x) (y := y) J φ O = -1 := by
  obtain ⟨r, hr, hOr⟩ := id hO
  obtain ⟨hJc, hrW, hrφ, hhol⟩ := id hr
  have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hr
  obtain ⟨hsm, hends⟩ := hsmooth x y ⟨J, hJ⟩ r hd.1
  have hne := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 hμ one_ne_zero hrW hrφ
  -- a chart family with the disc well inside
  obtain ⟨e, he, hye, hy0, heflat⟩ := GLUA.exists_generatorChart A.toNearlySymmetricData hJ y
  obtain ⟨T, hT, hTinj, hT₀, hT₁⟩ := GLUA.exists_rotation D.d
  obtain ⟨hy, hx⟩ := GLUA.stripForm_limits hrW
  obtain ⟨G, U, R, hG, -⟩ := GLUA.exists_discCoordinates_diagram A ⟨J, hJ⟩ x y
    (contMDiffOn_stripForm_of_smooth hsm) (StripDisc.stripForm_mem_of_zero hrW)
    (StripDisc.stripForm_mem_of_one hrW) hy hx he ⟨hye, hy0⟩ heflat hT hTinj hT₀ hT₁
  obtain ⟨ρ, hρ, h⟩ := hG.exists_sectionChart (p := p) hrW hsm hends x.2 y.2
    (GLUA.isFlattened_upperTorus A.toNearlySymmetricData hJ)
    (GLUA.isFlattened_lowerTorus A.toNearlySymmetricData hJ)
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨δ, hδ, h⟩ := h (R₀ + 1) (lt_add_one R₀)
  obtain ⟨Φ, Ψ, W, hc, -, ξ, hξ, hb⟩ := h δ ⟨hδ, le_rfl⟩
  have hnear := fun q hq => mem_and_norm_le_of_isSectionOf hc hξ hb (q := q) hq
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  obtain ⟨N, em, Tg⟩ := A.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    Tg.isClosedEmbedding.isEmbedding.comapMetricSpace em
  have hreg' := GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J, hJ⟩) hp hp'
    hindex hμ hr (hreg r hr) hc hW (half_lt_self hρ) hnear
  obtain ⟨P, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) hp hp' hc
    (half_pos hρ) (half_lt_self hρ) hJc hrW hhol hsm hends hne hnear hreg'
  have hco := isFamilyCoefficients_of_isClampedChart hc (half_lt_self hρ) hP.isClamped
  have hsec : IsSectionOf Φ ρ P.sol r :=
    (Orientation.eq_of_rep_eqOn fun q hq => (hP.rep_sol hq).trans (hξ.eq_inverse hc hq).2 :
      P.sol = ξ) ▸ hξ
  obtain ⟨hsur, hker⟩ := hreg' P.coeff hP.isClamped P.sol P.inBall (by
    filter_upwards [hW.coeFn_jets P.sol, CR.rep_ae_eq P.sol,
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z h₁ h₂ hz
    exact h₁.1.trans (h₂.trans (hP.rep_sol hz)))
  rw [← fderiv_equation_sol P hco] at hsur hker
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hsm' := fun (c : Fin D.d → Circle → D.Surface)
    (h : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) k =>
      (h k).contMDiff.comp contMDiff_circleExp
  have hscaled : ∀ c ∈ Icc (0 : ℝ) 1, A.IsPath (Scaling.scaledPath (fun _ _ => c) J) :=
    fun c hc => Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hJ contMDiffOn_const
      fun _ _ _ => hc
  have hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥 :=
    h𝒥 _ (Orientation.scaledPath_zero (d := D.d) (X := SymmetricProductSpace D.Surface D.d) J ▸
      hscaled 0 (left_mem_Icc.2 zero_le_one) : A.IsPath _)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (hsm' _ D.lower_isSmoothEmbedding) (hsm' _ D.upper_isSmoothEmbedding)
  -- the constant family of the path is a straight joining
  have hL : IsStraightJoining (lowerTorus D) (upperTorus D) (fun _ => J) 0 :=
    ⟨(Orientation.isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
        D.isCurveFamily_upper (hsm' _ D.lower_isSmoothEmbedding) (hsm' _ D.upper_isSmoothEmbedding)
        hVT hJ).isTamedJoining 0,
      fun _ _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ hz,
      fun _ _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ hz⟩
  have hrO : r ∈ O :=
    hOr ▸ ⟨0, by simp, fun z z' h => congrArg r (Subtype.ext (by simpa using h.symm))⟩
  obtain ⟨p₀, hp₀, ℓ, -, -, -, hbij, e⟩ := exists_diskSign_eq_familySign (o := o) (a := x) (b := y)
    hI hF hp hp' hL (h𝒥 J hJ) (fun c hc => h𝒥 _ (hscaled c hc)) hc (half_lt_self hρ) hr hsm hends
    (by
      obtain ⟨z, z', hz⟩ := hne
      by_contra! hne'
      exact hz (by rw [hne' z, hne' z'])) hO hrO P hco hsec hsur hker
  have hf := isDecayingSection_rep hc hsm hends hsec
  rw [e]
  exact Orientation.familySign_eq_one_or hI hF hL.toIsTamedJoining
    (hrφ ▸ hL.isOver hc hf hrW hsec.2)
    (hL.isFraming_memberRep_eval hp hp' hF hc hrW hf hsec.2
      ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩ hbij)

end FurtherTheory.OrientationSystems

end
