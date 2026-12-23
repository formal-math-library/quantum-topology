/-
A regular solution of a family of paths as a piece for gluing at the top vertex of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberPiece
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece

/-!
# The piece of a continuation disc

A regular disc of Maslov index zero of a family of paths that joins two paths is, in every chart
family near it, a zero with bijective linearisation.  So it is a nondegenerate piece on the strip
without punctures, whose coefficients are those of the family in the chart.

## Main results

* `FloerAnalysis.Continuation.exists_puncturedPiece_of_isRegularMember`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.Continuation

open TR Punctured

variable {D : PointedDiagram} {A : AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y : D.Generator} {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r : ℝ}

/-- **The piece of a continuation disc.**  A regular disc of index zero of a joining family, close
to the centre of a chart family, is a nondegenerate piece on the strip without punctures with the
coefficients of the family in the chart. -/
theorem exists_puncturedPiece_of_isRegularMember (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hv : v ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hreg : IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 v)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (hr0 : 0 < r)
    (hr : r < ρ)
    (hnear : ∀ q ∈ strip, (q, stripForm v q) ∈ W ∧ ‖Ψ (q, stripForm v q)‖ ≤ r / 2) :
    ∃ Q : PuncturedPiece (CR.realSubspace D.d) isSpaced_empty p (Fin 0 → ℝ),
      Q.IsNondegenerate ∧ Q.coeff.radius = r ∧
      (∀ q w, Q.coeff.a q w =
        familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
      (∀ q w, Q.coeff.b q w =
        scaledZero ∅ (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
      ∀ q ∈ strip, stripForm v q = Φ (q, rep Q.sol q) ∧ ‖rep Q.sol q‖ ≤ r / 2 := by
  have hab := isStripCoeff_of_joining h hK hc
  obtain ⟨c, hcr, hca, hcb, -⟩ := exists_coefficients_of_isStripCoeff p hab (mem_univ 0) hr0 hr
  have hcΦ : IsFamilyCoefficients c Φ K r := ⟨hcr, fun q _ w _ => hca q w, fun q _ w _ => hcb q w⟩
  obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK hv
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  obtain ⟨P, rfl, hrank, hsec, hsol, -⟩ := exists_piece_of_member (hW := hW) hp hp' hc h hcΦ hr hv
    hsm hends hnear fun ξ hξ => bijective_fderiv_equation_of_isRegularMember h hK hp hp' hv hreg
      (fun _ _ _ _ _ _ hc _ hξ hs =>
        (finrank_ker_of_surjective h hK hp hp' hv hc hξ hs hμ).imp id Nat.cast_eq_zero.1) hc hξ
  obtain ⟨Q₀, ⟨h₁, -, h₂, h₃, -⟩, h₄, -, h₅, -⟩ := exists_puncturedPiece_of_piece hp hp' P
  obtain ⟨n, Q, hn, hQ, hQr, hQa, hQb, hQsol⟩ : ∃ (n : ℕ)
      (Q : PuncturedPiece (CR.realSubspace D.d) isSpaced_empty p (Fin n → ℝ)), n = 0 ∧
      Q.IsNondegenerate ∧ Q.coeff.radius = P.coeff.radius ∧ Q.coeff.a = P.coeff.a ∧
      Q.coeff.b = P.coeff.b ∧ ∀ q ∈ strip, rep Q.sol q = CR.rep P.sol q :=
    ⟨P.rank, Q₀, hrank, h₄, h₁, h₂, h₃, h₅⟩
  clear h₁ h₂ h₃ h₄ h₅ Q₀
  subst hn
  refine ⟨Q, hQ, hQr.trans hcr, fun q w => (congrFun₂ hQa q w).trans (hca q w), fun q w => ?_,
    fun q hq => ?_⟩
  · rw [hQb, hcb, scaledZero, scale_empty, one_smul]
  · rw [hQsol q hq]
    exact ⟨hsec.2 q hq, (congrArg norm (hsol q hq)).trans_le (hnear q hq).2⟩

end FloerAnalysis.Continuation
