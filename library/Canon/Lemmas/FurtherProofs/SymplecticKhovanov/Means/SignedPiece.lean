/-
The piece of a disc with conditions on means and their sign.
-/
import Canon.Lemmas.FloerApplications.Signs.EvalPiece
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Piece
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SegmentSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignRules

/-!
# The piece of a disc with the sign of conditions

At a regular disc with as many conditions on means as its index the sign of the conditions is that
of a framing by forms at points times the sign of a determinant.

## Main results

* `SeidelSmith.exists_signedPiece`: the piece, the forms and the matrix.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori evalForm)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.Continuation (equation memberRep)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)} {K : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {ξ : StripSections d p}
  {h : MeanCondition d X k}

set_option maxHeartbeats 400000 in
/-- **The piece of a disc with the sign of conditions.** -/
theorem exists_signedPiece (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hu : IsDiscBetween Tα Tβ J a a' u)
    (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K)
    (hD : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    (hb : ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) (hru : IsRegularOfIndex p Tα Tβ J a a' u k)
    (hdef : h.IsDefinedAt (stripForm u)) {ε : ℤ} (hε : ε ≠ 0)
    (hs : HasFieldSign o J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) u (h.slope (stripForm u)) ε) :
    ∃ (P : GLUA.Piece hW) (Λ : StripSections d p →L[ℝ] Fin k → ℝ) (q : Fin k → ℝ × ℝ)
      (ℓ : Fin k → (Fin d → ℂ) →L[ℝ] ℝ) (A : Matrix (Fin k) (Fin k) ℝ),
      GLUB.IsClampedChart P.coeff Φ J R (ρ / 2) ∧ P.sol = ξ ∧
      (∀ δ > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R' ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ δ) ∧
      IsWindowForm Λ ∧ (∀ η, Λ η = h.slope (stripForm u)
        fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep η q)) ∧
      (Function.Bijective fun v => (P.coeff.deriv hW.jets P.inBall v, Λ v)) ∧
      (∀ i, q i ∈ HeegaardFloer.strip) ∧
      (Function.Bijective fun v : StripSections d p =>
        (P.coeff.deriv hW.jets P.inBall v, fun i => ℓ i (CR.rep v (q i)))) ∧
      (∀ v, P.coeff.deriv hW.jets P.inBall v = 0 →
        Λ v = A.mulVec fun i => ℓ i (CR.rep v (q i))) ∧
      Orientation.familySign o (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
        (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J) (pointBorder q ℓ) *
          (SignType.sign A.det : ℤ) = ε := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
  have hm : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'
      (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) := (mem_moduliSpace_iff hJ.1 a.2 a'.2).2 ⟨hu, rfl⟩
  obtain ⟨Λ, hΛ, hΛe⟩ := h.exists_slopeForm hp hp' hD hξ hdef
  obtain ⟨hsur, -, -⟩ := hru _ _ _ _ _ _ hD ξ hξ
  obtain ⟨P, hc, hsol, hsm, -, hbij⟩ := exists_piece hp hp' hT hJ hru hu hW hD hξ hb hΛ
    ((bijective_prod_iff_ker (D := (linearisation Φ J ξ).toLinearMap) hsur Λ.toLinearMap).2 (by
      convert hs.bijective hT hJ hS hD hm hξ hε using 1
      exact funext fun v => hΛe v.1)).2
  set D := P.coeff.deriv hW.jets P.inBall
  have hDs : Function.Surjective D.toLinearMap := fun z =>
    (hbij.2 (z, 0)).imp fun _ h => congrArg Prod.fst h
  have hk := (bijective_prod_iff_ker hDs Λ.toLinearMap).1 hbij
  have : FiniteDimensional ℝ D.toLinearMap.ker :=
    FiniteDimensional.of_injective (Λ.toLinearMap.domRestrict D.toLinearMap.ker) hk.1
  obtain ⟨q, ℓ, hq, hqb⟩ := exists_pointForms (n := k) D.toLinearMap.ker (by
    simpa using (LinearEquiv.ofBijective (Λ.toLinearMap.domRestrict D.toLinearMap.ker)
      hk).finrank_eq)
  let f : StripSections d p →ₗ[ℝ] Fin k → ℝ :=
    (ContinuousLinearMap.pi fun i => evalForm hp hp' ⟨q i, hq i⟩ (ℓ i)).toLinearMap
  have hfb := (bijective_prod_iff_ker hDs f).2 hqb
  obtain ⟨A, hA⟩ := exists_matrix_of_bijective (f := f.domRestrict D.toLinearMap.ker) hqb
    (Λ.toLinearMap.domRestrict D.toLinearMap.ker)
  have hder : fderiv ℝ (equation (p := p) Φ fun _ => J) ξ = D := by
    rw [← hsol]
    exact FarFloer.Signs.fderiv_equation_sol P
      (Continuation.isFamilyCoefficients_of_isClampedChart hD (half_lt_self hD.radius_pos) hc)
  refine ⟨P, Λ, q, ℓ, A, hc, hsol, hsm, hΛ, hΛe, hbij, hq, hfb, fun v hv => hA ⟨v, hv⟩,
    HasFieldSign.unique hJ.1 (hasFieldSign_of_pointForms hq hS hD h𝒥 hJ hm hξ ?_ fun v hv => ?_) hs⟩
  · rw [hder]
    exact hfb
  · rw [← hΛe]
    exact hA ⟨v, by rwa [hder] at hv⟩

end SeidelSmith
