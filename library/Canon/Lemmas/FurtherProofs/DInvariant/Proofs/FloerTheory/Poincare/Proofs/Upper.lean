import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.PushedSurface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.Comparison
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.IntegralComparison
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.LensRank

/-!
# The comparison at a knot in a lens space

Let a knot in a lens space of order `p` have a surgery `M` of order `m + p` and, one step of
framing further, a surgery `N` of order `m`.  Then some correction term of `N` is at most one
quarter more than one of `M`, over both coefficients.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.exists_le_of_lens_surgeries`: the comparison.
-/

open scoped Manifold ContDiff

open Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery FloerTheory.NegativeDefinite
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {M N : BordismB.ClosedOrientedManifold 3}

/-- The larger of two surgeries of consecutive framings has a number that is at most one quarter
below some number of the smaller, over both coefficients. -/
theorem exists_le_of_lens_surgeries (hdef : ∃ deg, IsAbsoluteGrading deg)
    (hT : T.PreservesOrientation oY)
    (hM : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) M.orientation)
    (hN : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) N.orientation)
    (hY : IsRationalHomologySphere (𝓡 3) Y) (hMY : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hNY : IsRationalHomologySphere (𝓡 3) N.carrier) {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) (e : LensSpace p q ≃ₜ Y) (hord : firstHomologyOrder Y = p)
    (hsum : firstHomologyOrder M.carrier = firstHomologyOrder N.carrier + firstHomologyOrder Y)
    (hN0 : 0 < firstHomologyOrder N.carrier)
    (hTM : HasIntegralTowers M) (hTN : HasIntegralTowers N)
    (hZM : ∀ t, ∃! d, IsCorrectionTerm M.orientation t d)
    (hZN : ∀ t, ∃! d, IsCorrectionTerm N.orientation t d)
    (h2M : ∀ t, ∃! d, IsCorrectionTermModTwo M.orientation t d)
    (h2N : ∀ t, ∃! d, IsCorrectionTermModTwo N.orientation t d) :
    (∃ t d u e, IsCorrectionTerm N.orientation t d ∧ IsCorrectionTerm M.orientation u e ∧
      d ≤ e + 1 / 4) ∧
    ∃ t d u e, IsCorrectionTermModTwo N.orientation t d ∧
      IsCorrectionTermModTwo M.orientation u e ∧ d ≤ e + 1 / 4 := by
  obtain ⟨deg, hdeg⟩ := hdef
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S, _, _, _, _, _, _, oS, Φ, a₀, θ₀, R, F, w, h, hn, hφ, hH,
    hC, hoS, hΦ, hS, hcoord, hFR, hαD, haux, hsph⟩ :=
    exists_pushedSurface (oY := oY) hT (two_pos : (0 : ℕ) < 2)
  obtain ⟨F₀⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := -1) (s := 0) hM (by norm_num)
  obtain ⟨F₁⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := 0) (s := 1) hN (by norm_num)
  obtain ⟨hfinM, hcM⟩ := finite_and_natCard_vectorFieldClass M.orientation hMY
  obtain ⟨-, hcN⟩ := finite_and_natCard_vectorFieldClass N.orientation hNY
  obtain ⟨-, hcY⟩ := finite_and_natCard_vectorFieldClass oY hY
  have : Nonempty (Manifold.VectorFieldClass (𝓡 3) M.carrier) :=
    (Nat.card_pos_iff.1 (by omega)).1
  have hlt : p < Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) := by omega
  have hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) Y) := by omega
  constructor
  · choose d hd _ using hZM
    choose d' hd' _ using hZN
    obtain ⟨u, hu⟩ := Finite.exists_max d
    obtain ⟨t, ht⟩ := exists_le_int_of_pushedFrame hn hφ hH hC hoS hΦ hS hcoord hFR hαD haux h
      hsph F₀ F₁ (Filling.meridian hT) hY hMY hNY hcard hlt
      (fun D hD => holdsForGenericPath_finrank_hat_lensSpace hp hq e hord D hD) ⟨deg, hdeg⟩
      hTM hTN hd hd' hu
    exact ⟨t, d' t, u, d u, hd' t, hd u, ht⟩
  · choose d hd _ using h2M
    choose d' hd' _ using h2N
    obtain ⟨u, hu⟩ := Finite.exists_max d
    obtain ⟨t, ht⟩ := exists_le_of_pushedFrame hn hφ hH hC hoS hΦ hS hcoord hFR hαD haux h
      hsph F₀ F₁ (Filling.meridian hT) hY hMY hNY hcard hlt
      (fun D hD => holdsForGenericPath_finrank_hat_lensSpace hp hq e hord D hD) hdeg hd hd' hu
    exact ⟨t, d' t, u, d u, hd' t, hd u, ht⟩

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
