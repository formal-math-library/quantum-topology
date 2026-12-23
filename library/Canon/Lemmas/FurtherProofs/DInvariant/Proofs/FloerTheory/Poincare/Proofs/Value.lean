import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Filling
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.NegativeDefiniteFilling.Proofs.OfInputs

/-!
# The value of the Poincaré sphere

The bound for negative definite fillings gives `2 ≤ d` from the `E₈` filling of the Poincaré
sphere `P`.  A two-handle from the three-sphere onto the reverse of a lens space `M` of
order eight gives `d(M, t) ≤ 7/4` for all classes, as each of them lies under a structure of
square at least `-8`.  The surgery triangle of the two exceeds one such number by at most `1/4` at
`P`, so `d ≤ 2`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.correctionTerm_poincare_iff`: the value, over both
  coefficients. -/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

open FurtherProofs.DInvariant

variable {δ : CorrectionTermFamily} {ord : BordismB.ClosedOrientedManifold 3 → ℕ}
  {M : BordismB.ClosedOrientedManifold 3} {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {c d : ℚ}

/-- A filling bounds the number from below. -/
theorem le_of_hasFillingAtLeast (h : KnotInputs δ ord) (hrev : ∀ M, ord M.reverse = ord M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (hf : HasFillingAtLeast M t c)
    (hd : δ M t d) : c ≤ 4 * d := by
  obtain ⟨X, _, _, _, _, _, oX, j, s, q, hj, hX, hs, hq, hc⟩ := hf
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  exact hc.trans (h.chernSquare_add_le hrev hM hj hX hs hd hq)

/-- A two-handle from the three-sphere onto the reverse bounds the number from above. -/
theorem le_of_trace_reverse (h : KnotInputs δ ord)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hneg : ∀ d, δ M t d → δ M.reverse t (-d)) {S : BordismB.ClosedOrientedManifold 3}
    {W : BordismB S M.reverse} (hS : Manifold3.IsRationalHomologySphere (𝓡 3) S.carrier)
    (hsph : Nonempty (S.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hW : IsNegativeDefinite W.orientation) (hhandle : HasTwoHandles W 1)
    (hlt : ord S < ord M.reverse)
    (hf : ∃ (s : SpinCStructure W.orientation) (t₀ : Manifold.VectorFieldClass (𝓡 3) S.carrier)
        (q : ℚ), RestrictsTo S.orientation (fun x => W.inCollar (0, x)) s t₀ ∧
      RestrictsTo M.reverse.orientation (fun x => W.outCollar (0, x)) s t ∧
      IsChernSquare W.orientation s q ∧
      c ≤ q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2))
    (hd : δ M t d) : 4 * d ≤ -c := by
  obtain ⟨s, t₀, q, hs₀, hs, hq, hc⟩ := hf
  have := h.rise S M.reverse W hS hM hW hhandle hlt s t₀ t hs₀ hs 0 (-d) q (h.sphere S t₀ hsph)
    (hneg d hd) hq
  linarith

/-- **The number of a sphere between a filling and a two-handle.** -/
theorem eq_two_of_filling_of_trace (h : KnotInputs δ ord) (hrev : ∀ M, ord M.reverse = ord M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (hlow : HasFillingAtLeast M t 8)
    {N : BordismB.ClosedOrientedManifold 3}
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hneg : ∀ u d, δ N u d → δ N.reverse u (-d)) {S : BordismB.ClosedOrientedManifold 3}
    {W : BordismB S N.reverse} (hS : Manifold3.IsRationalHomologySphere (𝓡 3) S.carrier)
    (hsph : Nonempty (S.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hW : IsNegativeDefinite W.orientation) (hhandle : HasTwoHandles W 1)
    (hlt : ord S < ord N.reverse)
    (hup : ∀ u, ∃ (s : SpinCStructure W.orientation)
        (t₀ : Manifold.VectorFieldClass (𝓡 3) S.carrier) (q : ℚ),
      RestrictsTo S.orientation (fun x => W.inCollar (0, x)) s t₀ ∧
      RestrictsTo N.reverse.orientation (fun x => W.outCollar (0, x)) s u ∧
      IsChernSquare W.orientation s q ∧
      -7 ≤ q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2))
    (hcount : ∀ d, δ M t d → ∃ u e, δ N u e ∧ d ≤ e + 1 / 4) (d : ℚ) :
    δ M t d ↔ d = 2 := by
  have key : ∀ d', δ M t d' → d' = 2 := fun d' hd => by
    obtain ⟨u, e, he, hle⟩ := hcount d' hd
    have h1 := le_of_hasFillingAtLeast h hrev hM hlow hd
    have h2 := le_of_trace_reverse h hN (hneg u) hS hsph hW hhandle hlt (hup u) he
    linarith
  refine ⟨key d, ?_⟩
  rintro rfl
  obtain ⟨d', hd, -⟩ := h.existsUnique M t hM
  exact key d' hd ▸ hd

/-- **The value of the Poincaré sphere over both coefficients**, from its filling, a two-handle
onto the reverse of the lens space and the comparison of the two. -/
theorem correctionTerm_poincare_iff
    (hZ : KnotInputs integralCorrectionTerms fun M => Manifold3.firstHomologyOrder M.carrier)
    (h2 : KnotInputs modTwoCorrectionTerms fun M => Manifold3.firstHomologyOrder M.carrier)
    (hnegZ : ∀ (N : BordismB.ClosedOrientedManifold 3),
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier → ∀ u d,
        IsCorrectionTerm N.orientation u d → IsCorrectionTerm N.reverse.orientation u (-d))
    (hneg2 : ∀ (N : BordismB.ClosedOrientedManifold 3),
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier → ∀ u d,
        IsCorrectionTermModTwo N.orientation u d →
          IsCorrectionTermModTwo N.reverse.orientation u (-d))
    (hlow : ∀ (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      (o : Manifold.Orientation (𝓡 3) P) (t : Manifold.VectorFieldClass (𝓡 3) P),
      Manifold3.IsBrieskornManifold ![2, 3, 5] P o →
        Manifold3.IsRationalHomologySphere (𝓡 3) P ∧ HasFillingAtLeast ⟨P, o⟩ t 8)
    (hup : ∀ (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      (o : Manifold.Orientation (𝓡 3) P) (t : Manifold.VectorFieldClass (𝓡 3) P),
      Manifold3.IsBrieskornManifold ![2, 3, 5] P o →
        ∃ N : BordismB.ClosedOrientedManifold 3,
          Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier ∧
          (∃ (S : BordismB.ClosedOrientedManifold 3) (W : BordismB S N.reverse),
            Manifold3.IsRationalHomologySphere (𝓡 3) S.carrier ∧
            Nonempty (S.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
            IsNegativeDefinite W.orientation ∧ HasTwoHandles W 1 ∧
            Manifold3.firstHomologyOrder S.carrier < Manifold3.firstHomologyOrder N.carrier ∧
            ∀ u, ∃ (s : SpinCStructure W.orientation)
                (t₀ : Manifold.VectorFieldClass (𝓡 3) S.carrier) (q : ℚ),
              RestrictsTo S.orientation (fun x => W.inCollar (0, x)) s t₀ ∧
              RestrictsTo N.reverse.orientation (fun x => W.outCollar (0, x)) s u ∧
              IsChernSquare W.orientation s q ∧
              -7 ≤ q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)) ∧
          (∀ d, IsCorrectionTerm o t d →
            ∃ u e, IsCorrectionTerm N.orientation u e ∧ d ≤ e + 1 / 4) ∧
          (∀ d, IsCorrectionTermModTwo o t d →
            ∃ u e, IsCorrectionTermModTwo N.orientation u e ∧ d ≤ e + 1 / 4))
    (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    (o : Manifold.Orientation (𝓡 3) P) (t : Manifold.VectorFieldClass (𝓡 3) P)
    (hP : Manifold3.IsBrieskornManifold ![2, 3, 5] P o) (d : ℚ) :
    (IsCorrectionTerm o t d ↔ d = 2) ∧ (IsCorrectionTermModTwo o t d ↔ d = 2) := by
  obtain ⟨hY, hfill⟩ := hlow P o t hP
  obtain ⟨N, hN, ⟨S, W, hS, hsph, hW, hhandle, hlt, hu⟩, hcZ, hc2⟩ := hup P o t hP
  exact ⟨eq_two_of_filling_of_trace (M := ⟨P, o⟩) hZ (fun _ => rfl) hY hfill hN (hnegZ N hN) hS
      hsph hW hhandle hlt hu hcZ d,
    eq_two_of_filling_of_trace (M := ⟨P, o⟩) h2 (fun _ => rfl) hY hfill hN (hneg2 N hN) hS
      hsph hW hhandle hlt hu hc2 d⟩

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
