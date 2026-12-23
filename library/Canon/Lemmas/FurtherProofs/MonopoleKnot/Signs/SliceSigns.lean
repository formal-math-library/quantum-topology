/-
The normal form of the signs of the monopole equations over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexNormal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns

/-!
# Signs over a cylinder in normal form

The linearised monopole equations over a cylinder and the complex linear operators have coherent
signs which are the complex signs for complex linear limits, and which gauge transformations of the
slice keep.

## Main result

* The type `FurtherProofs.MonopoleKnot.SliceDatum.ComplexTerm` is not empty.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isNormalLine`: **the normal form** exists.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {N : SliceDatum}

private theorem turnPair_pairI (z : ℂ) (p : PairSpace) :
    turnPair z (pairI p) = pairI (turnPair z p) := by
  refine slicePair.injective ?_
  rw [slicePair_pairI, ← turnTriple_slicePair, ← turnTriple_slicePair, slicePair_pairI,
    turnTriple_slicePairI]

/-- Gauge transformations are complex linear. -/
theorem turnLp_lpI (g : boundedGaugeGroup N.metric.cylinder)
    (f : Lp PairSpace 2 N.metric.cylinder.volume) : turnLp g (N.lpI f) = N.lpI (turnLp g f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_turnLp g (N.lpI f), coeFn_lpI (turnLp g f), coeFn_lpI f,
    coeFn_turnLp g f] with p h1 h2 h3 h4
  exact h1.trans ((congrArg (turnPair (g.1 p)) h3).trans ((turnPair_pairI _ _).trans
    ((congrArg pairI h4).symm.trans h2.symm)))

theorem turnJets_jetsI (g : boundedGaugeGroup N.metric.cylinder) (K : N.spinc.pairs.jets) :
    turnJets N.spinc g (N.jetsI K) = N.jetsI (turnJets N.spinc g K) := by
  refine N.spinc.pairs.injective_jetValue ?_
  exact (jetValue_turnJets g _).trans ((congrArg (turnLp g) (jetValue_jetsI K)).trans
    ((turnLp_lpI g _).trans ((congrArg N.lpI (jetValue_turnJets g K)).symm.trans
      (jetValue_jetsI _).symm)))

/-- **Complex linear limits exist.** -/
instance : Nonempty N.ComplexTerm :=
  have ⟨B, hB, _, hc, h⟩ := N.isComplexField.exists_isLinearTerm
    N.isParallelSymbol_slicePairSymbol inner_slicePairSymbol slicePairSymbol_slicePairSymbol
  ⟨B, hB, (isInvertible_line_iff _).2 (N.isParallelSymbol_slicePairSymbol.isInvertible_evolution
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol hc h)⟩

/-- **The normal form of the signs over the cylinder.** -/
theorem exists_isNormalLine (hN : N.HasRegularLines) (ε : ℝ) (hε : ε * ε = 1) :
    ∃ σ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : N.Label => N.lines ε hε s.term t.term) N.jetTurns N.lpTurns (range .inr)
      (fun _ _ => complexSigns N.jetsI N.lpI) σ := by
  refine MetricBundle.exists_isNormalLine (Ψ := N.metric.cylinderEnd ε hε)
    (F := N.pairs) (F' := N.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    N.isIdentification_pairs (A := N.jetsI) (A' := N.lpI) (Y := fun _ => pairI)
    (Y' := fun _ => pairI) coeFn_jetValue_jetsI coeFn_lpI
    jetsI_comp_jetsI lpI_comp_lpI (𝓛 := N.Label) (β := Label.term) (isInvertible_line hN)
    (isLineAction ε hε carriesTerm_smul) (C := range .inr) (range_nonempty _) ?_ ?_
    (fun g => turnJets_jetsI (N.constantTurn g)) (fun g => turnLp_lpI (N.constantTurn g)) ?_
  · rintro g _ ⟨β, rfl⟩
    exact ⟨g • β, rfl⟩
  · rintro _ ⟨β, rfl⟩
    exact line_comp_jetsI β.2.1
  · rintro (x | β) hs g hg
    · rw [eq_one_of_smul_eq (Sum.inl_injective hg)]
      exact ⟨map_one _, map_one _, one_smul _⟩
    · exact (hs ⟨β, rfl⟩).elim

end FurtherProofs.MonopoleKnot.SliceDatum
