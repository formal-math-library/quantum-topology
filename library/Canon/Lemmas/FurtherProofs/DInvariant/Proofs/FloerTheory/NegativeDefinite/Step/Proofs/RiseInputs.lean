import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.TwoHandleTrace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.Manifold

/-!
# The inputs of a rising knot

A negative definite bordism of one two-handle between rational homology spheres along which the
order of the first homology rises is the trace of a tube, has `b₂ = 1`, and its ends are the
surgeries with coefficients zero and one of a knot in a rational homology sphere `Y` whose
`Spin^c` structures are as many as `N` has more than `M`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_riseInputs`: all of this for one
  tube. -/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- **The inputs of a rising knot**: the tube, its trace and the third manifold. -/
theorem exists_riseInputs (W : BordismB M N) (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier) (hneg : IsNegativeDefinite W.orientation)
    (h : HasTwoHandles W 1)
    (hlt : firstHomologyOrder M.carrier < firstHomologyOrder N.carrier) :
    Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 1 ∧
    ∃ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K)
      (S : Manifold.FramedSphere.Embedding M.orientation 1 2)
      (c : M.carrier × unitInterval → W.carrier)
      (hd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → W.carrier),
      T.PreservesOrientation M.orientation ∧
      IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) N.orientation ∧
      (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
        u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) ∧
      S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c hd ∧
      ∃ (Y : BordismB.ClosedOrientedManifold 3) (_ : ConnectedSpace Y.carrier)
        (K' : Knot.Link (𝓡 3) Y.carrier 1) (T' : Knot.Tube K'),
        IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => 1) Y.orientation ∧
        T'.PreservesOrientation Y.orientation ∧
        IsOrientedDehnSurgery Y.orientation T' (fun _ => 0) (fun _ => 1) M.orientation ∧
        IsOrientedDehnSurgery Y.orientation T' (fun _ => 1) (fun _ => 1) N.orientation ∧
        IsRationalHomologySphere (𝓡 3) Y.carrier ∧
        Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
          Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
            Nat.card (Manifold.VectorFieldClass (𝓡 3) Y.carrier) := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  obtain ⟨K, T, hT, h₀, S, c, hd, hTS, hS⟩ := exists_trace_of_hasTwoHandles W h
  obtain ⟨hb, hY⟩ := exists_thirdManifold hM hN hT h₀ hS hneg hlt hTS
  exact ⟨hb, K, T, S, c, hd, hT, h₀, hTS, hS, hY⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
