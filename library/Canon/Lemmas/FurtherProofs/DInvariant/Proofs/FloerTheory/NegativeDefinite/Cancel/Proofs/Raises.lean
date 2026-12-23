import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Collared
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.OneTwo
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Tube

/-!
# One- and two-handles from two-handles

A negative definite cobordism of one- and two-handles between rational homology spheres raises
the correction terms, if those of two-handles alone do and the traces of very negative twists of
positive tubes attain: some knot in the outgoing end cancels each one-handle in turn.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_oneTwo_of_attains`: the inequality.
-/

open scoped Manifold ContDiff

open Set FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

/-- **One- and two-handles from two-handles.**  The inequality for negative definite cobordisms
of one- and two-handles, from that for two-handles alone and from traces which attain. -/
theorem raises_oneTwo_of_attains {δ : CorrectionTermFamily}
    (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ∃ d, δ M t d)
    (htwo : ∀ (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W (k + 1) → Raises δ W)
    (hattain : ∀ (N : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) N.carrier 1)
      (T : Knot.Tube K), Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      T.PreservesOrientation N.orientation → ∃ B : ℤ, ∀ n < B,
        ∃ (N' : BordismB.ClosedOrientedManifold 3) (ψ : N.carrier → N'.carrier)
          (V : BordismB N N') (F : BordismB.AdaptedMorseFunction V) (d : ℝ)
          (Z : V.carrier → EuclideanSpace ℝ (Fin 4)) (L : ℝ × N.carrier → V.carrier)
          (e : ℂ × ℂ → V.carrier) (r : ℝ),
          Trace.IsTraceFlow ((Trace.twist T n).circleTube 0) ψ V F d Z L e r ∧
          Manifold3.IsRationalHomologySphere (𝓡 3) N'.carrier ∧
            IsNegativeDefinite V.orientation ∧ Attains δ V)
    (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (h : HasHandlesIn W {1, 2}) : Raises δ W :=
  raises_oneTwo_of_tubes hdef htwo (fun _ _ W F => exists_collared_adapted W F) hattain
    exists_cancelling_tube M N W hM hN hW h

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
