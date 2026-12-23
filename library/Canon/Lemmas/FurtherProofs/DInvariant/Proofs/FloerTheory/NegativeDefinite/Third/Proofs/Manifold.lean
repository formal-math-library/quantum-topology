import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Reroot
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.TubeFraming
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Framing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.Inputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.TraceBetti

/-!
# The third manifold

Let `W` be the trace of a tube `T` between rational homology spheres `M` and `N`, negative
definite and with `|H₁(M)| < |H₁(N)|`.  Then the surgery `Y` with coefficient one is a rational
homology sphere with a knot whose surgeries are `M` and `N`, the numbers of `Spin^c` structures
add, and `b₂(W) = 1`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_thirdManifold`: the manifold `Y`.
-/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier}
  {h : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → W.carrier}

/-- **The third manifold.**  A negative definite trace along which the order of the first
homology rises is completed by a rational homology sphere `Y`, which has a knot with the two ends
as surgeries and as many structures as `N` has more than `M`; the trace has `b₂ = 1`. -/
theorem exists_thirdManifold (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier) (hT : T.PreservesOrientation M.orientation)
    (h₀ : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) N.orientation)
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hneg : IsNegativeDefinite W.orientation)
    (hlt : firstHomologyOrder M.carrier < firstHomologyOrder N.carrier)
    (hTS : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t →
        S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) :
    Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 1 ∧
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
  obtain ⟨a, ha, hsign⟩ := exists_rationalFraming hM hT
  have hnn : 0 ≤ a := nonneg_of_forall_mul_square_nonpos hS hM hN hneg
    fun x _ hq => TraceSquare.mul_cupSquare_nonpos_of_tube hS hM hN hTS ha x hq
  obtain ⟨Y, h₁⟩ := Manifold3.exists_closed_isOrientedDehnSurgery M T hT
    (p := fun _ => 1) (q := fun _ => 1) fun _ => isCoprime_one_left
  obtain ⟨hY, hcard⟩ := natCard_vectorFieldClass_add hM hN h₀ h₁ hlt (hsign hnn)
  obtain ⟨K', T', hT', hM', hN'⟩ := exists_rerootedTube h₀ h₁
  exact ⟨finrank_secondCohomology_eq_one hS hM, Y, hY.2.2.2.2.1, K', T', h₁, hT', hM', hN', hY,
    hcard⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
