/-
A map of closed four-manifolds with a section near the 3-skeleton.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.EvenSummand
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LastSummand
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OneBall
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Split

/-!
# A section near the 3-skeleton

Let a map from a stabilisation of `M` to `N` be an isomorphism of fundamental groups and have a
smooth section near the 3-skeleton of a triangulation of `N`.  The rest of `N` lies in one ball, so
the stabilisation is the sum of `N` and of a simply connected manifold.  If no turn bounds in it,
the form of the latter is even, and `M` and `N` are stably diffeomorphic as soon as they have the
same Euler characteristic and signature.

## Main results

* `HandleCalculus.Gompf.isStablyDiffeomorphic_of_section`.
-/

open Set Function Topology Metric
open HandleCalculus.Wall (ClosedFour)
open FurtherTheorems.StableTheory (FourOver)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {A : FourOver N.carrier} {k : ℕ}

/-- **A section near the 3-skeleton** splits `N` off a stabilisation of `M`, and the rest is simply
connected and even. -/
theorem isStablyDiffeomorphic_of_section [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (hM : BordismB.IsStabilisation k M A.space) (hA : IsAdmissible A)
    {T : TriangulationB N.carrier} (hT : T.IsOfClass (𝓡∂ 4) ∞) {O : Set N.carrier} (hO : IsOpen O)
    (hTO : skeleton T 4 ⊆ O) {s : N.carrier → A.space.carrier}
    (hs : ∀ q ∈ O, A.map (s q) = q ∧ IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ s q ∧
      N.orientation.PreservesAt A.space.orientation s q)
    (hχ : AlgebraicTopology.eulerCharacteristic M.carrier =
      AlgebraicTopology.eulerCharacteristic N.carrier)
    (hσ : ∀ t, Manifold.IsSignature 1 M.orientation t ↔ Manifold.IsSignature 1 N.orientation t) :
    M.IsStablyDiffeomorphic N := by
  have := hA.connectedSpace
  obtain ⟨i, ⟨hi, hii, hio⟩, hiO⟩ := exists_isBall_skeleton hT hO hTO
  have hO' : ∀ x ∉ i '' closedBall 0 (1 / 2), x ∈ O := fun x hx => by_contra fun h => hx (hiO h)
  obtain ⟨X, i₂, j₁, j₂, hd, hj, -⟩ := exists_isSumData_of_injOn hi hii hio
    (fun x hx => (hs x (hO' x hx)).2.1) (fun x hx => (hs x (hO' x hx)).2.2)
    (LeftInvOn.injOn (f₁' := A.map) fun x hx => (hs x (hO' x hx)).1)
  have := simplyConnectedSpace_summand hA hd fun x hx => by
    rw [hj x hx]
    exact (hs x (hO' x fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h))).1
  exact isStablyDiffeomorphic_of_isInteriorSum hM hd.isInteriorSum
    (hasEvenForm_summand hd.isInteriorSum (hA.not_turnBounds (Classical.arbitrary _))) hχ hσ

end HandleCalculus.Gompf
