/-
The limits of flat connections on tubes from which an odd torus is removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledFlat
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.FlatSystem

/-!
# Flat connections with trivial ends on a tube with a hole

An odd torus is removed from a tube, and the limits of the connections are taken from a system of
flat connections.  The flat connections with trivial ends correspond to the system.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.isGaugeEquivalent_of_hasTrivialEnds`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsHoledTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece}
  {hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ} {K : Set M}
  {κ : Type*} {S : SliceTerm f.isFrame pairTwist} {x : κ → Form M} {m : κ → ℝ} {ε : ℝ}
  {H : TwistedHalf g B b} {i : H.toPiece → R.toPiece} [MeasurableSpace H.toPiece]
  [BorelSpace H.toPiece]

/-- **Flat connections with trivial ends** have the same limit at both ends, and they are given by
it. -/
theorem isGaugeEquivalent_of_hasTrivialEnds (h : IsHoledTube f.toFun A c φ τ j K ε H i)
    (ht : IsTwist f.toFun pairTwist) (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g (φ s))
    (hS : S.IsFlatSystem x m) {D D' : Fin 4 → H.toPiece → ℍ[ℝ]} {Y Y' : Fin 3 → N → ℍ[ℝ]}
    {k k' : ℤˣ → κ} (hD : IsConnection (𝓡 4) pairTwist D) (hD' : IsConnection (𝓡 4) pairTwist D')
    (hDf : ∀ i j x, curvature H.toPiece.isLocalFrameOn D i j x = 0)
    (hDf' : ∀ i j x, curvature H.toPiece.isLocalFrameOn D' i j x = 0)
    (hDe : HasTrivialEnds H.toPiece.frame pairTwist H.time D)
    (hDe' : HasTrivialEnds H.toPiece.frame pairTwist H.time D')
    (hDY : IsAsymptotic pairTwist hg B H.neck D Y) (hDY' : IsAsymptotic pairTwist hg B H.neck D' Y')
    (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x (k s) i y)
    (hY' : ∀ (s : ℤˣ) i y, Y' i (φ s y) = -((s : ℤ) : ℝ) • x (k' s) i y) :
    k 1 = k (-1) ∧ (k 1 = k' 1 → IsGaugeEquivalent H.toPiece.frame pairTwist D D') := by
  have hx (k : ℤˣ → κ) (s : ℤˣ) : IsConnection (𝓡 3) pairTwist (x (k s)) := (hS.isCritical _).1
  have h1 := h.isGaugeEquivalent_limits hφ ht hD hDf hDY (hx k) hY f.isFrame hDe
  have h2 : k (-1) = k 1 := hS.eq_of_isGaugeEquivalent _ _ h1
  refine ⟨h2.symm, fun hk => ?_⟩
  have h3 : x (k 1) = x (k' 1) := congrArg x hk
  exact h.isGaugeEquivalent hφ ht hD hDf hDY (hx k) hY f.isFrame hD' hDf' hDY' (hx k') hY' h3 hDe
    hDe'

end FurtherProofs.PropertyP.TwistedHalf.IsHoledTube
