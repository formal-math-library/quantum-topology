/-
Pieces which are retracted to halves of rings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TubeCover
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half

/-!
# Halves of rings as retracts

A half of the covering of a ring is a retract of a piece which contains the whole covering.  We look
at all such halves from the covering of one ring, which is the same near the neck.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.RingHull H F m T s y`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A₀ A₁ : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **A half of a ring**: the half `H` is a retract of a piece which contains the covering of the
ring with the hole `F`.  Outside, the piece is the covering of the ring with `smoothRing`, in which
`s` and `y` are the coordinates on the neck, and it is retracted to the slice at the time `T`. -/
structure TwistedHalf.RingHull (H : TwistedHalf f A₀ c) (F : RingHole) (m : ℕ) (T : ℝ)
    (s : smoothRing.piece m → ℝ) (y : smoothRing.piece m → N) where
  /-- The piece. -/
  space : Piece (Fin 2 → ℤˣ) pairTwist
  /-- The retraction. -/
  retract : space → H.toPiece
  /-- The half in the piece. -/
  inner : H.toPiece → space
  /-- The outer part of the piece. -/
  outer : smoothRing.piece m → space
  /-- The covering of the ring with the hole `F` in the piece. -/
  ring : F.piece m → space
  /-- Near the boundary of the ring the coverings are the same. -/
  shell : OpenPartialHomeomorph (F.piece m) (smoothRing.piece m)
  continuous_retract : Continuous retract
  retract_smul (g : Fin 2 → ℤˣ) (z : space) : retract (g • z) = g • retract z
  neckTime_le (z : space) : H.neckTime (retract z) ≤ T
  isPart_inner : Piece.IsPart inner
  retract_inner (x : H.toPiece) : H.neckTime x ≤ T → retract (inner x) = x
  continuousOn_outer : ContinuousOn outer {x | T ≤ s x}
  outer_smul (g : Fin 2 → ℤˣ) (x : smoothRing.piece m) : T ≤ s x → outer (g • x) = g • outer x
  retract_outer (x : smoothRing.piece m) : T ≤ s x → retract (outer x) = H.neck (T, y x)
  outer_eq (x : smoothRing.piece m) : s x = T → outer x = inner (H.neck (T, y x))
  isPart_ring : Piece.IsPart ring
  exists_isTubeCover : Function.Surjective ring ∨ ∃ L O, IsTubeCover ring L O
  source_eq : shell.source = {x | 4 < ringHeight (F.base m x)}
  target_eq : shell.target = {x | 4 < ringHeight (smoothRing.base m x)}
  shell_smul (g : Fin 2 → ℤˣ) (x : F.piece m) : 4 < ringHeight (F.base m x) →
    shell (g • x) = g • shell x
  im_eq (x : F.piece m) : 4 < ringHeight (F.base m x) →
    (smoothRing.base m (shell x)).2.im = (F.base m x).2.im
  log_eq (x : F.piece m) : 4 < ringHeight (F.base m x) →
    Real.log ‖(smoothRing.base m (shell x)).1‖ = Real.log ‖(F.base m x).1‖
  le_time (x : F.piece m) : 4 < ringHeight (F.base m x) → T ≤ s (shell x)
  outer_shell (x : F.piece m) : 4 < ringHeight (F.base m x) → outer (shell x) = ring x

end FurtherProofs.PropertyP
