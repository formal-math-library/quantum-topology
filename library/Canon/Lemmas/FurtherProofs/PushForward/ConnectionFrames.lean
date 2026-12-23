/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube

/-!
# Frames over the connections of a surface in a torus

The gauge group moves frames of a twisting of the outgoing circles over all connections without
incoming circles.  Over the connections in a torus such frames have degrees, which the monodromies
of the twisting determine.

## Main definitions

* `KTheory.ConjugationTwisting.torusConnection`: the connections in a torus.
* `KTheory.ConjugationTwisting.surfaceDegrees`: the degrees.
* `KTheory.ConjugationTwisting.ConnectionFrames`: the frames.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

section connection

variable {G ι : Type*} {g m : ℕ}

/-- The connections without incoming circles whose transports and holonomies are in a torus: `x` has
the coordinates of the `a_i` and `δ_k`, and `y` those of the `b_i` and `d_k`. -/
def torusConnection (a : (ι → ℝ) → G) (x y : (Fin g ⊕ Fin m) × ι → ℝ) :
    SurfaceConnection G g 0 m :=
  (Sum.elim (Sum.elim (fun i => a fun q => x (.inl i, q)) fun i => a fun q => y (.inl i, q))
    (Sum.elim (fun i => i.elim0) fun k => a fun q => x (.inr k, q)),
    fun k => a fun q => y (.inr k, q))

variable (g m) in
/-- The degrees of frames over these connections, for a twisting with monodromies `B`. -/
def surfaceDegrees (B : Matrix ι ι ℤ) :
    Matrix ((Fin g ⊕ Fin m) × ι) ((Fin g ⊕ Fin m) × ι) ℤ :=
  (Matrix.blockDiagonal (Sum.elim (fun _ : Fin g => -B) fun _ : Fin m => -B.transpose)).submatrix
    Prod.swap Prod.swap

end connection

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g m d : ℕ} {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace Q] [MulAction (Fin (m + 1) → G) Q]

/-- Frames `F` over the connections without incoming circles of a twisting of the outgoing circles,
moved by the gauge group as by the representation `π` on one frame. -/
structure ConnectionFrames
    (τ : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) H Q)
    (F : SurfaceConnection G g 0 m → Q) (π : (Fin (m + 1) → G) →* unitary (H →L[ℂ] H)) :
    Prop where
  /-- They are continuous. -/
  continuous_frame : Continuous F
  /-- They lie over the outgoing holonomies. -/
  proj_frame : ∀ c, τ.proj (F c) =
    fun i => ((SurfaceConnection.outMap _ _ _ _).1 c i, WithTrivialAction.mk 0)
  /-- The representation is continuous. -/
  continuous_rep : ∀ v, Continuous fun u => (π u : H →L[ℂ] H) v
  /-- It moves the frames. -/
  smul_frame : ∀ u c, u • F c = τ.act (F (u • c)) (π u)

end KTheory.ConjugationTwisting
