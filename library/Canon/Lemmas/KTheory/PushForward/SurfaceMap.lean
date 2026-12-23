/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.CircleBlocks
import Canon.Lemmas.KTheory.PushForward.TubeOrientation
import Canon.Lemmas.KTheory.PushForward.SurfaceTube

/-!
# The restriction of flat connections to the outgoing circles is `K`-oriented

A tubular embedding of the flat connections of a surface, with spinors of the normal spaces, is a
`K`-orientation of the restriction to the outgoing circles.

## Main definitions

* `KTheory.ConjugationTwisting.connectionBlocks`: suspension coordinates of the flat connections.
* `KTheory.ConjugationTwisting.NormalSpinors.orientation`: the `K`-orientation.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

variable (G g p m d) in
/-- The flat connections of a surface times `ℝ^{dp}`, with a vector of `ℝ^d` for each incoming
circle. -/
def connectionBlocks : EquivariantMap (Fin (m + 1) → G)
    (Suspended (Fin (m + 1) → G) (SurfaceConnection G g p m) (d * p))
    (SuspendedConnection G g p m d) :=
  ⟨⟨fun y => (y.1, WithTrivialAction.mk (vectorBlocks d p y.2.out)),
    continuous_fst.prodMk ((vectorBlocks d p).continuous.comp continuous_snd)⟩, fun _ _ => rfl⟩

/-- It is a homeomorphism. -/
theorem isHomeomorph_connectionBlocks : IsHomeomorph (connectionBlocks G g p m d).1 :=
  IsHomeomorph.id.prodMap (vectorBlocks d p).isHomeomorph

/-- The normal space is a topological group. -/
theorem isTopologicalAddGroup_sourceNormal : IsTopologicalAddGroup (SourceNormal G g p m d) :=
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : IsTopologicalAddGroup (AdjointSpace G) :=
    inferInstanceAs (IsTopologicalAddGroup (adjointSubspace G))
  inferInstanceAs (IsTopologicalAddGroup ((SurfaceSlot g p m → MatrixConj G) × AdjointSpace G ×
    ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))))

/-- Multiplication by real numbers is continuous on it. -/
theorem continuousSMul_sourceNormal : ContinuousSMul ℝ (SourceNormal G g p m d) :=
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : ContinuousSMul ℝ (AdjointSpace G) := inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))
  inferInstanceAs (ContinuousSMul ℝ ((SurfaceSlot g p m → MatrixConj G) × AdjointSpace G ×
    ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))))

attribute [local instance] isTopologicalAddGroup_sourceNormal continuousSMul_sourceNormal

/-- A tubular embedding of a surface lies over the restriction to the outgoing circles. -/
theorem IsSurfaceTube.zero {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1}
    (h : IsSurfaceTube π j hj) (x t) :
    (((circlesMap G d (m + 1)).symm (isHomeomorph_circlesMap G d (m + 1))).1
      (j.1 ((connectionBlocks G g p m d).1 (x, t), 0)).1).1 =
        (SurfaceConnection.outMap G g p m).1 x := by
  obtain ⟨-, -, f, f₀, -, -, -, h⟩ := h
  obtain ⟨h₀, h₁, -⟩ := h ((connectionBlocks G g p m d).1 (x, t), 0)
  have hc (z : CirclePower G d (m + 1)) (i : Fin (m + 1)) :
      (((circlesMap G d (m + 1)).symm (isHomeomorph_circlesMap G d (m + 1))).1 z).1 i = (z i).1 :=
    congrArg (fun w : CirclePower G d (m + 1) => (w i).1)
      (((isHomeomorph_circlesMap G d (m + 1)).homeomorph _).apply_symm_apply z)
  refine funext fun i => (hc _ i).trans ?_
  induction i using Fin.cases with
  | zero =>
    refine Subtype.ext (Subtype.ext (h₀.trans ?_))
    have h0 : f₀ 0 • (0 : Matrix n n ℂ) = 0 := smul_zero _
    exact (congrArg (fun A => toMatrix G x.headHolonomy * NormedSpace.exp A) h0).trans
      ((congrArg _ NormedSpace.exp_zero).trans (mul_one _))
  | succ k => exact h₁ k

/-- **The `K`-orientation of the restriction** of flat connections to the outgoing circles, by a
tubular embedding and spinors of the normal spaces. -/
def NormalSpinors.orientation [CompactSpace G] (O : NormalSpinors G g p m d)
    {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1}
    (h : IsSurfaceTube π j hj) : KOrientation (SurfaceConnection.outMap G g p m) (d * p)
    (d * (m + 1)) :=
  KOrientation.ofTube O.source O.target (isHomeomorph_circlesMap G d (m + 1))
    isHomeomorph_connectionBlocks hj h.zero

end KTheory.ConjugationTwisting
