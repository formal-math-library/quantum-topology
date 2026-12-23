/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.ConnectionFrames
import Canon.Lemmas.FurtherProofs.PushForward.FixedPoints
import Canon.Lemmas.FurtherProofs.PushForward.SurfaceSign

/-!
# Frames of a point over the connections of a surface

A tube of a surface around its connections without incoming circles lies over their outgoing
holonomies.  Frames of a point over the tube that a representation moves are therefore frames over
these connections.

## Main results

* `KTheory.ConjugationTwisting.IsSurfaceTube.connectionFrames`: the frames.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

open FurtherProofs.PushForward in
attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction tubeAction incomingTubeAction tubeSMul circlesSMul
  connectionSMul sourceSMul targetSMul incomingTubeSMul t2Space_connection continuousSMul_thom
  continuousSMul_tube continuousSMul_incomingTube continuousSMul_circles continuousSMul_connection
  continuousSMul_source continuousSMul_target

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {g p m d : ℕ} {H Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction (Fin (m + 1) → G) Q]
  {τ : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) H Q}

/-- A connection without incoming circles has the same first holonomy after the trivial filling. -/
private theorem headHolonomy_fillIncoming_zero (ε : ℝ) (c : SurfaceConnection G g 0 m) :
    ((fillIncoming (p := p) (d := d) ε).1 (c, 0)).1.headHolonomy = c.headHolonomy := by
  have h : ∀ i : Fin p, ((fillIncoming (p := p) (d := d) ε).1 (c, 0)).1.transport
      (.inr (.inl i)) = 1 := fun _ => expGroup_squeeze_zero
  have h1 : (List.ofFn fun i : Fin p => (((fillIncoming (p := p) (d := d) ε).1 (c, 0)).1.transport
      (.inr (.inl i)))⁻¹).prod = 1 := by simp [h]
  rw [SurfaceConnection.headHolonomy, h1, SurfaceConnection.headHolonomy]
  rfl

/-- The tube of a surface lies over the outgoing holonomies. -/
private theorem surfaceTube_fst {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1}
    (h : IsSurfaceTube π j hj) (ε : ℝ) (c : SurfaceConnection G g 0 m) :
    ((surfaceTube p ε j).1 (c, 0)).1 =
      fun i => ((SurfaceConnection.outMap _ _ _ _).1 c i, WithTrivialAction.mk 0) := by
  obtain ⟨-, -, f, f₀, -, -, -, hf⟩ := h
  obtain ⟨ha, hb, hc, -⟩ := hf ((fillIncoming ε).1 (c, 0), 0)
  refine funext fun i => Prod.ext ?_ (hc i)
  induction i using Fin.cases with
  | zero =>
    refine injective_toMatrix (ha.trans ?_)
    rw [headHolonomy_fillIncoming_zero]
    have h3 : (f₀ (0 : SourceNormal G g p m d).out.2.1 •
      (0 : SourceNormal G g p m d).out.2.1.out.out) = 0 := smul_zero _
    rw [h3, NormedSpace.exp_zero, mul_one]
    rfl
  | succ k => exact hb k

/-- **The frames of a point over a tube of a surface** are frames over its connections. -/
theorem IsSurfaceTube.connectionFrames {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1}
    (h : IsSurfaceTube π j hj) {ε : ℝ}
    {D : (τ.pullback (compFst (V := TargetNormal G g p m d)
      (circlesId G d (m + 1)))).PointFrames (surfaceTube p ε j)} {q : D.Frames}
    {ρ : (Fin (m + 1) → G) →* unitary (H →L[ℂ] H)} (hq : D.IsSplitting q ρ) :
    ConnectionFrames τ (fun c : SurfaceConnection G g 0 m => (D.frame (q, (c, 0))).1.2) ρ where
  continuous_frame := continuous_snd.comp (continuous_subtype_val.comp
    (D.isBundleMap.continuous_map.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
  proj_frame c := (D.frame (q, (c, 0))).2.symm.trans
    ((congrArg Prod.fst (D.isBundleMap.proj_map (q, (c, 0)))).trans (surfaceTube_fst h ε c))
  continuous_rep := hq.continuous_rep
  smul_frame u c := by
    have h1 : u • ((q, (c, 0)) : D.Frames × (SurfaceConnection G g 0 m ×
        IncomingTube G p m d × SourceNormal G g p m d)) =
        (D.twisting.prodSpace _).act (q, (u • c, 0)) (ρ u) :=
      Prod.ext (hq.smul_frame u) (Prod.ext rfl (Prod.ext
        (smul_zero (A := IncomingTube G p m d) u) (smul_zero (A := SourceNormal G g p m d) u)))
    have h2 := (D.isBundleMap.map_smul u (q, (c, 0))).symm.trans
      ((congrArg D.frame h1).trans (D.isBundleMap.map_act (q, (u • c, 0)) (ρ u)))
    exact congrArg (fun z => z.1.2) h2

end KTheory.ConjugationTwisting
