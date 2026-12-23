/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube
import Canon.Lemmas.KTheory.FHT.ExpWitness
import Canon.Lemmas.FurtherProofs.PushForward.PointFrames

/-!
# Tubes of a surface around its connections without incoming holonomy

The exponential of a small ball of the Lie algebra times the suspension coordinates is a tube around
the unit of each circle.  On the incoming circles of a surface it fills a connection without
holonomy there to a nearby one, and so a tubular embedding of the surface is one of its connections
without incoming circles.

## Main definitions

* `KTheory.ConjugationTwisting.circlesTube`: the tube around the units of `k` circles.
* `KTheory.ConjugationTwisting.fillIncoming`: connections with small incoming holonomies.
* `KTheory.ConjugationTwisting.surfaceTube`: the embedding of the connections without incoming
  circles.
* `KTheory.ConjugationTwisting.outgoingTube`: the tube around the units of the outgoing circles.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {g p m d : ℕ}

variable (G d) in
/-- The exponentials of the Lie algebra, squeezed into the ball of radius `ε`, times `ℝ^d`, on each
of `k` circles. -/
def circlesTube (ε : ℝ) (k : ℕ) :
    EquivariantMap (Fin k → G) (Fin k → ThomSpace G d) (CirclePower G d k) :=
  ⟨⟨fun v i => (Conjugation.mk (expGroup (squeeze ε (liePoint (v i).1))), (v i).2),
    continuous_pi fun i => (continuous_expGroup.comp (continuous_squeeze.comp
      (continuous_fst.comp (continuous_apply i)))).prodMk
        (continuous_snd.comp (continuous_apply i))⟩,
    fun u v => funext fun i => Prod.ext
      ((congrArg (fun A : AdjointSpace G => Conjugation.mk (expGroup (liePoint A)))
        (adjointPoint_squeeze_smul ε (u i) (v i).1)).trans (mk_expGroup_smul (u i) _)) rfl⟩

variable (G g p m d) in
/-- The tubes around the units of the incoming circles, moved at the first base point. -/
abbrev IncomingTube : Type :=
  Along (powerHom G fun _ : Fin p => (0 : Fin (m + 1))) (Fin p → ThomSpace G d)

/-- A connection without incoming circles as one whose incoming holonomies are small. -/
def fillIncoming (ε : ℝ) : EquivariantMap (Fin (m + 1) → G)
    (SurfaceConnection G g 0 m × IncomingTube G p m d) (SuspendedConnection G g p m d) :=
  ⟨⟨fun q => ((Sum.elim (fun h => q.1.transport (.inl h))
        (Sum.elim (fun i => ((circlesTube G d ε p).1 q.2.out i).1.out)
          fun k => q.1.transport (.inr (.inr k))), q.1.tailHolonomy),
      WithTrivialAction.mk fun i => (q.2.out i).2.out), by
    have ht : ∀ s, Continuous fun q : SurfaceConnection G g 0 m × IncomingTube G p m d =>
        q.1.transport s := fun s => (continuous_apply s).comp (continuous_fst.comp continuous_fst)
    have hv : Continuous fun q : SurfaceConnection G g 0 m × IncomingTube G p m d => q.2.out :=
      continuous_snd
    refine ((continuous_pi fun s => ?_).prodMk (continuous_snd.comp continuous_fst)).prodMk
      (continuous_pi fun i => continuous_snd.comp ((continuous_apply i).comp hv))
    rcases s with h | i | k
    · exact ht _
    · exact continuous_fst.comp ((continuous_apply i).comp
        ((circlesTube G d ε p).1.continuous.comp hv))
    · exact ht _⟩, fun u q => by
    refine Prod.ext (Prod.ext (funext fun s => ?_) rfl) rfl
    rcases s with h | i | k
    · rfl
    · exact congrArg Prod.fst
        (congrFun ((circlesTube G d ε p).2 (powerHom G (fun _ => (0 : Fin (m + 1))) u) q.2.out) i)
    · rfl⟩

variable (p) in
/-- A tubular embedding of a surface on the connections with small incoming holonomies. -/
def surfaceTube (ε : ℝ) (j : EquivariantMap (Fin (m + 1) → G)
      (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)) :
    EquivariantMap (Fin (m + 1) → G)
      (SurfaceConnection G g 0 m × IncomingTube G p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d) :=
  j.compMap ⟨⟨fun q => ((fillIncoming ε).1 (q.1, q.2.1), q.2.2),
    ((fillIncoming ε).1.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩,
    fun u q => Prod.ext ((fillIncoming ε).2 u (q.1, q.2.1)) rfl⟩

variable (G g p m d) in
/-- The tube around the units of the outgoing circles, times the thickening of the target. -/
def outgoingTube (ε : ℝ) : EquivariantMap (Fin (m + 1) → G)
    ((Fin (m + 1) → ThomSpace G d) × TargetNormal G g p m d)
    (CirclePower G d (m + 1) × TargetNormal G g p m d) :=
  (circlesTube G d ε (m + 1)).prodMap ⟨ContinuousMap.id _, fun _ _ => rfl⟩

end KTheory.ConjugationTwisting
