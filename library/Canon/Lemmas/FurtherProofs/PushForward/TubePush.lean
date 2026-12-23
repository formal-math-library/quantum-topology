/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.StagePush
import Canon.Lemmas.FurtherProofs.PushForward.TubeActions

/-!
# The tubes around the units of the circles of a surface

The connections with small incoming holonomies are an open part.  A class on the outgoing circles
that comes from functions near the units has a Thom image that does.

## Main results

* `KTheory.ConjugationTwisting.incomingHomeomorph`: the holonomies of the incoming circles are free.
* `KTheory.ConjugationTwisting.isOpenEmbedding_fillIncoming`: small incoming holonomies.
* `KTheory.ConjugationTwisting.exists_isPush_outgoingTube`: the outgoing circles.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

variable (G g p m d) in
/-- A connection is given by the holonomies and suspensions of its incoming circles and a
connection without such circles. -/
def incomingHomeomorph :
    SurfaceConnection G g 0 m × CirclePower G d p ≃ₜ SuspendedConnection G g p m d where
  toFun q := ((Sum.elim (fun h => q.1.transport (.inl h)) (Sum.elim (fun i => (q.2 i).1.out)
      fun k => q.1.transport (.inr (.inr k))), q.1.tailHolonomy),
    WithTrivialAction.mk fun i => (q.2 i).2.out)
  invFun y := ((Sum.elim (fun h => y.1.transport (.inl h)) (Sum.elim (fun i => i.elim0)
      fun k => y.1.transport (.inr (.inr k))), y.1.tailHolonomy),
    fun i => (Conjugation.mk (y.1.transport (.inr (.inl i))), WithTrivialAction.mk (y.2.out i)))
  left_inv q := Prod.ext (Prod.ext (funext fun s => by
    rcases s with h | i | k
    exacts [rfl, i.elim0, rfl]) rfl) rfl
  right_inv y := Prod.ext (Prod.ext (funext fun s => by rcases s with h | i | k <;> rfl) rfl) rfl
  continuous_toFun := by
    have ht : ∀ s, Continuous fun q : SurfaceConnection G g 0 m × CirclePower G d p =>
        q.1.transport s := fun s => (continuous_apply s).comp (continuous_fst.comp continuous_fst)
    refine ((continuous_pi fun s => ?_).prodMk (continuous_snd.comp continuous_fst)).prodMk
      (continuous_pi fun i => continuous_snd.comp ((continuous_apply i).comp continuous_snd))
    rcases s with h | i | k
    exacts [ht _, continuous_fst.comp ((continuous_apply i).comp continuous_snd), ht _]
  continuous_invFun := by
    have ht : ∀ s, Continuous fun y : SuspendedConnection G g p m d => y.1.transport s := fun s =>
      (continuous_apply s).comp (continuous_fst.comp continuous_fst)
    refine ((continuous_pi fun s => ?_).prodMk (continuous_snd.comp continuous_fst)).prodMk
      (continuous_pi fun i => (ht _).prodMk ((continuous_apply i).comp continuous_snd))
    rcases s with h | i | k
    exacts [ht _, i.elim0, ht _]

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction tubeAction incomingTubeAction tubeSMul circlesSMul
  connectionSMul sourceSMul targetSMul incomingTubeSMul t2Space_connection continuousSMul_tube
  continuousSMul_incomingTube continuousSMul_circles continuousSMul_connection
  continuousSMul_source continuousSMul_target

variable [CompactSpace G] {ε : ℝ}

/-- The connections with small incoming holonomies are an open part. -/
theorem isOpenEmbedding_fillIncoming (hε : IsOpenEmbedding (circlesTube G d ε p).1) :
    IsOpenEmbedding (fillIncoming (G := G) (g := g) (p := p) (m := m) (d := d) ε).1 :=
  (incomingHomeomorph G g p m d).isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hε)

/-- This part consists of the connections with incoming holonomies in the tubes. -/
theorem mem_range_fillIncoming {y : SuspendedConnection G g p m d}
    (hy : ((tubeInMap (G := G) (g := g)).1 y).out ∈ Set.range (circlesTube G d ε p).1) :
    y ∈ Set.range (fillIncoming (G := G) (g := g) (p := p) (m := m) (d := d) ε).1 := by
  obtain ⟨v, hv⟩ := hy
  obtain ⟨⟨x, c⟩, rfl⟩ := (incomingHomeomorph G g p m d).surjective y
  exact ⟨(x, Along.mk _ v), congrArg (fun c => incomingHomeomorph G g p m d (x, c)) hv⟩

variable {H Q' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace Q'] [MulAction (Fin (m + 1) → G) Q']
  {τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) H Q'}

/-- **The Thom image of a class of the outgoing circles** comes from functions near their units if
the class does. -/
theorem exists_isPush_outgoingTube {hε : IsOpenEmbedding (circlesTube G d ε (m + 1)).1}
    {D : τ'.PointFrames (circlesTube G d ε (m + 1))}
    {u₀ : ScalarK (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d)}
    {y : equivariantK0 τ'.action} (hy : D.IsPush hε u₀ y)
    {S : SpinorModule (Fin (m + 1) → G) (TargetNormal G g p m d) targetForm}
    {z : equivariantK0 (τ'.pullback (compFst (V := TargetNormal G g p m d)
      (circlesId G d (m + 1)))).action}
    (hz : τ'.IsThomImage (circlesId G d (m + 1)) S
      (τ'.pullbackK0 (circlesId G d (m + 1)) isProperMap_id y) z)
    {u : ScalarK (Fin (m + 1) → G) ((Fin (m + 1) → ThomSpace G d) × TargetNormal G g p m d)}
    (hu : (trivialPairing (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d)
      (TargetNormal G g p m d)).IsProduct u₀ S.thomClass u) :
    ∃ (hJ : IsOpenEmbedding (outgoingTube G g p m d ε).1)
      (D' : (τ'.pullback (compFst (V := TargetNormal G g p m d)
        (circlesId G d (m + 1)))).PointFrames (outgoingTube G g p m d ε)), D'.IsPush hJ u z :=
  PointFrames.IsPush.exists_of_isThomImage hy (fun _ => rfl) hz hu fun _ => rfl

end KTheory.ConjugationTwisting
