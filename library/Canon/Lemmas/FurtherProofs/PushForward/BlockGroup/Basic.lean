/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PowerSystem
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.ProductSpinors

/-!
# The circles of a power of a group

The power `G^k` of a compact group of unitary matrices is the group of block diagonal matrices with
`k` blocks in `G`.  With suspensions, the space on which it acts by conjugation is the space of flat
connections on `k` circles.

## Main definitions

* `FurtherProofs.PushForward.blockCircles`: the homeomorphism.
-/

noncomputable section

open KTheory QuantisationTheory.SurfaceCorrespondence
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  [CompactSpace G]

/-- A suspended point of the group of block diagonal matrices is a tuple of suspended points. -/
def blockCircles (d k : ℕ) :
    Suspended (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k))) (k * d) ≃ₜ
      CirclePower G d k where
  toFun q i := (Conjugation.mk ((blockEquiv G (Fin k)).symm q.1.out i),
    WithTrivialAction.mk (WithLp.toLp 2 fun a => q.2.out (finProdFinEquiv (i, a))))
  invFun x := (Conjugation.mk (blockEquiv G (Fin k) fun i => (x i).1.out),
    WithTrivialAction.mk (WithLp.toLp 2 fun a =>
      (x (finProdFinEquiv.symm a).1).2.out (finProdFinEquiv.symm a).2))
  left_inv q := Prod.ext ((blockEquiv G (Fin k)).apply_symm_apply q.1.out)
    (PiLp.ext fun a => congrArg (q.2.out : Fin (k * d) → ℝ) (finProdFinEquiv.apply_symm_apply a))
  right_inv x := funext fun i => Prod.ext
    (congrFun ((blockEquiv G (Fin k)).symm_apply_apply fun i => (x i).1.out) i)
    (PiLp.ext fun a => by
      change (x (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1).2.out
        (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2 = (x i).2.out a
      rw [Equiv.symm_apply_apply])
  continuous_toFun := continuous_pi fun i =>
    (((continuous_apply i).comp continuous_blockEquiv_symm).comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
        (PiLp.continuous_apply 2 _ _).comp continuous_snd))
  continuous_invFun := (continuous_blockEquiv.comp (continuous_pi fun i =>
      continuous_fst.comp (continuous_apply i))).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (PiLp.continuous_apply 2 _ _).comp (continuous_snd.comp (continuous_apply _))))

end FurtherProofs.PushForward
