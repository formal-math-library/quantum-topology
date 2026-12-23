/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.MapsAlong
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.Basic
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.MovedFrames

/-!
# The powers of a twisting on the group of block diagonal matrices

The `k`-th power of a twisting of a group acting on itself by conjugation is, on the group of block
diagonal matrices with `k` blocks, the suspension of a twisting of this group.

## Main definitions

* `FurtherProofs.PushForward.blockTwisting`: the twisting of the group of block diagonal matrices.

## Main results

* `FurtherProofs.PushForward.exists_isBundleMapAlong_blockTwisting`: its suspension is the power.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle
open QuantisationTheory.SurfaceCorrespondence
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  [CompactSpace G] (d k : ℕ)

/-- The blocks of a block diagonal matrix, a continuous homomorphism. -/
def blockParts : blockGroup G (Fin k) →ₜ* (Fin k → G) where
  toMonoidHom := (blockEquiv G (Fin k)).symm.toMonoidHom
  continuous_toFun := continuous_blockEquiv_symm

/-- A block diagonal matrix as a tuple of points with suspension coordinates zero. -/
def blockTuple : EquivariantMap (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k)))
    (Along (blockParts G k) (CirclePower G d k)) :=
  ⟨⟨fun u => Along.mk _ fun i => (Conjugation.mk ((blockEquiv G (Fin k)).symm u.out i), 0),
    continuous_pi fun i => ((continuous_apply i).comp continuous_blockEquiv_symm).prodMk
      continuous_const⟩, fun g u => funext fun i => Prod.ext (congrFun
        (((blockEquiv G (Fin k)).symm.map_mul (g * u.out) g⁻¹).trans
          (congrArg₂ (· * ·) (map_mul _ g u.out) (map_inv _ g))) i) rfl⟩

variable {G d} {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)

/-- **The twisting of the group of block diagonal matrices** that a power of a twisting gives at
the suspension coordinates zero. -/
def blockTwisting : CompactOperatorBundle (blockGroup G (Fin k))
    (Conjugation (blockGroup G (Fin k))) K
      (((T.twisting k).along (blockParts G k)).PullbackFrames (blockTuple G d k)) :=
  ((T.twisting k).along (blockParts G k)).pullback (blockTuple G d k)

/-- Its suspension is the power. -/
theorem exists_isBundleMapAlong_blockTwisting :
    ∃ F : (blockTwisting k T).PullbackFrames (EquivariantMap.fst : EquivariantMap
        (blockGroup G (Fin k))
        (Suspended (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k))) (k * d)) _) →
          T.Frames k,
      IsBundleMapAlong (blockEquiv G (Fin k)).symm.toMonoidHom
        ((blockTwisting k T).suspension (k * d)) (T.twisting k) (blockCircles G d k) F := by
  obtain ⟨M, hM, hMp, hMa, hMg⟩ := T.exists_movedFrame k
  refine ⟨fun q => M (q.1.2.1.2, fun i => (blockCircles G d k q.1.1 i).2), ?_, fun q => ?_,
    fun q u => hMa _ _ u, fun g q => hMg _ _ _⟩
  · exact hM.comp ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))).prodMk (continuous_pi fun i =>
        continuous_snd.comp ((continuous_apply i).comp ((blockCircles G d k).continuous.comp
          (continuous_fst.comp continuous_subtype_val)))))
  · funext i
    refine (hMp _ _ i).trans (Prod.ext ?_ rfl)
    refine (congrArg Prod.fst (congrFun q.1.2.2 i)).symm.trans ?_
    exact congrArg (fun u => Conjugation.mk ((blockEquiv G (Fin k)).symm (Conjugation.out u) i))
      q.2.symm

end FurtherProofs.PushForward
