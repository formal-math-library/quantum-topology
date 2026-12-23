/-
Two exact submanifolds and structures that an exact form tames on a compact set.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.BoundedDiscs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Target
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExactTaming

/-!
# Exact pairs

The setting of exact Floer theory for the strips with values in one compact set.  Nothing is assumed
about the other strips, so that the compact set may be smaller than the part of the manifold that
the holomorphic discs meet.

## Main definitions

* `SeidelSmith.IsExactPair Tα Tβ J e θ gα gβ K`: the setting.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Tα Tβ K : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ}

/-- The subsets `Tα` and `Tβ` are closed submanifolds of half the dimension that meet transversely
in finitely many points, the closed embedding `e` leads to a normed space, and the path `J` is
tamed, on the compact set `K` by the exterior derivative of `θ`, which restricts to the two
submanifolds as the differentials of `gα` and `gβ`. -/
structure IsExactPair (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (e : X → W)
    (θ : W → W →L[ℝ] ℝ) (gα gβ : W → ℝ) (K : Set X) : Prop
    extends IsExactTaming Tβ Tα J e θ gβ gα K where
  straight : IsStraightPair (d := d) Tα Tβ
  tamedPath : IsTamedPath Tα Tβ J
  isStripTarget : IsStripTarget (E := Fin d → ℂ) Tβ Tα e

/-- Confined pairs are exact. -/
theorem IsConfinedPair.isExactPair (h : IsConfinedPair Tα Tβ J e θ gα gβ K) :
    IsExactPair Tα Tβ J e θ gα gβ K where
  contMDiff := h.contMDiff
  contDiff_form := h.contDiff_form
  contDiff_zero := h.contDiff_snd
  contDiff_one := h.contDiff_fst
  isPrimitiveOn_zero := h.isPrimitiveOn_snd
  isPrimitiveOn_one := h.isPrimitiveOn_fst
  isCompact := h.isCompact
  taming_pos := h.taming_pos
  straight := h.straight
  tamedPath := h.tamedPath
  isStripTarget := h.isStripTarget

/-- The exact form need not come from the space in which the manifold is embedded. -/
theorem IsExactTaming.isExactPair (h : IsExactTaming Tβ Tα J e θ gβ gα K)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) {f : X → V}
    (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα f) :
    IsExactPair Tα Tβ J (fun x => (e x, f x)) (formOnFst θ V) (gα ∘ Prod.fst) (gβ ∘ Prod.fst)
      K where
  toIsExactTaming := h.prodMk T.contMDiff
  straight := hT
  tamedPath := hJ
  isStripTarget := by
    refine hT.isStripTarget T.isClosed_one T.isClosed_zero (inter_comm Tβ Tα ▸ T.finite_inter)
      (h.contMDiff.prodMk_space T.contMDiff) ?_ fun x v w hvw => T.injective_mfderiv x ?_
    · exact (Homeomorph.prodComm V W).isClosedEmbedding.comp
        (isClosedEmbedding_prodMk T.isClosedEmbedding h.contMDiff.continuous)
    · have hd := fun a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x => derivAt_prodMk
        ((h.contMDiff x).mdifferentiableAt (by simp))
        ((T.contMDiff x).mdifferentiableAt (by simp)) a
      exact congrArg Prod.snd ((hd v).symm.trans (hvw.trans (hd w)))

namespace IsExactPair

variable (h : IsExactPair Tα Tβ J e θ gα gβ K)

include h

theorem isClosedEmbedding : Topology.IsClosedEmbedding e := h.isStripTarget.isClosedEmbedding

theorem finite_inter : (Tα ∩ Tβ).Finite := inter_comm Tβ Tα ▸ h.isStripTarget.finite_inter

end IsExactPair

end SeidelSmith
