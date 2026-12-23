/-
Coordinates of a block and of the rest.
-/
import Canon.Lemmas.Jacobi.Invariance.Coordinates
import Canon.Lemmas.Jacobi.Invariance.InsertBlock

/-!
# Coordinates of a block and of the rest

A renaming of the vertices in two parts splits the configurations into those of the parts,
keeping the volume.

## Main definitions

* `Jacobi.Invariance.sumHalfEdge`: the half-edges of the two parts.
* `Jacobi.Invariance.blockPart`, `Jacobi.Invariance.restPart`: the two parts of a configuration.
* `Jacobi.Invariance.splitConfig`: the configurations as pairs.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory

noncomputable section

namespace Jacobi.Invariance

open Diagram TangleDiagram
open Convergence (Config configBasis)

variable {t s t₁ t₂ k s₂ : ℕ} (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s)

/-- The half-edges of two parts. -/
def sumHalfEdge :
    HalfEdge (Fin t₁) (Fin k) ⊕ HalfEdge (Fin t₂) (Fin s₂) ≃ HalfEdge (Fin t) (Fin s) :=
  (sumEquiv (Fin t₁) (Fin t₂) (Fin k) (Fin s₂)).trans (halfEdgeEquiv e b)

theorem vertexOf_sumHalfEdge_inl (y : HalfEdge (Fin t₁) (Fin k)) :
    vertexOf (sumHalfEdge e b (Sum.inl y)) =
      Sum.map e b (Sum.map Sum.inl Sum.inl (vertexOf y)) := by
  rw [sumHalfEdge, Equiv.trans_apply, vertexOf_halfEdgeEquiv, vertexOf_sumEquiv_inl]

theorem vertexOf_sumHalfEdge_inr (y : HalfEdge (Fin t₂) (Fin s₂)) :
    vertexOf (sumHalfEdge e b (Sum.inr y)) =
      Sum.map e b (Sum.map Sum.inr Sum.inr (vertexOf y)) := by
  rw [sumHalfEdge, Equiv.trans_apply, vertexOf_halfEdgeEquiv, vertexOf_sumEquiv_inr]

theorem insertBlock_pair_inl (D₁ : Diagram (Fin t₁) (Fin k)) (D₂ : Diagram (Fin t₂) (Fin s₂))
    (y : HalfEdge (Fin t₁) (Fin k)) :
    (insertBlock e b D₁ D₂).pair (sumHalfEdge e b (Sum.inl y)) =
      sumHalfEdge e b (Sum.inl (D₁.pair y)) := by
  rw [sumHalfEdge, Equiv.trans_apply, insertBlock, map_pair_apply, sum_pair_inl, Equiv.trans_apply]

theorem insertBlock_pair_inr (D₁ : Diagram (Fin t₁) (Fin k)) (D₂ : Diagram (Fin t₂) (Fin s₂))
    (y : HalfEdge (Fin t₂) (Fin s₂)) :
    (insertBlock e b D₁ D₂).pair (sumHalfEdge e b (Sum.inr y)) =
      sumHalfEdge e b (Sum.inr (D₂.pair y)) := by
  rw [sumHalfEdge, Equiv.trans_apply, insertBlock, map_pair_apply, sum_pair_inr, Equiv.trans_apply]

/-- The block part of a configuration. -/
def blockPart : Config t s →L[ℝ] Config t₁ k :=
  configVec.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
      (sumHalfEdge e b (Sum.inl a))).comp configVec.toContinuousLinearMap)

/-- The other part of a configuration. -/
def restPart : Config t s →L[ℝ] Config t₂ s₂ :=
  configVec.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
      (sumHalfEdge e b (Sum.inr a))).comp configVec.toContinuousLinearMap)

theorem configVec_blockPart (c : Config t s) (a : HalfEdge (Fin t₁) (Fin k)) :
    configVec (blockPart e b c) a = configVec c (sumHalfEdge e b (Sum.inl a)) := by
  simp [blockPart]

theorem configVec_restPart (c : Config t s) (a : HalfEdge (Fin t₂) (Fin s₂)) :
    configVec (restPart e b c) a = configVec c (sumHalfEdge e b (Sum.inr a)) := by
  simp [restPart]

@[simp]
theorem blockPart_fst (c : Config t s) (i : Fin k) :
    (blockPart e b c).1 i = c.1 (b (Sum.inl i)) :=
  (configVec_inr (blockPart e b c) i).symm.trans (configVec_blockPart e b c (Sum.inr i))

@[simp]
theorem blockPart_snd (c : Config t s) (v : Fin t₁) :
    (blockPart e b c).2 v = c.2 (e (Sum.inl v)) := by
  ext i
  exact (configVec_inl (blockPart e b c) v i).symm.trans
    (configVec_blockPart e b c (Sum.inl (v, i)))

@[simp]
theorem restPart_fst (c : Config t s) (i : Fin s₂) :
    (restPart e b c).1 i = c.1 (b (Sum.inr i)) :=
  (configVec_inr (restPart e b c) i).symm.trans (configVec_restPart e b c (Sum.inr i))

@[simp]
theorem restPart_snd (c : Config t s) (v : Fin t₂) :
    (restPart e b c).2 v = c.2 (e (Sum.inr v)) := by
  ext i
  exact (configVec_inl (restPart e b c) v i).symm.trans
    (configVec_restPart e b c (Sum.inl (v, i)))

/-- The basis vectors of the block. -/
theorem blockPart_configBasis_inl (a : HalfEdge (Fin t₁) (Fin k)) :
    blockPart e b (configBasis (sumHalfEdge e b (Sum.inl a))) = configBasis a := by
  refine configVec.injective (funext fun y => ?_)
  rw [configVec_blockPart, configVec_configBasis, configVec_configBasis]
  simp [Pi.single_apply]

theorem blockPart_configBasis_inr (a : HalfEdge (Fin t₂) (Fin s₂)) :
    blockPart e b (configBasis (sumHalfEdge e b (Sum.inr a))) = 0 := by
  refine configVec.injective (funext fun y => ?_)
  rw [configVec_blockPart, configVec_configBasis]
  simp

/-- The basis vectors of the rest. -/
theorem restPart_configBasis_inr (a : HalfEdge (Fin t₂) (Fin s₂)) :
    restPart e b (configBasis (sumHalfEdge e b (Sum.inr a))) = configBasis a := by
  refine configVec.injective (funext fun y => ?_)
  rw [configVec_restPart, configVec_configBasis, configVec_configBasis]
  simp [Pi.single_apply]

/-- The configurations as pairs of the two parts. -/
def splitConfig : Config t s ≃ᵐ Config t₁ k × Config t₂ s₂ :=
  ((configVec.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (sumHalfEdge e b).symm)).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)).trans
    (MeasurableEquiv.prodCongr configVec.symm.toHomeomorph.toMeasurableEquiv
      configVec.symm.toHomeomorph.toMeasurableEquiv)

theorem splitConfig_apply (c : Config t s) :
    splitConfig e b c = (blockPart e b c, restPart e b c) := by
  refine Prod.ext (configVec.injective (funext fun a => ?_))
    (configVec.injective (funext fun a => ?_))
  · rw [configVec_blockPart]
    show configVec (configVec.symm (fun a => (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      (sumHalfEdge e b).symm) (configVec c) (Sum.inl a))) a = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · rw [configVec_restPart]
    show configVec (configVec.symm (fun a => (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      (sumHalfEdge e b).symm) (configVec c) (Sum.inr a))) a = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Splitting keeps the volume. -/
theorem measurePreserving_splitConfig :
    MeasurePreserving (splitConfig e b) := by
  have h : ∀ {t s : ℕ}, MeasurePreserving
      ((configVec (t := t) (s := s)).symm.toHomeomorph.toMeasurableEquiv) :=
    fun {t s} => (measurePreserving_configVec (t := t) (s := s)).symm
      configVec.toHomeomorph.toMeasurableEquiv
  exact ((measurePreserving_configVec.trans (volume_measurePreserving_piCongrLeft (fun _ => ℝ)
    (sumHalfEdge e b).symm)).trans (volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ)).trans
    (h.prod h)

end Jacobi.Invariance
