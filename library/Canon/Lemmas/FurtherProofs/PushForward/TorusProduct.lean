/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedPoints
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull
import Canon.Lemmas.FurtherProofs.PushForward.RepAction
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples

/-!
# Products of classes of functions on fixed vectors

The exterior product of two classes of functions is pulled back to a commutative group, to a product
of a space with the vectors that an element of the group fixes.

## Main results

* `KTheory.exists_isProduct_fixedVectors`: it is the product of the pulled back classes.
-/

noncomputable section

namespace KTheory

open CompactOperatorBundle

variable {K G Γ Λ A U : Type} [Group K] [IsMulCommutative K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [Group G] [TopologicalSpace G] [Group Γ]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TopologicalSpace Λ] [MulAction K Λ] [ContinuousSMul K Λ]
  [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [T2Space U] [DistribMulAction Γ U]
  [SMulCommClass Γ ℝ U] [ContinuousSMul Γ U] {φ : G →ₜ* Γ} {χ : K →ₜ* G} {t : K}

/-- **The restriction of a product of classes of functions** to a subgroup and to fixed vectors. -/
theorem exists_isProduct_fixedVectors {s : ScalarK G A} {b : ScalarK K Λ}
    (hb : b ∈ (trivialTwisting K Λ ℂ).twistedK) {a : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))}
    {δ : Λ → A} (hδ : IsProperMap δ)
    (hδk : ∀ (k : K) v, δ (k • v) = χ.toMonoidHom k • δ v)
    (hab : scalarPull (ψ := χ.toMonoidHom) (map_continuous χ) hδ hδk s = repAct a b)
    {u : ScalarK Γ U} (hu : u ∈ (trivialTwisting Γ U ℂ).twistedK) {u₂ : ScalarK G (A × Along φ U)}
    (hu₂ : (trivialPairing G A (Along φ U)).IsProduct s (scalarPull (ψ := φ.toMonoidHom)
      (W := Along φ U) (v := Along.out) (map_continuous φ) isProperMap_id (fun _ _ => rfl) u) u₂)
    {w : Λ × fixedVectors U (φ.comp χ).toMonoidHom t → A × Along φ U} (hw : IsProperMap w)
    (hwk : ∀ (k : K) z, w (k • z) = χ.toMonoidHom k • w z)
    (hwv : ∀ z, w z = (δ z.1, Along.mk φ z.2.1)) (c : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))) :
    ∃ y : ScalarK K (Λ × fixedVectors U (φ.comp χ).toMonoidHom t),
      (trivialPairing K Λ (fixedVectors U (φ.comp χ).toMonoidHom t)).IsProduct b
        (repAct c (scalarPull (ψ := (φ.comp χ).toMonoidHom) (map_continuous (φ.comp χ))
          (v := Subtype.val) (isProperMap_fixedVectors _ t) (fun _ _ => rfl) u)) y ∧
      repAct c (scalarPull (ψ := χ.toMonoidHom) (map_continuous χ) hw hwk u₂) = repAct a y := by
  obtain rfl : w = Prod.map δ fun z => Along.mk φ z.1 := funext hwv
  have hf := isProperMap_fixedVectors (V := U) (φ.comp χ).toMonoidHom t
  have h := (congrArg₂ (fun y z => (trivialPairing K Λ _).IsProduct y z (scalarPull
    (ψ := χ.toMonoidHom) (map_continuous χ) hw hwk u₂)) hab (scalarPull_scalarPull (W := Along φ U)
    (v := Along.out) (map_continuous φ) isProperMap_id (fun _ _ => rfl) (map_continuous χ)
    (w := fun z : fixedVectors U (φ.comp χ).toMonoidHom t => Along.mk φ z.1) hf (fun _ _ => rfl)
    (map_continuous (φ.comp χ)) hf (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) u)).mp
    (isProduct_scalarPull (V' := Along φ U) (map_continuous χ) hδ hδk hf (fun _ _ => rfl) hu₂)
  have hc := repAct_mem_twistedK (scalarPull_mem_twistedK (map_continuous (φ.comp χ)) hf
    (fun _ _ => rfl) hu) c
  obtain ⟨y, hy, -⟩ := (trivialPairing K Λ _).existsUnique_isProduct IsHomeomorph.id hb hc
  refine ⟨y, hy, ((trivialPairing K Λ _).existsUnique_isProduct IsHomeomorph.id
    (repAct_mem_twistedK hb a) hc).unique ?_ (hy.repAct a)⟩
  have h' := h.repAct_repAct (repOne K) c
  rwa [repAct_repOne, repAct_repOne] at h'

end KTheory
