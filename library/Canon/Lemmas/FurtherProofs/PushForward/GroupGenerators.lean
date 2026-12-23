/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.UnitClass
import Canon.Lemmas.FurtherProofs.PushForward.ThomPower

/-!
# Products of Thom classes for a simply connected compact group

The product of a Thom class with a free generator of the classes of functions on a representation is
a free generator, in either order.  So are the restrictions to the group of the products of Thom
classes for a larger group.

## Main results

* `KTheory.IsFreeGenerator.mul_thomClass_group`, `KTheory.IsFreeGenerator.thomClass_mul`: products.
* `KTheory.isFreeGenerator_along`: restrictions of products.
-/

noncomputable section

open Topology LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

namespace KTheory

open CompactOperatorBundle LieStrata

/-- Maps of algebras from the operators of the line are determined. -/
theorem algHom_operators_ext {A : Type*} [Semiring A] [Algebra ℂ A] (f g : (ℂ →L[ℂ] ℂ) →ₐ[ℂ] A) :
    f = g :=
  AlgHom.ext fun T => by
    have h : T = algebraMap ℂ (ℂ →L[ℂ] ℂ) (T 1) :=
      ContinuousLinearMap.ext_ring (by simp [Algebra.algebraMap_eq_smul_one])
    rw [h, f.commutes, g.commutes]

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {X V : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} {S : SpinorModule G V q} {u₁ : ScalarK G X}

/-- **Products of free generators with the Thom class** are free generators. -/
theorem IsFreeGenerator.mul_thomClass_group
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hu₁ : IsFreeGenerator u₁)
    {u : ScalarK G (X × V)} (hu : (trivialPairing G X V).IsProduct u₁ S.thomClass u) :
    IsFreeGenerator u := by
  classical
  obtain ⟨_, _, _, _, _, -, -, hF⟩ := exists_isCompactFrame hG
  obtain ⟨C, hC, hL⟩ := hF.exists_coherentStates
  have hS := S.isClosedEmbedding_clifford
  have := hS.isInducing.topologicalAddGroup S.clifford
  have := hS.isInducing.continuousSMul continuous_id fun {c v} => map_smul S.clifford c v
  have := S.finiteDimensional
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
  refine hu₁.of_isProduct_thomClass (fun f z => existsUnique_isThomImage _ f S
    (SpinorModule.thomHom_bijective_of_range (m := 1) (T := hF.torusGroup)
      (ι := (Matrix.unitaryGroup n ℂ).subtype.comp G.subtype)
      (continuous_subtype_val.comp continuous_subtype_val) toMatrix_injective
      hF.isCompact_torusGroup.isClosed (isConnected_range hF.continuous_torusElement).isPreconnected
      (fun s hs t ht => hF.commute_of_mem_torusGroup hs ht) hC (fun g hg => ?_) Finset.univ
      (MonoidHom.pi fun _ => MonoidHom.id G) (continuous_pi fun _ => continuous_id)
      (fun _ _ h => congrFun h 0) (fun u => ?_) S _) z) hu
  · obtain ⟨x, rfl⟩ := hL g hg
    exact hF.torusElement_mem x
  · exact iff_of_true ⟨u 0, funext fun i => congrArg u (Subsingleton.elim 0 i)⟩ (by simp)

-- The pairing of functions is transported along the exchange of the factors.
set_option maxHeartbeats 400000 in
/-- **Products of the Thom class with free generators** are free generators. -/
theorem IsFreeGenerator.thomClass_mul
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hu₁ : IsFreeGenerator u₁)
    {u : ScalarK G (V × X)} (hu : (trivialPairing G V X).IsProduct S.thomClass u₁ u) :
    IsFreeGenerator u := by
  let e : EquivariantMap G (V × X) (X × V) := ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl⟩
  let e' : EquivariantMap G (X × V) (V × X) := ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl⟩
  have he : IsOpenEmbedding e.1 := (Homeomorph.prodComm V X).isOpenEmbedding
  have he' : IsOpenEmbedding e'.1 := (Homeomorph.prodComm X V).isOpenEmbedding
  refine .of_scalarPush he he' (fun _ => rfl) (hu₁.mul_thomClass_group hG (S := S) ?_)
  have hid : ∀ {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
      IsBundleMap (trivialTwisting G Y ℂ) (trivialTwisting G Y ℂ) id id := fun {Y} _ _ _ =>
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let μ := (trivialPairing G V X).exchange (f' := e') fun _ _ => rfl
  have h : μ.IsProduct u₁ S.thomClass u := hu.comm (fun _ _ => rfl) rfl rfl
  have := subsingleton_frame_complex
  have h' := h.push (μ' := trivialPairing G X V) hid hid (isBundleMap_scalar e) IsOpenEmbedding.id
    IsOpenEmbedding.id he (algHom_operators_ext _ _) (algHom_operators_ext _ _)
    (fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)) IsHomeomorph.id fun _ => rfl
  rwa [push_id, push_id] at h'

/-- **Restrictions of products of Thom classes** for another group are free generators. -/
theorem isFreeGenerator_along (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {Γ V₁ V₂ : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V₁] [Module ℝ V₁]
    [TopologicalSpace V₁] [T2Space V₁] [MulAction Γ V₁] [ContinuousSMul Γ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] [TopologicalSpace V₂] [T2Space V₂] [MulAction Γ V₂] [ContinuousSMul Γ V₂]
    {q₁ : V₁ → ℝ} {q₂ : V₂ → ℝ}
    (S₁ : SpinorModule Γ V₁ q₁) (S₂ : SpinorModule Γ V₂ q₂) (ψ : G →ₜ* Γ)
    {u : ScalarK Γ (V₁ × V₂)}
    (hu : (trivialPairing Γ V₁ V₂).IsProduct S₁.thomClass S₂.thomClass u) :
    IsFreeGenerator (scalarPull (W := Along ψ (V₁ × V₂)) (v := Along.out) (map_continuous ψ)
      isProperMap_id (fun _ _ => rfl) u) := by
  let e : EquivariantMap G (Along ψ (V₁ × V₂)) (Along ψ V₁ × Along ψ V₂) :=
    ⟨⟨fun v => (Along.mk ψ v.out.1, Along.mk ψ v.out.2), continuous_id⟩, fun _ _ => rfl⟩
  let e' : EquivariantMap G (Along ψ V₁ × Along ψ V₂) (Along ψ (V₁ × V₂)) :=
    ⟨⟨fun v => Along.mk ψ (v.1.out, v.2.out), continuous_id⟩, fun _ _ => rfl⟩
  have he : IsHomeomorph e.1 := IsHomeomorph.id
  have he' : IsHomeomorph e'.1 := IsHomeomorph.id
  refine .of_scalarPush he.isOpenEmbedding he'.isOpenEmbedding (fun _ => rfl) ?_
  have h := isProduct_scalarPull (W := Along ψ V₁) (v := Along.out) (W' := Along ψ V₂)
    (v' := Along.out) (map_continuous ψ) isProperMap_id (fun _ _ => rfl) isProperMap_id
      (fun _ _ => rfl) hu
  rw [S₁.scalarPull_thomClass, S₂.scalarPull_thomClass] at h
  have h' := ((S₁.along ψ).isFreeGenerator_thomClass_of_isSimplyConnected hG).mul_thomClass_group
    hG h
  let w : Along ψ V₁ × Along ψ V₂ → V₁ × V₂ := Prod.map Along.out Along.out
  have hw : IsProperMap w := .prodMap isProperMap_id isProperMap_id
  have hwk : ∀ (k : G) z, w (k • z) = ψ.toMonoidHom k • w z := fun _ _ => rfl
  have he₁ := scalarPull_scalarPull (X := Along ψ (V₁ × V₂)) (y := Along.out) (map_continuous ψ) hw
    hwk (χ := MonoidHom.id G) continuous_id he.isClosedEmbedding.isProperMap e.2 (map_continuous ψ)
    isProperMap_id (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) u
  exact ((congrArg (scalarPush e he.isOpenEmbedding) he₁).symm.trans
    (scalarPush_scalarPull he (scalarPull (map_continuous ψ) hw hwk u))).symm ▸ h'

end KTheory
