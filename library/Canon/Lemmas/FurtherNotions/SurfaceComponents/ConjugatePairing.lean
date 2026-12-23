/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.FurtherNotions.SurfaceComponents.Inner
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Universal

/-!
# Pairings in another tensor product

A unitary operator takes a tensor product of two Hilbert spaces to another one, and a pairing of
twistings to a pairing in that tensor product, with the same products of classes.

## Main results

* `FurtherNotions.SurfaceComponents.exists_pairing_tensor_eq`: **pairings in a given tensor product.**
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle Topology

namespace FurtherNotions.SurfaceComponents

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- **A pairing in another tensor product** `T`, to which the unitary operator `W` takes that of the
pairing. -/
def conjPairing (μ : Pairing τ₁ τ₂ τ f) {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤)
    (W : unitary (H →L[ℂ] H)) (hW : ∀ v w, (W : H →L[ℂ] H) (μ.tensor v w) = T v w) :
    Pairing τ₁ τ₂ τ f :=
  have h₁ : star (W : H →L[ℂ] H) * W = 1 := Unitary.star_mul_self_of_mem W.2
  have h₂ : (W : H →L[ℂ] H) * star (W : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem W.2
  have hW' : ∀ v w, star (W : H →L[ℂ] H) (T v w) = μ.tensor v w := fun v w => by
    rw [← hW, ← mul_apply_eq_comp, h₁, one_apply_eq_self]
  { tensor := T
    inner_tensor := hT
    dense_tensor := hd
    left := (conjMap h₁ h₂).comp μ.left
    left_tensor := fun A v w => by
      change (W : H →L[ℂ] H) (μ.left A (star (W : H →L[ℂ] H) (T v w))) = _
      rw [hW', μ.left_tensor, hW]
    right := (conjMap h₁ h₂).comp μ.right
    right_tensor := fun A v w => by
      change (W : H →L[ℂ] H) (μ.right A (star (W : H →L[ℂ] H) (T v w))) = _
      rw [hW', μ.right_tensor, hW]
    frame := fun p q => τ.act (μ.frame p q) (star W)
    continuous_frame := τ.continuous_act.comp (μ.continuous_frame.prodMk continuous_const)
    proj_frame := fun p q => (τ.proj_act _ _).trans (μ.proj_frame p q)
    frame_smul := fun g p q => by rw [μ.frame_smul, τ.smul_act]
    frame_act_left := fun p q u => by
      obtain ⟨w, hw, h⟩ := μ.frame_act_left p q u
      refine ⟨W * w * star W, congrArg (fun w => (W : H →L[ℂ] H) * w * star (W : H →L[ℂ] H)) hw, ?_⟩
      rw [h, τ.act_mul, τ.act_mul, mul_assoc, ← mul_assoc (star W), Unitary.star_mul_self, one_mul]
    frame_act_right := fun p q v => by
      obtain ⟨w, hw, h⟩ := μ.frame_act_right p q v
      refine ⟨W * w * star W, congrArg (fun w => (W : H →L[ℂ] H) * w * star (W : H →L[ℂ] H)) hw, ?_⟩
      rw [h, τ.act_mul, τ.act_mul, mul_assoc, ← mul_assoc (star W), Unitary.star_mul_self,
        one_mul] }

/-- It has the same products. -/
theorem isProduct_conjPairing {μ : Pairing τ₁ τ₂ τ f} {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤)
    (W : unitary (H →L[ℂ] H)) (hW : ∀ v w, (W : H →L[ℂ] H) (μ.tensor v w) = T v w) {x y z}
    (h : μ.IsProduct x y z) : (conjPairing μ hT hd W hW).IsProduct x y z := by
  have h₁ : star (W : H →L[ℂ] H) * W = 1 := Unitary.star_mul_self_of_mem W.2
  have hv : ∀ (c : τ.sectionAlgebra) p q, c.1 ((conjPairing μ hT hd W hW).frame p q) =
      (W : H →L[ℂ] H) * c.1 (μ.frame p q) * star (W : H →L[ℂ] H) := fun c p q => by
    refine (c.2.2.2.1 _ _).trans ?_
    rw [Unitary.coe_star, star_star]
  have hm : Pairing.IsPairingMap μ (conjPairing μ hT hd W hW) (NonUnitalAlgHom.id ℂ _)
      (NonUnitalAlgHom.id ℂ _) (NonUnitalAlgHom.id ℂ _) := by
    have hc : ∀ A B : H →L[ℂ] H, (W : H →L[ℂ] H) * (A * B) * star (W : H →L[ℂ] H) =
        (W : H →L[ℂ] H) * A * star (W : H →L[ℂ] H) *
          ((W : H →L[ℂ] H) * B * star (W : H →L[ℂ] H)) := fun A B => by
      simp only [← mul_assoc]
      rw [mul_assoc ((W : H →L[ℂ] H) * A) _ (W : H →L[ℂ] H), h₁, mul_one]
    have hL : ∀ A, (W : H →L[ℂ] H) * μ.left A * star (W : H →L[ℂ] H) =
        (conjPairing μ hT hd W hW).left A := fun _ => rfl
    have hR : ∀ A, (W : H →L[ℂ] H) * μ.right A * star (W : H →L[ℂ] H) =
        (conjPairing μ hT hd W hW).right A := fun _ => rfl
    constructor <;> intro u v w h p q <;>
      simp only [hv, h, hc, hL, hR, NonUnitalAlgHom.coe_id, id_eq]
  have h := h.map hm h.isHomeomorph (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rwa [map_sectionUnitMap_id, map_sectionUnitMap_id, map_sectionUnitMap_id] at h

/-- **Every tensor product of the Hilbert spaces occurs** in a pairing with the same products. -/
theorem exists_pairing_tensor_eq (μ : Pairing τ₁ τ₂ τ f) {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ μ' : Pairing τ₁ τ₂ τ f, μ'.tensor = T ∧
      ∀ {x y z}, μ.IsProduct x y z → μ'.IsProduct x y z := by
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_inner_eq (fun q : H₁ × H₂ => μ.tensor q.1 q.2)
    (fun q => T q.1 q.2) μ.dense_tensor fun q r => by rw [μ.inner_tensor, hT]
  let W : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm
    (LinearIsometryEquiv.ofSurjective J (LinearIsometry.surjective_of_dense J _ hd fun q =>
      ⟨_, hJ q⟩))
  exact ⟨conjPairing μ hT hd W fun v w => hJ (v, w), rfl, isProduct_conjPairing hT hd W _⟩

end FurtherNotions.SurfaceComponents
