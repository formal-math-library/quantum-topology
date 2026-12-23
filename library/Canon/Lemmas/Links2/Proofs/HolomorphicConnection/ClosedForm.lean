/-
Closed tensor valued forms of type (0, 1), in the proofs and officially.
-/
import Canon.Lemmas.Manifold.Dolbeault.TensorNaturality
import Canon.Lemmas.RozanskyWitten.ContractedFields

/-!
# Closed tensor valued forms of type `(0, 1)`

The proofs on weight systems of holomorphic symplectic manifolds give a form of type `(0, 1)` with
values in covariant tensors as a family of linear maps, and call it closed if it is smooth and the
conjugate derivative of its coefficients is symmetric.  This is the official condition that `∂̄`
kills the form.

## Main results

* `Published2.Links.HolomorphicConnection.tensorDolbeault_oneTensorForm_apply`: the values of `∂̄`.
* `Published2.Links.HolomorphicConnection.isClosedSlot_iff`: the closed forms.
-/

open Manifold RozanskyWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Published2.Links.HolomorphicConnection

variable {m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X] {φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) r}

/-- The coefficients of a smooth tensor valued one-form are smooth. -/
theorem contDiffOn_slotFormInChart (hφ : IsSmoothTensorForm (oneTensorForm φ)) (a : X) :
    ContDiffOn ℝ ∞ (slotFormInChart a φ) (extChartAt 𝓘(ℂ, Coord m) a).target := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord m)
    (F := CovariantTensor (Coord m) r) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  refine (L.contDiff.comp_contDiffOn (hφ.2 a)).congr fun z hz => ?_
  change _ = L (tensorFormInChart a (oneTensorForm φ) z)
  rw [tensorFormInChart_oneTensorForm φ hz]
  rfl

/-- **The values of `∂̄`** on a tensor valued one-form: the antisymmetric part of the conjugate
derivative of its coefficients. -/
theorem tensorDolbeault_oneTensorForm_apply (hφ : IsSmoothTensorForm (oneTensorForm φ)) (x : X)
    (v : Fin 2 → Coord m) :
    (show Coord m [⋀^Fin 2]→L[ℝ] CovariantTensor (Coord m) r from
        tensorDolbeault (oneTensorForm φ) hφ x) v =
      dbarAt (slotFormInChart x φ) (extChartAt 𝓘(ℂ, Coord m) x x) (v 0) (v 1) -
        dbarAt (slotFormInChart x φ) (extChartAt 𝓘(ℂ, Coord m) x x) (v 1) (v 0) := by
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds (mem_extChartAt_target x)
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord m)
    (F := CovariantTensor (Coord m) r) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
  have e : tensorFormInChart x (oneTensorForm φ) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, Coord m) x x)] fun z =>
      L (slotFormInChart x φ z) :=
    Filter.eventually_of_mem hn fun z hz => tensorFormInChart_oneTensorForm φ hz
  have hd := ((contDiffOn_slotFormInChart hφ x).contDiffAt hn).differentiableAt (by simp)
  have hL (w : Coord m) : dbarAt (fun z => L (slotFormInChart x φ z))
      (extChartAt 𝓘(ℂ, Coord m) x x) w =
        L (dbarAt (slotFormInChart x φ) (extChartAt 𝓘(ℂ, Coord m) x x) w) := by
    have h (w : Coord m) := DFunLike.congr_fun (L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv w
    refine (dbarAt_apply _ _ _).trans ((congrArg₂ (fun a b => (2 : ℂ)⁻¹ • (a + Complex.I • b)) (h w)
      (h (Complex.I • w))).trans ?_)
    rw [dbarAt_apply]
    rfl
  change antilinearPart _ v = _
  rw [e.extDeriv_eq, antilinearPart_extDeriv]
  · rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, hL, hL,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul, ← sub_eq_add_neg]
    rfl
  · filter_upwards [e, hn] with y hy hy'
    rw [← hy]
    exact isAntilinearForm_tensorFormInChart hφ hy'
  · exact L.differentiableAt.comp _ hd

/-- **Closed forms.**  A family of linear maps is a closed one-form in the sense of the proofs
exactly when it is a smooth form of type `(0, 1)` that is killed by the official `∂̄`. -/
theorem isClosedSlot_iff : IsClosedSlot φ ↔
    ∃ h : IsSmoothTensorForm (oneTensorForm φ), tensorDolbeault (oneTensorForm φ) h = 0 := by
  constructor
  · intro h
    have h' := isSmoothTensorForm_oneTensorForm h.map_I h.smooth
    exact ⟨h', tensorDolbeault_oneTensorForm_eq_zero (fun a z _ => h.map_I_inChart a z) h.smooth
      h.symm h'⟩
  · rintro ⟨h, h0⟩
    refine ⟨contDiffOn_slotFormInChart h, fun x u => ?_, fun x u w => ?_⟩
    · exact h.1 x (fun _ => u) 0
    · have h' := tensorDolbeault_oneTensorForm_apply h x ![u, w]
      rw [h0] at h'
      exact sub_eq_zero.1 h'.symm

end Published2.Links.HolomorphicConnection
