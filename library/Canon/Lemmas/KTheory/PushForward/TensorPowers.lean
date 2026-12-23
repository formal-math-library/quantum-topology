/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Values

/-!
# Tensor powers and isomorphisms of their factors

## Main results

* `KTheory.tensorValue_map`: values of a tensor after a change of its factors.
* `KTheory.bijective_lift_of_tprod`: multilinear maps that present a tensor power.
-/

noncomputable section

open scoped TensorProduct

namespace KTheory

open FurtherProofs.PushPull

variable {A A' B B' W : Type*} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B']

/-- The values of a tensor after a change of its factors. -/
theorem tensorValue_map (f : W → A' →+ ℂ) (s : A ≃+ A') {k : ℕ} (σ : Fin k → W) (t : ⨂[ℤ]^k A) :
    tensorValue f σ (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) t) =
      tensorValue (fun w => (f w).comp s.toAddMonoidHom) σ t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, map_smul, map_smul, PiTensorProduct.map_tprod, tensorValue_tprod,
      tensorValue_tprod]
    rfl
  | add s s' hs hs' => rw [map_add, map_add, map_add, hs, hs']

/-- A multilinear map presents a tensor power if an injective map takes it to another one that
does. -/
theorem bijective_lift_of_tprod {k : ℕ} (μ : MultilinearMap ℤ (fun _ : Fin k => A) B) (s : A ≃+ A')
    (Ψ : (⨂[ℤ]^k A') ≃+ B') {E : B →+ B'} (hE : Function.Injective E)
    (h : ∀ x, E (μ x) = Ψ (PiTensorProduct.tprod ℤ fun i => s (x i))) :
    Function.Bijective (PiTensorProduct.lift μ) ∧ ∀ v, E (PiTensorProduct.lift μ v) =
      Ψ (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) v) := by
  have hv : ∀ v, E (PiTensorProduct.lift μ v) =
      Ψ (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) v) := fun v => by
    induction v using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [(PiTensorProduct.lift μ).map_smul, LinearMap.map_smul, PiTensorProduct.lift.tprod,
        PiTensorProduct.map_tprod, map_zsmul, map_zsmul, h]
      rfl
    | add s s' hs hs' => rw [map_add, map_add, map_add, map_add, hs, hs']
  have hs : Function.Bijective (PiTensorProduct.map (R := ℤ) fun _ : Fin k =>
      s.toIntLinearEquiv.toLinearMap) :=
    (PiTensorProduct.congr fun _ : Fin k => s.toIntLinearEquiv).bijective
  refine ⟨⟨fun v w e => hs.1 (Ψ.injective ?_), fun b => ?_⟩, hv⟩
  · rw [← hv, ← hv, e]
  · obtain ⟨t, ht⟩ := Ψ.surjective (E b)
    obtain ⟨v, rfl⟩ := hs.2 t
    exact ⟨v, hE ((hv v).trans ht)⟩

end KTheory
