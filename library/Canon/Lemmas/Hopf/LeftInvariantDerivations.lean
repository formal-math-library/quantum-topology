/-
The Lie algebra of an affine group scheme is that of its left-invariant derivations.
-/
import Canon.Published3.Hopf.InvariantDerivation

/-!
# The Lie algebra of left-invariant derivations

The Lie algebra of an affine group scheme with the algebra of functions `H` consists of the point
derivations at the unit.  A point derivation `ξ` extends to the derivation `(id ⊗ ξ) ∘ Δ` of `H`,
and this identifies the Lie algebra with that of the left-invariant derivations of `H`.

## Main results

* `HopfAlgebra.PointDerivation.exists_lieHom_derivation`
-/

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra.PointDerivation

variable (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]

variable {k H} in
/-- The derivation `(id ⊗ ξ) ∘ Δ` is left-invariant. -/
theorem comul_comp_invariantDerivation (ξ : PointDerivation k H) :
    comul ∘ₗ (Published3.invariantDerivation k H ξ).toLinearMap =
      (Published3.invariantDerivation k H ξ).toLinearMap.lTensor H ∘ₗ comul := by
  let T : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ (toForm k H ξ).lTensor H
  have h : ∀ z : H ⊗[k] H, comul (R := k) (T z) =
      T.lTensor H (TensorProduct.assoc k H H H (comul.rTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, show T (x ⊗ₜ y) = toForm k H ξ y • x by simp [T], map_smul]
      induction comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv]
      | tmul u v => simp [T]
  refine LinearMap.ext fun a => (h (comul a)).trans ?_
  rw [Coalgebra.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

/-- **The Lie algebra of an affine group scheme is that of its left-invariant derivations.**  Every
point derivation is the value at the unit of exactly one left-invariant derivation `D` of the
functions, one with `Δ ∘ D = (id ⊗ D) ∘ Δ`, and the bracket is the commutator of these
derivations. -/
theorem exists_lieHom_derivation : ∃ e : PointDerivation k H →ₗ⁅k⁆ Derivation k H H,
    Function.Injective e ∧ (∀ ξ a, toForm k H ξ a = counit (e ξ a)) ∧
      ∀ D, (∃ ξ, e ξ = D) ↔ comul ∘ₗ D.toLinearMap = D.toLinearMap.lTensor H ∘ₗ comul := by
  have hval : ∀ ξ a, toForm k H ξ a = counit (Published3.invariantDerivation k H ξ a) :=
    fun ξ a => by
      have h := apply_formTranslateLinear (1 : WithConv (H →ₗ[k] k)) (toConv (toForm k H ξ)) a
      rw [one_mul] at h
      exact h.symm
  refine ⟨Published3.invariantDerivation k H, fun ξ η h => PointDerivation.ext fun a => ?_, hval,
    fun D => ⟨?_, fun hD => ?_⟩⟩
  · rw [hval, hval, h]
  · rintro ⟨ξ, rfl⟩
    exact comul_comp_invariantDerivation ξ
  · refine ⟨PointDerivation.mk (counit ∘ₗ D.toLinearMap) fun a b => by simp [mul_comm],
      Derivation.ext fun a => ?_⟩
    have h : comul (R := k) (D a) = D.toLinearMap.lTensor H (comul a) := LinearMap.congr_fun hD a
    change TensorProduct.rid k H (LinearMap.lTensor H (counit ∘ₗ D.toLinearMap) (comul a)) = D a
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← h, Coalgebra.lTensor_counit_comul,
      TensorProduct.rid_tmul, one_smul]

end HopfAlgebra.PointDerivation
