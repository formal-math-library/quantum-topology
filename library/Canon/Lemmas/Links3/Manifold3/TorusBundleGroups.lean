/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published.TorusBundle.Group
import Canon.Published3.Manifold3.TorusBundleGroup
import Mathlib.Tactic.Group

/-!
# The group of a torus bundle by generators and relations

The group of a torus bundle is the semidirect product of the lattice of its fibre with the integers,
and it has a presentation with three generators.

## Main results

* `Published3.exists_mulEquiv_bundleGroup`: the two groups are the same.
-/

open Matrix Published.TorusBundle Multiplicative
open scoped MatrixGroups

namespace Published3

/-- **The group of a torus bundle** by generators and relations is the semidirect product of the
lattice and the integers, with the generator of the integers and the basis of the lattice. -/
theorem exists_mulEquiv_bundleGroup (A : SL(2, ℤ)) : ∃ e : TorusBundleGroup A ≃* BundleGroup A,
    e (.of 0) = .mk 0 1 ∧ e (.of 1) = .mk ![1, 0] 0 ∧ e (.of 2) = .mk ![0, 1] 0 := by
  let φ := latticeAction A.transpose
  have hφA : ∀ v, φ v = ofAdd (A 0) ^ v.toAdd 0 * ofAdd (A 1) ^ v.toAdd 1 := fun v => by
    refine funext fun i => ?_
    change (A.transpose : Matrix (Fin 2) (Fin 2) ℤ).mulVec v.toAdd i =
      v.toAdd 0 • A 0 i + v.toAdd 1 • A 1 i
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  -- the group with the presentation
  let t : TorusBundleGroup A := .of 0
  let a : TorusBundleGroup A := .of 1
  let b : TorusBundleGroup A := .of 2
  have hr : ∀ r ∈ torusBundleRelators A, PresentedGroup.mk (torusBundleRelators A) r = 1 :=
    fun r hr => PresentedGroup.one_of_mem hr
  have hc : Commute a b := mul_inv_eq_one.1 (hr _ (.inl rfl))
  have h0 : t * a * t⁻¹ = a ^ A 0 0 * b ^ A 0 1 := mul_inv_eq_one.1 (hr _ (.inr (.inl rfl)))
  have h1 : t * b * t⁻¹ = a ^ A 1 0 * b ^ A 1 1 := mul_inv_eq_one.1 (hr _ (.inr (.inr rfl)))
  let F : Multiplicative (Fin 2 → ℤ) →* TorusBundleGroup A :=
    MonoidHom.mk' (fun v => a ^ v.toAdd 0 * b ^ v.toAdd 1) fun v w => by
      change _ ^ (v.toAdd 0 + w.toAdd 0) * _ ^ (v.toAdd 1 + w.toAdd 1) = _
      rw [zpow_add, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (_ ^ w.toAdd 0),
        (hc.zpow_zpow _ _).eq, mul_assoc]
  have hF : ∀ v, t * F v * t⁻¹ = F (φ v) := fun v => by
    rw [hφA, map_mul, map_zpow, map_zpow]
    change _ = (a ^ A 0 0 * b ^ A 0 1) ^ v.toAdd 0 * (a ^ A 1 0 * b ^ A 1 1) ^ v.toAdd 1
    rw [← h0, ← h1, conj_zpow, conj_zpow]
    change t * (_ * _) * t⁻¹ = t * _ * t⁻¹ * (t * _ * t⁻¹)
    group
  have hφ : ∀ (n : ℤ) v, t ^ n * F v * (t ^ n)⁻¹ = F ((φ ^ n) v) := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro v
      rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, ← ih, ← hF]
      group
    | pred k ih =>
      intro v
      have h := hF (φ⁻¹ v)
      rw [MulAut.apply_inv_self] at h
      rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, ← ih, ← h]
      group
  let g : BundleGroup A →* TorusBundleGroup A :=
    MonoidHom.mk' (fun x => F (ofAdd x.vec) * t ^ x.deg) fun x y => by
      change F (ofAdd x.vec * (φ ^ x.deg) (ofAdd y.vec)) * t ^ (x.deg + y.deg) = _
      rw [map_mul, ← hφ, zpow_add]
      group
  -- the semidirect product
  let i : Multiplicative (Fin 2 → ℤ) →* BundleGroup A := SemidirectProduct.inl
  let j : Multiplicative ℤ →* BundleGroup A := SemidirectProduct.inr
  have hi : ∀ v, i v = i (ofAdd ![1, 0]) ^ v.toAdd 0 * i (ofAdd ![0, 1]) ^ v.toAdd 1 := fun v => by
    rw [← map_zpow i, ← map_zpow i, ← map_mul i]
    refine congrArg i (funext fun k => ?_)
    change v k = v 0 • (![1, 0] : Fin 2 → ℤ) k + v 1 • (![0, 1] : Fin 2 → ℤ) k
    fin_cases k <;> simp
  have hj : ∀ v, j (ofAdd 1) * i v * (j (ofAdd 1))⁻¹ = i (φ v) := fun v => by
    rw [← map_inv j]
    exact (SemidirectProduct.inl_aut (φ := zpowersHom _ φ) (ofAdd 1) v).symm.trans
      (congrArg (fun ψ : MulAut _ => i (ψ v)) (zpow_one φ))
  let f : TorusBundleGroup A →* BundleGroup A :=
    PresentedGroup.toGroup (f := ![j (ofAdd 1), i (ofAdd ![1, 0]), i (ofAdd ![0, 1])]) <| by
      rintro r (rfl | rfl | rfl) <;>
        simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, mul_inv_eq_one]
      · exact ((Commute.all _ _).map i).eq
      · refine (hj _).trans ((congrArg i ?_).trans (hi (ofAdd (A 0))))
        simp [hφA]
      · refine (hj _).trans ((congrArg i ?_).trans (hi (ofAdd (A 1))))
        simp [hφA]
  have hf : ∀ k, f (.of k) = ![j (ofAdd 1), i (ofAdd ![1, 0]), i (ofAdd ![0, 1])] k :=
    fun k => PresentedGroup.toGroup.of _
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_, hf 0, hf 1, hf 2⟩
  · ext k
    change g (f (.of k)) = .of k
    rw [hf]
    fin_cases k
    · change F 1 * t ^ (1 : ℤ) = t
      simp
    · change a ^ (1 : ℤ) * b ^ (0 : ℤ) * t ^ (0 : ℤ) = a
      simp
    · change a ^ (0 : ℤ) * b ^ (1 : ℤ) * t ^ (0 : ℤ) = b
      simp
  · refine MonoidHom.ext fun x => ?_
    change f (a ^ x.vec 0 * b ^ x.vec 1 * t ^ x.deg) = x
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, hf, hf, hf]
    refine (congrArg₂ (· * ·) (hi (ofAdd x.vec)).symm ?_).trans
      (SemidirectProduct.inl_left_mul_inr_right x)
    refine (map_zpow j (ofAdd 1) x.deg).symm.trans (congrArg j ?_)
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl

end Published3
