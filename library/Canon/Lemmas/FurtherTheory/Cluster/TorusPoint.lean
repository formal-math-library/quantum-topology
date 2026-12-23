/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RepresentationTheory.Basic

/-!
# The points of a torus as characters of its lattice

A point of the torus with the lattice `ℤ ^ ι` of characters has coordinates `τ i`, units of the
field, and the character `n` has the value `∏ i, τ i ^ n i` at it.  These values are a
representation of `ℤ ^ ι` on the line `k`, and every such representation comes from one point.

## Main statements

* `FurtherTheory.torusPoint`: the representation of a point.
* `FurtherTheory.torusPoint_bijective`: points and representations on the line are the same.
-/

namespace FurtherTheory

variable {ι : Type*} {k : Type*} [Field k]

/-- A representation on the line multiplies by its value at `1`. -/
theorem representation_apply (t : Representation k (Multiplicative (ι → ℤ)) k)
    (n : Multiplicative (ι → ℤ)) (b : k) : t n b = t n 1 * b := by
  simpa [mul_comm] using (t n).map_smul b 1

/-- The values of a representation on the line are multiplied by addition in the lattice. -/
theorem representation_add (t : Representation k (Multiplicative (ι → ℤ)) k) (m n : ι → ℤ) (b : k) :
    t (.ofAdd (m + n)) b = t (.ofAdd m) (t (.ofAdd n) b) := by
  rw [ofAdd_add, map_mul, Module.End.mul_apply]

/-- The values of a representation on the line are not zero. -/
theorem representation_ne_zero (t : Representation k (Multiplicative (ι → ℤ)) k)
    (n : Multiplicative (ι → ℤ)) : t n 1 ≠ 0 := fun h0 => by
  have h := LinearMap.congr_fun (t.map_mul n⁻¹ n) 1
  rw [inv_mul_cancel, t.map_one, Module.End.mul_apply, h0, map_zero] at h
  exact one_ne_zero h

variable [Fintype ι]

/-- The point of the torus with the coordinates `τ`, given by the values `z ^ n` of the characters
`n` of the torus. -/
def torusPoint (τ : ι → kˣ) : Representation k (Multiplicative (ι → ℤ)) k where
  toFun n := LinearMap.mulLeft k ((∏ i, τ i ^ n.toAdd i : kˣ) : k)
  map_one' := LinearMap.ext fun b => by simp
  map_mul' m n := LinearMap.ext fun b => by
    simp [zpow_add, Finset.prod_mul_distrib]

theorem torusPoint_apply (τ : ι → kˣ) (n : ι → ℤ) (b : k) :
    torusPoint τ (.ofAdd n) b = (∏ i, (τ i : k) ^ n i) * b := by
  simp [torusPoint]

/-- Every representation of the lattice on the line comes from exactly one point of the torus. -/
theorem torusPoint_bijective :
    Function.Bijective (torusPoint : (ι → kˣ) → Representation k (Multiplicative (ι → ℤ)) k) := by
  classical
  refine ⟨fun τ τ' e => funext fun i => Units.ext ?_, fun t => ?_⟩
  · have h := LinearMap.congr_fun (DFunLike.congr_fun e (.ofAdd (Pi.single i 1))) 1
    rw [torusPoint_apply, torusPoint_apply, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
      (by simp), Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h
    simpa using h
  · set χ : Multiplicative (ι → ℤ) →* k :=
      { toFun := fun n => t n 1
        map_one' := by simp
        map_mul' := fun m n => by rw [map_mul, Module.End.mul_apply, representation_apply] }
    refine ⟨fun i => χ.toHomUnits (.ofAdd (Pi.single i 1)), MonoidHom.ext fun n =>
      LinearMap.ext fun b => ?_⟩
    rw [← ofAdd_toAdd n, torusPoint_apply, representation_apply t]
    refine congrArg (· * b) ?_
    have hn : Multiplicative.ofAdd n.toAdd =
        ∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ)) ^ n.toAdd i := by
      rw [← ofAdd_toAdd (∏ i, _)]
      refine congrArg _ ?_
      simp only [toAdd_prod, toAdd_zpow, toAdd_ofAdd]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hu : ((χ.toHomUnits (.ofAdd n.toAdd) : kˣ) : k) = t (.ofAdd n.toAdd) 1 := rfl
    rw [← hu, hn, map_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, Units.val_zpow_eq_zpow_val]

end FurtherTheory
