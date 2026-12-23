/-
The degree of a self-map of the circle, read on the fundamental group at the base point `1`.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop

/-!
# The degree of a self-map of the circle and the fundamental group

A continuous self-map `f` of the circle induces a homomorphism from the fundamental group at `1`
to the fundamental group at `f 1`; a path from `f 1` to `1` carries the latter back to the base
point `1`.  The composite is an endomorphism of an infinite cyclic group, and it raises a
generator `ι` to the power `Circle.degree f`, whichever generator and path are taken.

* `Circle.exists_forall_mem_zpowers`: the fundamental group of the circle at `1` has a generator.
* `Circle.mulEquivOfPath_map_eq_zpow_iff`: the composite carries a generator `ι` to `ι ^ n`
  exactly when `n` is the degree of `f`.
-/

open Topology

namespace Circle

/-- The fundamental group of the circle at the base point `1` is cyclic: it has a generator. -/
theorem exists_forall_mem_zpowers :
    ∃ ι : FundamentalGroup Circle 1, ∀ x, x ∈ Subgroup.zpowers ι := by
  refine ⟨(fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1), fun x => ?_⟩
  refine ⟨Multiplicative.toAdd (fundamentalGroupEquiv 1 x), ?_⟩
  apply (fundamentalGroupEquiv 1).injective
  simp only [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

/-- A generator of the fundamental group of the circle is not the trivial class: its winding
number is not zero. -/
theorem toAdd_fundamentalGroupEquiv_ne_zero {ι : FundamentalGroup Circle 1}
    (hι : ∀ x, x ∈ Subgroup.zpowers ι) :
    Multiplicative.toAdd (fundamentalGroupEquiv 1 ι) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := hι ((fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1))
  have h1 := congrArg (fun x => Multiplicative.toAdd (fundamentalGroupEquiv 1 x)) hk
  simp only [map_zpow, MulEquiv.apply_symm_apply, toAdd_zpow, toAdd_ofAdd, h, smul_zero] at h1
  exact zero_ne_one h1

/-- Let `f` be a continuous self-map of the circle, `ι` a generator of the fundamental group of
the circle at `1` and `a` a path from `f 1` to `1`.  The homomorphism induced by `f`, followed by
the change of base point along `a`, carries `ι` to `ι ^ n` if and only if `n` is the degree of
`f`. -/
theorem mulEquivOfPath_map_eq_zpow_iff (f : C(Circle, Circle)) {ι : FundamentalGroup Circle 1}
    (hι : ∀ x, x ∈ Subgroup.zpowers ι) (a : Path (f 1) 1) (n : ℤ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) = ι ^ n ↔
      n = degree f := by
  rw [← (fundamentalGroupEquiv 1).injective.eq_iff, fundamentalGroupEquiv_mulEquivOfPath,
    fundamentalGroupEquiv_map, map_zpow]
  constructor
  · intro h
    have h1 := congrArg Multiplicative.toAdd h
    simp only [toAdd_zpow, smul_eq_mul] at h1
    exact (mul_right_cancel₀ (toAdd_fundamentalGroupEquiv_ne_zero hι) h1).symm
  · rintro rfl
    rfl

end Circle
