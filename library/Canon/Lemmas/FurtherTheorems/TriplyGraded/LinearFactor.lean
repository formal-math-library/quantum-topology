import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulIdentities

/-!
# Koszul factorizations whose first entries are one variable

Let `b` be a family of elements of a commutative ring `A`, indexed by a finite ordered set, and
let `e` be a family with `∑ r, e r * b r = 0`. For an element `α` of `A`, the sum of the
contraction with `b` and of `α` times the exterior multiplication by `e` is a differential on the
exterior algebra, written by its coefficients. When `α` is a variable and some covector `c` takes
a unit as value at `e`, the homology of this differential is the homology of the contraction with
`b` on the multiples of `e`: this file gives the formula behind it.

## Main results

* `FurtherTheorems.TriplyGraded.factor_contract_sub_wedge`.
-/

open KhovanovRozansky KhovanovRozansky.Rasmussen

namespace FurtherTheorems.TriplyGraded

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {A : Type*} [CommRing A]

/-- The contractions with two covectors anticommute. -/
theorem contract_contract_add (b c : ι → A) (z : Finset ι → A) :
    contract b (contract c z) + contract c (contract b z) = 0 := by
  have hadd : ∀ y : Finset ι → A, contract (b + c) y = contract b y + contract c y := by
    intro y
    funext J
    simp only [contract_coeff, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have h := contract_contract (b + c) z
  rw [hadd, hadd, map_add, map_add, contract_contract, contract_contract, zero_add, add_zero] at h
  exact h

/-- The anticommutator of a contraction and an exterior multiplication. -/
theorem contract_wedge (c e : ι → A) (z : Finset ι → A) :
    contract c (wedge e z) = (∑ r, e r * c r) • z - wedge e (contract c z) := by
  rw [eq_sub_iff_add_eq]
  exact LinearMap.congr_fun (contract_comp_wedge_add e c) z

/-- Let `z₀ + α z₁` be a cycle of the differential `contract b + α • wedge e`, split so that the
part `contract b z₀` and the rest vanish separately. If the contraction of `z₀` with `c` is the
contraction of `v` with `b`, then the multiple of `z₀ + α z₁` by the value of `c` at `e` is the
image of `contract c z₁ - wedge e v`. -/
theorem factor_contract_sub_wedge {b c e : ι → A} {α : A} (hb : ∑ r, e r * b r = 0)
    {z₀ z₁ v : Finset ι → A} (h1 : contract b z₁ + wedge e z₀ + α • wedge e z₁ = 0)
    (h2 : contract c z₀ = contract b v) :
    contract b (contract c z₁ - wedge e v) + α • wedge e (contract c z₁ - wedge e v) =
      (∑ r, e r * c r) • (z₀ + α • z₁) := by
  have hee : wedge e (wedge e v) = 0 := LinearMap.congr_fun (wedge_comp_wedge e) v
  have e1 : contract b (contract c z₁) = -contract c (contract b z₁) :=
    eq_neg_of_add_eq_zero_left (contract_contract_add b c z₁)
  have e2 : contract b z₁ = -(wedge e z₀ + α • wedge e z₁) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]
    exact h1
  have e3 : wedge e (contract c z₁) = (∑ r, e r * c r) • z₁ - contract c (wedge e z₁) := by
    rw [contract_wedge, sub_sub_cancel]
  have e4 : contract b (wedge e v) = -wedge e (contract c z₀) := by
    rw [contract_wedge, hb, zero_smul, zero_sub, h2]
  rw [map_sub, map_sub, hee, sub_zero, e1, e2, e4, e3, map_neg, map_add, map_smul,
    contract_wedge c e z₀, smul_add, smul_sub, smul_comm α]
  abel

end FurtherTheorems.TriplyGraded
