import Canon.Lemmas.Hopf.DoubleOfGroup.Algebra
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Drinfeld double of a finite group: the coalgebra

The comultiplication `Δ(δ_a b) = ∑ δ_{a₁} b ⊗ δ_{a₁⁻¹ a} b` and the counit `ε(δ_a b) = [a = 1]`
make `D(G)` a coalgebra over `k`.
-/

open TensorProduct

namespace HopfAlgebra.GroupDouble

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- Conjugation by `b` moved to the other side of an equation. -/
theorem conj_eq_iff (a b c : G) : b⁻¹ * a * b = c ↔ a = b * c * b⁻¹ := by
  constructor <;> rintro rfl <;> simp [mul_assoc]

/-- A finite sum in `D(G)` is evaluated coefficient by coefficient. -/
theorem sum_apply' {ι : Type*} (s : Finset ι) (f : ι → GroupDouble k G) (p : G × G) :
    (∑ i ∈ s, f i : GroupDouble k G) p = ∑ i ∈ s, (f i : G × G → k) p :=
  Finset.sum_apply p s f

/-- The product of two basis vectors: `δ_a b * δ_c d = [a = b c b⁻¹] δ_a (b d)`. -/
theorem single_mul_single (a b c d : G) :
    single k a b * single k c d = if a = b * c * b⁻¹ then single k a (b * d) else 0 := by
  funext p
  rw [mul_apply, Finset.sum_eq_single b]
  · simp only [single_apply, Prod.ext_iff, conj_eq_iff, inv_mul_eq_iff_eq_mul, and_true]
    by_cases h1 : p.1 = a
    · subst h1
      split_ifs <;> simp_all [zero_apply, single_apply, Prod.ext_iff]
    · split_ifs <;> simp_all [zero_apply, single_apply, Prod.ext_iff]
  · intro b' _ hb; simp [single_apply, Prod.ext_iff, hb]
  · simp

/-- The unit is the sum of the `δ_a 1`. -/
theorem one_eq_sum : (1 : GroupDouble k G) = ∑ a : G, single k a 1 := by
  funext p
  rw [sum_apply', Finset.sum_eq_single p.1]
  · simp [one_apply, single_apply, Prod.ext_iff]
  · intro b _ hb; simp [single_apply, Prod.ext_iff, Ne.symm hb]
  · simp

/-- Linear maps out of `D(G)` agree when they agree on the basis `δ_a b`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module k M] {f f' : GroupDouble k G →ₗ[k] M}
    (h : ∀ a b : G, f (single k a b) = f' (single k a b)) : f = f' :=
  (basis k G).ext fun p => h p.1 p.2

/-- The comultiplication map on the basis vector `δ_a b`. -/
@[simp] theorem comulLinearMap_single (a b : G) :
    comulLinearMap k G (single k a b) = ∑ a₁ : G, single k a₁ b ⊗ₜ single k (a₁⁻¹ * a) b :=
  (basis k G).constr_basis k _ (a, b)
/-- The counit map on the basis vector `δ_a b`. -/
@[simp] theorem counitLinearMap_single (a b : G) :
    counitLinearMap k G (single k a b) = if a = 1 then 1 else 0 :=
  (basis k G).constr_basis k _ (a, b)
omit [DecidableEq G] in
/-- The antipode map on the basis vector `δ_a b`. -/
@[simp] theorem antipodeLinearMap_single (a b : G) :
    antipodeLinearMap k G (single k a b) = single k (b⁻¹ * a⁻¹ * b) b⁻¹ :=
  (basis k G).constr_basis k _ (a, b)

/-- The comultiplication of `D(G)` is coassociative. -/
private theorem coassoc' :
    (TensorProduct.assoc k (GroupDouble k G) (GroupDouble k G) (GroupDouble k G)).toLinearMap ∘ₗ
    (comulLinearMap k G).rTensor (GroupDouble k G) ∘ₗ comulLinearMap k G =
      (comulLinearMap k G).lTensor (GroupDouble k G) ∘ₗ comulLinearMap k G := by
  refine linearMap_ext fun a b => ?_
  simp only [LinearMap.comp_apply, comulLinearMap_single, map_sum, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, sum_tmul, tmul_sum, LinearEquiv.coe_coe, assoc_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ fun a₁ => ?_
  simp [mul_assoc]

/-- The counit of `D(G)` is a left counit. -/
private theorem rTensor_counit_comul' :
    (counitLinearMap k G).rTensor (GroupDouble k G) ∘ₗ comulLinearMap k G =
    TensorProduct.mk k _ _ 1 := by
  refine linearMap_ext fun a b => ?_
  simp [ite_tmul]

/-- The counit of `D(G)` is a right counit. -/
private theorem lTensor_counit_comul' :
    (counitLinearMap k G).lTensor (GroupDouble k G) ∘ₗ comulLinearMap k G =
    (TensorProduct.mk k _ _).flip 1 := by
  refine linearMap_ext fun a b => ?_
  simp [tmul_ite, inv_mul_eq_one]

/-- `D(G)` is a coalgebra. -/
noncomputable instance : Coalgebra k (GroupDouble k G) where
  comul := comulLinearMap k G
  counit := counitLinearMap k G
  coassoc := coassoc'
  rTensor_counit_comp_comul := rTensor_counit_comul'
  lTensor_counit_comp_comul := lTensor_counit_comul'

end HopfAlgebra.GroupDouble
