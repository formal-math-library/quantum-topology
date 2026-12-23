/-
Operators of classical r-matrices and the modified classical Yang–Baxter equation.
-/
import Canon.Lemmas.Lie.ClassicalRMatrix.Operator
import Canon.Published.Lie.ModifiedYangBaxter

/-!
# Two forms of the modified classical Yang–Baxter equation

A skew-symmetric operator `R` on a Lie algebra with a bilinear form solves the modified classical
Yang–Baxter equation with constant `1` exactly if the operator `f = (R + 1) / 2` and its adjoint add
up to the identity and `f` is a Rota–Baxter operator of weight `-1`. Such operators `f` belong to
the solutions of the classical Yang–Baxter equation whose symmetric part is the form. The multiples
`c R` solve the equation with constant `c ^ 2`, so the operators `f` account for all constants that
are nonzero squares.

## Main results

* `Published.Links.ModifiedYangBaxter.isCayley_iff`: the conditions on `f` in terms of `R`.
* `Published.Links.ModifiedYangBaxter.isModifiedYangBaxter_iff`: those on `R` in terms of `f`.
-/

namespace Published.Links.ModifiedYangBaxter

open LieAlgebra.BelavinDrinfeld Published.Lie

variable {K L : Type*} [Field K] [NeZero (2 : K)] [LieRing L] [LieAlgebra K L]
  {B : LinearMap.BilinForm K L} {c : K}

/-- **`LieAlgebra.BelavinDrinfeld.IsCayley` and `Published.Lie.IsModifiedYangBaxter` agree** under
the change of operators `R = c (2 f - 1)`: the first holds for `f` exactly if the second holds for
`R` with the constant `c ^ 2`, which is `1` for `c = 1`. The characteristic is not two, see
`not_isCayley_of_charTwo`. -/
theorem isCayley_iff (hc : c ≠ 0) {f : Module.End K L} :
    IsCayley B f ↔ IsModifiedYangBaxter B (c ^ 2) (c • ((2 : K) • f - 1)) := by
  have h2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  set R : Module.End K L := c • ((2 : K) • f - 1)
  have hR : ∀ x, R x = c • ((2 : K) • f x - x) := fun _ => rfl
  have h : ∀ x y, B (R x) y - B x ((-R) y) = 2 * c * (B (f x) y + B x (f y) - B x y) :=
    fun x y => by
      simp only [LinearMap.neg_apply, hR, map_neg, map_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, smul_eq_mul]
      ring
  have h' : ∀ x y, ⁅R x, R y⁆ - R (⁅R x, y⁆ + ⁅x, R y⁆) - -(c ^ 2 • ⁅x, y⁆) =
      (2 * c) ^ 2 • (⁅f x, f y⁆ - f (⁅f x, y⁆ + ⁅x, f y⁆ - ⁅x, y⁆)) := fun x y => by
    simp only [hR, smul_lie, lie_smul, sub_lie, lie_sub, map_smul, map_sub, map_add]
    module
  refine ⟨fun hf => ⟨fun x y => sub_eq_zero.1 ?_, fun x y => sub_eq_zero.1 ?_⟩,
    fun hR => ⟨fun x y => sub_eq_zero.1 ?_, fun x y => sub_eq_zero.1 ?_⟩⟩
  · exact (h x y).trans (by rw [hf.form_map, sub_self, mul_zero])
  · rw [h', hf.lie_map x y, sub_self, smul_zero]
  · exact (smul_eq_zero.1 ((h' x y).symm.trans (sub_eq_zero.2 (hR.yangBaxter x y)))).resolve_left
      (pow_ne_zero 2 h2)
  · exact (mul_eq_zero.1 ((h x y).symm.trans (sub_eq_zero.2 (hR.skew x y)))).resolve_left h2

/-- Every skew-symmetric solution `R` with the constant `c ^ 2` comes from the operator
`f = (R / c + 1) / 2`. -/
theorem isModifiedYangBaxter_iff (hc : c ≠ 0) {R : Module.End K L} :
    IsModifiedYangBaxter B (c ^ 2) R ↔ IsCayley B ((2 : K)⁻¹ • (c⁻¹ • R + 1)) := by
  rw [isCayley_iff hc, smul_inv_smul₀ two_ne_zero, add_sub_cancel_right, smul_inv_smul₀ hc]

attribute [local instance] LieRing.ofAssociativeRing in
/-- In characteristic two the conditions do not agree: there `2 f - 1` is `-1` for every operator
`f`, and `-1` solves the equation, but `f = 0` does not satisfy the conditions on `f`. -/
theorem not_isCayley_of_charTwo {K : Type*} [Field K] [CharP K 2] :
    IsModifiedYangBaxter (K := K) (L := K) (LinearMap.mul K K) 1 ((2 : K) • 0 - 1) ∧
      ¬ IsCayley (K := K) (L := K) (LinearMap.mul K K) 0 := by
  refine ⟨⟨fun x y => ?_, fun x y => ?_⟩, fun h => ?_⟩
  · simp [CharTwo.neg_eq]
  · simp [LieRing.of_associative_ring_bracket, mul_comm]
  · simpa using h.form_map 1 1

end Published.Links.ModifiedYangBaxter
