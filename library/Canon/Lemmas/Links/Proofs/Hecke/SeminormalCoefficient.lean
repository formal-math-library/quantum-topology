import Canon.Lemmas.Links.Hecke.SeminormalRepresentation

/-!
# The diagonal coefficient of the seminormal form

`HeckeAlgebraB.Seminormal.wA q w a b` is written in the weights `w a` and `w b` of two letters, for
the Hecke algebra with the quadratic relation `T ^ 2 = (q - 1) T + q`. At the cells of a standard
tableau `t` it is the coefficient of `v_t` in `T_i v_t`, in the seminormal representation
`Published.Hecke.seminormalRepresentation`.

## Main results

* `Published.Links.SeminormalCoefficient.wA_eq`: the coefficient at the weights of the cells of a
  standard tableau.
* `Published.Links.SeminormalCoefficient.wA_eq_div`: the coefficient at any weights, as the printed
  fraction in the numbers `1 + (q - 1) w a` and `1 + (q - 1) w b`.
-/

namespace Published.Links.SeminormalCoefficient

open Hecke Young

variable {k : Type*} [Field k] {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- **The diagonal coefficient**: for a standard tableau `t` let the letters be the cells, with the
weights `HeckeAlgebraB.Seminormal.wt`. Then `HeckeAlgebraB.Seminormal.wA` at the cells of the
numbers `i` and `i + 1` is the coefficient of `v_t` in the image of `v_t` under the `i`-th
generator. -/
theorem wA_eq {q : k} (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (t : StandardTableau D m) (i : Fin (m - 1)) :
    HeckeAlgebraB.Seminormal.wA q (HeckeAlgebraB.Seminormal.wt q) (t.1.symm ⟨i, by omega⟩)
        (t.1.symm ⟨i + 1, by omega⟩) =
      seminormalRepresentation (s := 1) hq (by simp) (by simp) D hD m (HeckeAlgebraB.T (q - 1) q i)
        (Finsupp.single t 1) t := by
  have h1 : tableauVector k (t.1.trans (Braid.BraidGroup.adjSwap m i)) t = 0 := by
    unfold tableauVector
    split_ifs with h
    · refine Finsupp.single_eq_of_ne fun h2 => axialDistance_ne_zero hD t.2 i ?_
      have h3 := axialDistance_trans_self t.1 i
      rw [show t.1.trans (Braid.BraidGroup.adjSwap m i) = t.1 from
        (congrArg Subtype.val h2).symm] at h3
      omega
    · rfl
  rw [SeminormalRepresentation.wA_wt hq.1, seminormalRepresentation, HeckeAlgebraB.lift_T,
    LinearMap.smul_apply, ← tableauVector_val, seminormalOperator_apply t.2, Finsupp.smul_apply,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h1, smul_zero, add_zero,
    tableauVector_val, Finsupp.single_eq_same, Units.val_one, one_smul, smul_eq_mul, mul_one]
  rfl

/-- The coefficient `HeckeAlgebraB.Seminormal.wA` at any weights: in the numbers `c = 1 + (q - 1) w`
for the weights `w` of the two letters it is `v` times the printed fraction `(v - v⁻¹) c' / (c' -
c)`, for the parameter `q = v ^ 2`. -/
theorem wA_eq_div {I : Type*} (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (w : I → k) (a b : I) :
    HeckeAlgebraB.Seminormal.wA ((v : k) ^ 2) w a b =
      v * (((v : k) - (v : k)⁻¹) * (1 + ((v : k) ^ 2 - 1) * w b) /
        ((1 + ((v : k) ^ 2 - 1) * w b) - (1 + ((v : k) ^ 2 - 1) * w a))) := by
  have h0 : (v : k) ≠ 0 := v.ne_zero
  rw [HeckeAlgebraB.Seminormal.wA, add_sub_add_left_eq_sub, ← mul_sub, ← mul_div_assoc, ← mul_assoc,
    mul_sub (v : k) (v : k), mul_inv_cancel₀ h0, ← pow_two, mul_div_mul_left _ _ (sub_ne_zero.2 hv)]

end Published.Links.SeminormalCoefficient
