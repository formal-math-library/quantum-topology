/-
The inverse of the crossing of a side.
-/
import Canon.Lemmas.FockGoncharov.Atlas.EdgeClass

/-!
# A side seen from the other face

The crossing of a side with the edge functions `x` is inverted by the crossing with the edge
functions `a ↦ x (m - a)`.

## Main statements

* `GarsideBaxter.DonaldsonThomas.crossClass_reverse_mul`: the inverse of the class of a crossing.
* `GarsideBaxter.DonaldsonThomas.crossingElement_reverse`: the inverse of a gluing element.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- The product of two opposite crossing matrices is scalar. -/
theorem crossMatrix_reverse_mul (x : ℕ → K) :
    (crossMatrix (fun a => x (m - a)) : Matrix (Fin m) (Fin m) K) * crossMatrix x =
      ((-1) ^ (m - 1) * ∏ k ∈ Finset.range (m - 1), x (k + 1)) • 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, one_apply, Finset.sum_eq_single i.rev]
  rotate_left
  · intro l _ hl
    rw [crossMatrix, of_apply, if_neg hl, zero_mul]
  · simp
  have hrev : (i.rev : ℕ) = m - 1 - i := by rw [Fin.val_rev]; omega
  by_cases hij : i = j
  · subst hij
    simp only [crossMatrix, of_apply, Fin.rev_rev, if_true, smul_eq_mul, mul_one]
    have hsplit : m - 1 = (i : ℕ) + (i.rev : ℕ) := by omega
    have hrefl : ∏ k ∈ Finset.range (i.rev : ℕ), x (m - (k + 1)) =
        ∏ k ∈ Finset.range (i.rev : ℕ), x ((i : ℕ) + k + 1) := by
      rw [← Finset.prod_range_reflect (fun k => x ((i : ℕ) + k + 1))]
      refine Finset.prod_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      congr 1
      omega
    rw [hrefl, hsplit, Finset.prod_range_add, pow_add]
    ring
  · rw [if_neg hij, smul_zero]
    simp [crossMatrix, Ne.symm hij]

/-- **The inverse of the class of a crossing.** -/
theorem crossClass_reverse_mul {x : ℕ → K} (hx : ∀ a, 0 < a → a < m → x a ≠ 0) :
    (crossClass (fun a => x (m - a)) : PGL(m, K)) * crossClass x = 1 := by
  have hx' : ∀ a, 0 < a → a < m → x (m - a) ≠ 0 := fun a ha ham => hx _ (by omega) (by omega)
  rw [crossClass, dif_pos (det_crossMatrix_ne_zero hx'), crossClass,
    dif_pos (det_crossMatrix_ne_zero hx), ← map_mul]
  set c := (-1 : K) ^ (m - 1) * ∏ k ∈ Finset.range (m - 1), x (k + 1) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (Finset.prod_ne_zero_iff.2 fun k hk =>
      hx _ k.succ_pos (by have := Finset.mem_range.1 hk; omega))
  rw [← map_one ProjGenLinGroup.mk, ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), Units.ext ?_⟩
  simp only [Units.val_mul, Units.val_one]
  show crossMatrix (fun a => x (m - a)) * crossMatrix x * scalar (Fin m) c⁻¹ = 1
  rw [crossMatrix_reverse_mul, ← hc]
  rw [scalar_apply, Matrix.smul_mul, Matrix.one_mul, ← diagonal_smul, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ hc0

/-- The crossing seen from the other side. -/
theorem crossClass_reverse {x : ℕ → K} (hx : ∀ a, 0 < a → a < m → x a ≠ 0) :
    (crossClass (fun a => x (m - a)) : PGL(m, K)) = (crossClass x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (crossClass_reverse_mul hx)

/-- **The gluing element seen from the other side.** -/
theorem crossingElement_reverse (S S' : Fin 3 → Flag K m) {x : ℕ → K}
    (hx : ∀ a, 0 < a → a < m → x a ≠ 0) :
    crossingElement S' S (fun a => x (m - a)) = (crossingElement S S' x)⁻¹ := by
  simp only [crossingElement, crossClass_reverse hx]
  group

end GarsideBaxter.DonaldsonThomas
