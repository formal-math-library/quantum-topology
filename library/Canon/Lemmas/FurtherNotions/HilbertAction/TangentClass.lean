/-
The classes of the tangent spaces at the fixed points of the Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagCoefficients
import Canon.Lemmas.FurtherNotions.HilbertAction.PieriFactor

/-!
# The classes of the tangent spaces

## Main definitions and results

* `FurtherNotions.HilbertAction.nestedTangentClass q t ν μ`: the class of the nested Hilbert scheme.
* `FurtherNotions.HilbertAction.cotangentFactor_ne_zero`: the classes do not vanish.
* `FurtherNotions.HilbertAction.pieriRatio_eq`: the coefficient of the Pieri rule through them.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

variable {K : Type*} [Field K]

/-- For `ν ≤ μ` the product over the boxes of `ν` of `(1 - q^a t^(-l'-1)) (1 - q^(-a'-1) t^l)`,
where `a` and `l` are the arm and the leg of the box in `μ` and `a'` and `l'` those in `ν`. -/
def cotangentFactor (q t : K) (ν μ : YoungDiagram) : K :=
  ∏ b ∈ ν.cells, (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (ν.colLen b.2 - b.1)) *
    (1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * t ^ (μ.colLen b.2 - b.1 - 1))

/-- For a diagram `μ` with one box more than `ν` the class `Λ^•(T^∨)` of the tangent space `T` of
the nested Hilbert scheme at the fixed point `I_ν ⊃ I_μ`. -/
def nestedTangentClass (q t : K) (ν μ : YoungDiagram) : K :=
  (1 - q⁻¹) * (1 - t⁻¹) * cotangentFactor q t ν μ

variable {q t : K}

/-- The class of the tangent space of the Hilbert scheme. -/
theorem tangentClass_eq (μ : YoungDiagram) : tangentClass q t μ = cotangentFactor q t μ μ :=
  rfl

/-- The factors of the tangent spaces do not vanish for independent characters. -/
theorem cotangentFactor_ne_zero [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t])
    (ν μ : YoungDiagram) : cotangentFactor q t ν μ ≠ 0 := by
  have hq : q ≠ 0 := hqt.ne_zero 0
  have ht : t ≠ 0 := hqt.ne_zero 1
  refine Finset.prod_ne_zero_iff.2 fun b hb => mul_ne_zero (fun e => ?_) fun e => ?_
  · have h1 := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hb)
    have := (FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (a := (μ.rowLen b.1 - b.2 - 1 : ℕ))
      (b := -(ν.colLen b.2 - b.1 : ℕ)) (by
        rw [zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
        exact (sub_eq_zero.1 e).symm)).2
    omega
  · have h1 := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hb)
    have := (FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (a := -(ν.rowLen b.1 - b.2 : ℕ))
      (b := (μ.colLen b.2 - b.1 - 1 : ℕ)) (by
        rw [zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
        exact (sub_eq_zero.1 e).symm)).1
    omega

/-- The coefficient of the Pieri rule is the quotient of the classes of the tangent spaces. -/
theorem pieriRatio_eq (ν μ : YoungDiagram) : pieriRatio q t⁻¹ ν μ =
    cotangentFactor q t ν ν / cotangentFactor q t ν μ := by
  simp only [pieriRatio, cotangentFactor, Finset.prod_div_distrib, inv_inv]

end FurtherNotions.HilbertAction

end
