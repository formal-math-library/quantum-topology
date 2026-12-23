import Canon.Lemmas.Associator.PentagonHexagon.Main
import Canon.Lemmas.FurtherTheorems.Furusho.BaseChange

/-!
# The parameter of the hexagon equations of a solution of the pentagon equation

Let `Φ` be a group-like series in two noncommuting letters `A`, `B` over a field of characteristic
zero that satisfies the pentagon equation, and let `c₂` be the coefficient of the word `AB`.  If
`μ² = 24 c₂`, then `(μ, Φ)` satisfies both hexagon equations; over an algebraically closed field
the converse holds as well.

## Main results

* `FurtherTheorems.Furusho.satisfiesHexagons_of_sq_eq`: the sufficient condition.
* `FurtherTheorems.Furusho.satisfiesHexagons_iff_sq_eq`: the equivalence.
-/

open PowerSeries ChordDiagram Associator

namespace FurtherTheorems.Furusho

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] {Φ : KV.Ass K (Fin 2)}

omit [Algebra ℚ K] [CharZero K] in
/-- The coefficient of the word `AB` in a series whose term of degree two is `γ (AB - BA)`. -/
theorem coeff_eq_of_component_two {γ : K}
    (h2 : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 Φ =
      γ • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0)) :
    KV.Ass.coeff [0, 1] Φ = γ := by
  have hw : ∀ i j : Fin 2, FreeAlgebra.ι K i * FreeAlgebra.ι K j =
      FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [i, j]) := fun i j => by
    rw [FreeAlgebra.basisFreeMonoid_apply]
    simp [FreeMonoid.ofList_cons]
  have h : KV.Ass.coeff [0, 1] Φ = (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 Φ)
      (FreeMonoid.ofList [0, 1]) := rfl
  rw [h, h2, hw, hw]
  have hne : FreeMonoid.ofList [(0 : Fin 2), 1] ≠ FreeMonoid.ofList [1, 0] := fun e =>
    absurd (FreeMonoid.ofList.injective e) (by decide)
  rw [map_smul, map_sub, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero, smul_eq_mul,
    mul_one]

variable (hG : IsGroupLike Φ) (h5 : SatisfiesPentagon Φ)
include hG h5

omit [Algebra ℚ K] [CharZero K] in
/-- Where the two-cycle relation holds, the inverse of a value is the value at the exchanged
pair. -/
theorem inverse_eval {S : Type*} [Ring S] [Algebra K S] (a b : S) :
    Ring.inverse (eval Φ a b) = eval Φ b a :=
  Ring.inverse_unit
    (⟨eval Φ a b, eval Φ b a, eval_mul_eval_swap h5 hG b a, eval_mul_eval_swap h5 hG a b⟩ :
      (PowerSeries S)ˣ)

/-- Both hexagon equations hold for a parameter with `μ² = 24 c₂`. -/
theorem satisfiesHexagons_of_sq_eq {μ : K} (hμ : μ ^ 2 = 24 * KV.Ass.coeff [0, 1] Φ) :
    SatisfiesHexagons μ Φ := by
  obtain ⟨γ, h2⟩ := exists_component_two_eq hG (component_one_eq_zero h5 hG)
  rw [coeff_eq_of_component_two h2] at hμ
  have hc : ((2⁻¹ : ℚ) • μ) ^ 2 = 6 * γ := by
    rw [Algebra.smul_def, mul_pow, hμ, map_inv₀, map_ofNat]
    ring
  unfold SatisfiesHexagons
  simp only [inverse_eval hG h5]
  constructor
  · rw [add_comm]
    refine (hexagonSide_eq_expSeries h5 hG h2 hc ?_ ?_).symm
    · convert commute_total_chord_three (K := K) 1 2 0 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 0,
        HorizontalAlgebra.chord_comm (k := K) (1 : Fin 3) 0]
      abel
    · convert commute_total_chord_three (K := K) 0 2 1 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 1]
      abel
  · refine (hexagonSide_eq_expSeries h5 hG h2 hc ?_ ?_).symm
    · exact commute_total_chord_three (K := K) 0 1 2 (by decide) (by decide) (by decide)
    · convert commute_total_chord_three (K := K) 0 2 1 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 1]
      abel

/-- Over an algebraically closed field the hexagon equations hold exactly for the parameters with
`μ² = 24 c₂`. -/
theorem satisfiesHexagons_iff_sq_eq [IsAlgClosed K] (μ : K) :
    SatisfiesHexagons μ Φ ↔ μ ^ 2 = 24 * KV.Ass.coeff [0, 1] Φ := by
  refine ⟨fun h => ?_, satisfiesHexagons_of_sq_eq hG h5⟩
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (24 * KV.Ass.coeff [0, 1] Φ) (n := 2)
    (by norm_num)
  have h' := satisfiesHexagons_of_sq_eq hG h5 hν
  unfold SatisfiesHexagons at h h'
  simp only [inverse_eval hG h5] at h h'
  have e := hexagon_parameter_sq_eq h5 hG h.1 h'.1
  rw [smul_pow, smul_pow, hν] at e
  exact smul_right_injective K (pow_ne_zero 2 (inv_ne_zero (two_ne_zero' ℚ))) e

end FurtherTheorems.Furusho
