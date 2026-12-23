/-
Coordinates on the Lie algebra of type `A₁` given by generators and relations.
-/
import Canon.Lemmas.Gauge.Serre

/-!
# The Lie algebra of type `A₁` in its basis `E`, `F`, `H`

* `Gauge.serreA1_relations`: the brackets of the three generators.
* `Gauge.exists_serreA1_coordinates`: the coordinate functionals.
* `Gauge.serreA1_ad_E_pow_three`, `Gauge.serreA1_ad_F_pow_three`: `ad E` and `ad F` are nilpotent.
-/

noncomputable section

namespace Gauge

open CartanMatrix

local instance : LieRing (Module.End ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1))) :=
  LieRing.ofAssociativeRing

/-- The brackets of the generators of the Lie algebra of type `A₁`. -/
theorem serreA1_relations :
    ⁅serreH (CartanMatrix.A 1) 0, serreE (CartanMatrix.A 1) 0⁆ =
        (2 : ℂ) • serreE (CartanMatrix.A 1) 0 ∧
      ⁅serreH (CartanMatrix.A 1) 0, serreF (CartanMatrix.A 1) 0⁆ =
        (-2 : ℂ) • serreF (CartanMatrix.A 1) 0 ∧
      ⁅serreE (CartanMatrix.A 1) 0, serreF (CartanMatrix.A 1) 0⁆ =
        serreH (CartanMatrix.A 1) 0 := by
  obtain ⟨φ, hφ, hH, hE, hF⟩ := exists_serre_lift_sl2
  have hi := injective_of_serre_lift_sl2 φ hH hE hF
  refine ⟨hi ?_, hi ?_, hi ?_⟩ <;> simp only [hφ, map_smul, hH, hE, hF] <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2H, sl2E, sl2F, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

/-- Every element is a combination of `E`, `F` and `H` by three coordinate functionals. -/
theorem exists_serreA1_coordinates :
    ∃ a b c : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1)),
      (a (serreE (CartanMatrix.A 1) 0) = 1 ∧ a (serreF (CartanMatrix.A 1) 0) = 0 ∧
        a (serreH (CartanMatrix.A 1) 0) = 0) ∧
      (b (serreE (CartanMatrix.A 1) 0) = 0 ∧ b (serreF (CartanMatrix.A 1) 0) = 1 ∧
        b (serreH (CartanMatrix.A 1) 0) = 0) ∧
      (c (serreE (CartanMatrix.A 1) 0) = 0 ∧ c (serreF (CartanMatrix.A 1) 0) = 0 ∧
        c (serreH (CartanMatrix.A 1) 0) = 1) ∧
      ∀ x, x = a x • serreE (CartanMatrix.A 1) 0 + b x • serreF (CartanMatrix.A 1) 0 +
        c x • serreH (CartanMatrix.A 1) 0 := by
  obtain ⟨φ, -, hH, hE, hF⟩ := exists_serre_lift_sl2
  let entry : Fin 2 → Fin 2 → Module.Dual ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1)) :=
    fun i j => (Matrix.entryLinearMap ℂ ℂ i j).comp φ
  have he : ∀ i j x, entry i j x = φ x i j := fun i j x => rfl
  refine ⟨entry 0 1, entry 1 0, entry 0 0, ?_, ?_, ?_, fun x => ?_⟩
  · simp [he, hH, hE, hF, sl2H, sl2E, sl2F]
  · simp [he, hH, hE, hF, sl2H, sl2E, sl2F]
  · simp [he, hH, hE, hF, sl2H, sl2E, sl2F]
  · have hx : x ∈ Submodule.span ℂ ({serreH (CartanMatrix.A 1) 0, serreE (CartanMatrix.A 1) 0,
        serreF (CartanMatrix.A 1) 0} : Set (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1))) := by
      rw [serreA1_span_eq_top]
      exact Submodule.mem_top
    obtain ⟨p, q, r, rfl⟩ := Submodule.mem_span_triple.mp hx
    simp only [map_add, map_smul, he, hH, hE, hF]
    simp [sl2H, sl2E, sl2F]
    abel

/-- `(ad E)³ = 0`. -/
theorem serreA1_ad_E_pow_three :
    LieAlgebra.ad ℂ _ (serreE (CartanMatrix.A 1) 0) ^ 3 = 0 := by
  obtain ⟨h1, h2, h3⟩ := serreA1_relations
  obtain ⟨a, b, c, -, -, -, hx⟩ := exists_serreA1_coordinates
  have hh : ⁅serreE (CartanMatrix.A 1) 0, serreH (CartanMatrix.A 1) 0⁆ =
      (-2 : ℂ) • serreE (CartanMatrix.A 1) 0 := by rw [← lie_skew, h1, neg_smul]
  refine LinearMap.ext fun x => ?_
  rw [hx x]
  simp [pow_succ, lie_add, lie_smul, lie_neg, h3, hh]

/-- `(ad F)³ = 0`. -/
theorem serreA1_ad_F_pow_three :
    LieAlgebra.ad ℂ _ (serreF (CartanMatrix.A 1) 0) ^ 3 = 0 := by
  obtain ⟨h1, h2, h3⟩ := serreA1_relations
  obtain ⟨a, b, c, -, -, -, hx⟩ := exists_serreA1_coordinates
  have hh : ⁅serreF (CartanMatrix.A 1) 0, serreH (CartanMatrix.A 1) 0⁆ =
      (2 : ℂ) • serreF (CartanMatrix.A 1) 0 := by rw [← lie_skew, h2, neg_smul, neg_neg]
  have he : ⁅serreF (CartanMatrix.A 1) 0, serreE (CartanMatrix.A 1) 0⁆ =
      -serreH (CartanMatrix.A 1) 0 := by rw [← lie_skew, h3]
  refine LinearMap.ext fun x => ?_
  rw [hx x]
  simp [pow_succ, lie_add, lie_smul, lie_neg, he, hh]

end Gauge

end
