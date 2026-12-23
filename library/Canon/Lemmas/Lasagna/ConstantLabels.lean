/-
Products of labels over the constant lasagna algebra.
-/
import Canon.Lemmas.Lasagna.ConstantTheory

/-!
# Products of labels

Over the constant lasagna algebra the product of the coefficients of the labels is linear in each
label, and it keeps its value when the labels are renumbered, with the Koszul sign, and when some
of them are replaced by the value of their diagram.

## Main results

* `Lasagna.ConstantTheory.prod_coefficient_update`: linearity in a label.
* `Lasagna.ConstantTheory.koszulSign_smul_prod_coefficient`: renumbering.
* `Lasagna.ConstantTheory.prod_coefficient_evaluate`: evaluation of a diagram.
-/

open scoped DirectSum Manifold

noncomputable section

namespace Lasagna.ConstantTheory

variable {R : Type} [CommRing R]

/-- The product of the coefficients is linear in each label. -/
theorem prod_coefficient_update {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℤ × ℤ}
    (v : ∀ i, Line R (d i)) (i : ι) (a b : R) (x y : Line R (d i)) :
    ∏ j, coefficient R (d j) (Function.update v i (a • x + b • y) j) =
      a * ∏ j, coefficient R (d j) (Function.update v i x j) +
        b * ∏ j, coefficient R (d j) (Function.update v i y j) := by
  have key : ∀ z, ∏ j, coefficient R (d j) (Function.update v i z j) =
      coefficient R (d i) z * ∏ j ∈ Finset.univ.erase i, coefficient R (d j) (v j) := fun z => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [key, key, key, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Renumbering the labels changes the product of their coefficients by the Koszul sign, which
counts only where the product is zero. -/
theorem koszulSign_smul_prod_coefficient {ι ι' : Type} [Fintype ι] [Fintype ι'] [LinearOrder ι]
    [LinearOrder ι'] (e : ι ≃ ι') {d : ι → ℤ × ℤ} {d' : ι' → ℤ × ℤ} {v : ∀ i, Line R (d i)}
    {v' : ∀ i, Line R (d' i)}
    (h : ∀ i, DirectSum.of (Line R) (d' (e i)) (v' (e i)) = DirectSum.of (Line R) (d i) (v i)) :
    (koszulSign e d : ℤ) • ∏ i, coefficient R (d' i) (v' i) = ∏ i, coefficient R (d i) (v i) := by
  have hc : ∀ i, coefficient R (d' (e i)) (v' (e i)) = coefficient R (d i) (v i) := fun i => by
    simpa only [totalCoefficient_of] using congrArg (totalCoefficient R) (h i)
  rw [← e.prod_comp, Finset.prod_congr rfl fun i _ => hc i]
  by_cases hd : ∀ i, d i = 0
  · rw [koszulSign_eq_one fun i j _ _ => by simp [hd i], Units.val_one, one_smul]
  · obtain ⟨i, hi⟩ := not_forall.1 hd
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (coefficient_of_ne R hi (v i)), smul_zero]

/-- Replacing labels by the value of their diagram keeps the product of the coefficients. -/
theorem prod_coefficient_evaluate {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {d₁ : ι₁ → ℤ × ℤ}
    {d₂ : ι₂ → ℤ × ℤ} (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (v₁ : ∀ i, Line R (d₁ i))
    (v₂ : ∀ i, Line R (d₂ i)) :
    coefficient R (S.degree 1 d₁) (scalar R _ (∏ i, coefficient R (d₁ i) (v₁ i))) *
        ∏ i, coefficient R (d₂ i) (v₂ i) =
      (∏ i, coefficient R (d₁ i) (v₁ i)) * ∏ i, coefficient R (d₂ i) (v₂ i) :=
  congrArg (· * _) (coefficient_scalar_prod (degree_one S d₁) v₁)

end Lasagna.ConstantTheory

end
