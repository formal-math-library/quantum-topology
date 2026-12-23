import Canon.Lemmas.Jacobi.GaussianParts.ColouredDiffOp
import Canon.Lemmas.Jacobi.GaussianParts.GroupLike
import Canon.Lemmas.Jacobi.GaussianParts.IntegralParts
import Canon.Lemmas.Jacobi.GaussianParts.Perturbation

/-!
# Wheeling and the formal Gaussian integral

Wheeling at every colour takes the exponential of a quadratic times wheels elements to a series
that is Gaussian for the same quadratic. Its integral times the self pairing of the wheels
elements is the integral of the series itself.

## Main results

* `Jacobi.GaussianParts.isGaussian_wheelingOver`.
* `Jacobi.GaussianParts.gaussianIntegral_wheelingOver`.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

/-- Products of wheels elements are balanced. -/
theorem prod_wheelsColour_mem_balancedSeries (l : List (Colour q)) :
    (l.map (wheelsColour k)).prod ∈ balancedSeries k q :=
  Submonoid.list_prod_mem _ fun G hG => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hG
    exact wheelsColour_mem_balancedSeries c

/-- Products of wheels elements at mapped colours are group-like. -/
theorem prod_map_wheelsColour_mem_groupLikeSeries (f : Colour p → Colour q)
    (l : List (Colour p)) : (l.map fun c => wheelsColour k (f c)).prod ∈ groupLikeSeries k q :=
  Submonoid.list_prod_mem _ fun G hG => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hG
    exact wheelsColour_mem_groupLikeSeries _

/-- A product of wheels elements has constant term one. -/
theorem component_zero_prod_wheelsColour (l : List (Colour q)) :
    GradedCompletion.component _ 0 (l.map (wheelsColour k)).prod = 1 := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, GradedCompletion.component_zero_one]
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, GradedCompletion.component_zero_mul, ih,
      component_zero_wheelsColour, one_mul]

/-- A change of colours of a product of wheels elements. -/
theorem map_recolourHom_prod_wheelsColour (f : Colour p → Colour q) (l : List (Colour p)) :
    GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f)
        (l.map (wheelsColour k)).prod =
      (l.map fun c => wheelsColour k (f c)).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun c _ => map_recolourHom_wheelsColour f c)

/-- The barred wheels elements times the plain ones. -/
theorem barPlainSeries_prod_wheelsColour (l m : List (Colour p)) :
    barPlainSeries (l.map (wheelsColour k)).prod (m.map (wheelsColour k)).prod =
      (l.map fun a => wheelsColour k (Fin.castAdd p a)).prod *
        (m.map fun c => wheelsColour k (Fin.natAdd p c)).prod := by
  rw [barPlainSeries, map_recolourHom_prod_wheelsColour, map_recolourHom_prod_wheelsColour]

/-- **Wheeling at every colour keeps Gaussian series.** -/
theorem isGaussian_wheelingOver {Λ : Matrix (Colour p) (Colour p) k} (hΛ : Λ.IsSymm)
    (cols : List (Colour p)) {W : GradedCompletion (degreePart k (colourKinds p))}
    (hW : ∀ d, GradedCompletion.component _ d W =
      wheelingOver k (colourKinds p) (List.finRange p) (fun _ _ => Or.inl rfl)
        (GradedCompletion.component _ d (quadraticExp Λ * (cols.map (wheelsColour k)).prod))) :
    IsGaussian Λ W :=
  isGaussian_of_colouredDiffOp ((List.finRange p).map (wheelsColour k)).prod _ W hΛ
    (prod_wheelsColour_mem_balancedSeries _) (prod_wheelsColour_mem_balancedSeries _) fun d =>
      (hW d).trans (wheelingOver_eq_sum _ _ (GradedCompletion.component_mem d _))

/-- **Wheeling and the formal Gaussian integral.** -/
theorem gaussianIntegral_wheelingOver {Λ : Matrix (Colour p) (Colour p) k} (hΛ : Λ.IsSymm)
    (hu : IsUnit Λ.det) (cols : List (Colour p))
    {W : GradedCompletion (degreePart k (colourKinds p))}
    (hW : ∀ d, GradedCompletion.component _ d W =
      wheelingOver k (colourKinds p) (List.finRange p) (fun _ _ => Or.inl rfl)
        (GradedCompletion.component _ d (quadraticExp Λ * (cols.map (wheelsColour k)).prod))) :
    gaussianIntegral Λ W * pairingSeries (firstMatrix Λ)
        (((List.finRange p).map fun a => wheelsColour k (Fin.castAdd p a)).prod *
          (cols.map fun c => wheelsColour k (Fin.natAdd p c)).prod) =
      gaussianIntegral Λ (quadraticExp Λ * (cols.map (wheelsColour k)).prod) := by
  have hC := prod_wheelsColour_mem_balancedSeries (k := k) (List.finRange p)
  have hF := prod_wheelsColour_mem_balancedSeries (k := k) cols
  rw [← barPlainSeries_prod_wheelsColour, gaussianIntegral_mul_pairingSeries_of_perturbation
    ((balancedSeries k (p + p)).mul_mem (map_recolourHom_mem_balancedSeries _ hC)
      (map_recolourHom_mem_balancedSeries _ hF))
    (by
      rw [map_recolourHom_prod_wheelsColour, map_recolourHom_prod_wheelsColour]
      refine (groupLikeSeries k (p + p)).mul_mem ?_ ?_ <;>
        exact prod_map_wheelsColour_mem_groupLikeSeries _ _)
    (gaussianPerturbation_of_colouredDiffOp _ _ W hΛ hC hF fun d =>
      (hW d).trans (wheelingOver_eq_sum _ _ (GradedCompletion.component_mem d _))),
    pairingSeries_stages hΛ hu hC hF (component_zero_prod_wheelsColour _),
    gaussianIntegral_eq_pairingSeries, gaussianPerturbation_quadraticExp_mul]

end GaussianParts

end Jacobi

end
