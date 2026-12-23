/-
Signs of operators to which their limits are glued.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns

/-!
# Signs of operators and of their limits

If the limit of an operator at an end is glued to it, then it does not change.  So its sign is the
product with the sign of the limit.

## Main results

* `FurtherProofs.InstantonKnot.eq_of_corner_eq`: operators without further unknowns and equations.
* `FurtherProofs.InstantonKnot.Multiplies.eq_of_isSplitting`: the sign of an operator with a given
  limit is a product.
-/


namespace FurtherProofs.InstantonKnot

variable {ι : Type*} {l : Filter ι} {E F E₀ F₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {P : ι → Pieces E F (E × E₀) (F × F₀)} {χ : ℤ}
  {𝒟 𝒟₁ : Set (E →L[ℝ] F)} {𝒟₀ : Set (E₀ →L[ℝ] F₀)} {σ σ₁ : BorderFunction E F}
  {σ₀ : BorderFunction E₀ F₀}

/-- Operators without further unknowns and equations are given by their corners. -/
theorem eq_of_corner_eq {S S' : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ)}
    (h : corner S = corner S') : S = S' := by
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ => Prod.ext ?_ (Subsingleton.elim _ _)
  obtain rfl : v = 0 := Subsingleton.elim _ _
  exact DFunLike.congr_fun h u

/-- If the operator `S` has the limit `S₀` at an end, then glueing `S₀` to `S` gives `S` again. -/
theorem Multiplies.eq_of_isSplitting [l.NeBot] (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₀ σ₀)
    {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ)} {S₀ : E₀ × (Fin 0 → ℝ) →L[ℝ] F₀ × (Fin 0 → ℝ)}
    (hS : corner S ∈ 𝒟) (hS₁ : corner S ∈ 𝒟₁) (hS₀ : corner S₀ ∈ 𝒟₀) (i : S.IsInvertible)
    (i₀ : S₀.IsInvertible)
    (hP : IsSplitting l P (fun _ => corner S) ((corner S).prodMap (corner S₀))) :
    σ S = χ * (σ₁ S * σ₀ S₀) := by
  obtain ⟨ε, hε, h1⟩ := h S S₀ hS₁ hS₀ i i₀
  obtain ⟨a, h2, h3⟩ := (h1.and (hP ε hε)).exists
  have h4 : (P a).glued (corner S) (together S S₀) = S := eq_of_corner_eq <| by
    ext u
    have h4 : together S S₀ (0, 0) = 0 := map_zero (together S S₀)
    rw [corner_apply, Pieces.glued_apply, h4]
    exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
  have h5 := h2 _ hS h3
  rw [h4, zero_mul, pow_zero, one_mul] at h5
  exact h5

end FurtherProofs.InstantonKnot
