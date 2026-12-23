import Canon.Published2.TraceDimension

/-!
# The dimension of a module from one dual basis

For a trace all finite dual bases of a module give the same number, so the dimension can be read off
from any of them.
-/

open scoped ENNReal

namespace Published2

variable {A : Type*} [Ring A] [Algebra ℂ A] {τ : A →ₗ[ℂ] ℂ}
  {V : Type*} [AddCommGroup V] [Module A V]

/-- All finite dual bases give the same number. -/
theorem sum_dualBasis_eq (hτ : ∀ a b, τ (a * b) = τ (b * a)) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → V} {f : ι → V →ₗ[A] A} (hf : ∀ v, ∑ i, f i v • x i = v)
    {y : κ → V} {g : κ → V →ₗ[A] A} (hg : ∀ v, ∑ j, g j v • y j = v) :
    ∑ i, τ (f i (x i)) = ∑ j, τ (g j (y j)) := by
  have h₁ (i : ι) : τ (f i (x i)) = ∑ j, τ (g j (x i) * f i (y j)) := by
    conv_lhs => rw [← hg (x i)]
    simp
  have h₂ (j : κ) : τ (g j (y j)) = ∑ i, τ (f i (y j) * g j (x i)) := by
    conv_lhs => rw [← hf (y j)]
    simp
  simp only [h₁, h₂, hτ (g _ _)]
  exact Finset.sum_comm

/-- The dimension can be read off from any finite dual basis. -/
theorem traceDimension_eq (hτ : ∀ a b, τ (a * b) = τ (b * a)) {ι : Type*} [Fintype ι]
    {x : ι → V} {f : ι → V →ₗ[A] A} (hf : ∀ v, ∑ i, f i v • x i = v) :
    traceDimension τ V = ENNReal.ofReal (∑ i, τ (f i (x i))).re := by
  let e := (Fintype.equivFin ι).symm
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le (Fintype.card ι) (iInf_le_of_le (x ∘ e) (iInf_le_of_le (f ∘ e)
      (iInf_le_of_le (fun v => ?_) ?_)))
    · exact (e.sum_comp fun i => f i v • x i).trans (hf v)
    · exact (congrArg (fun z : ℂ => ENNReal.ofReal z.re)
        (e.sum_comp fun i => τ (f i (x i)))).le
  · refine le_iInf fun n => le_iInf fun y => le_iInf fun g => le_iInf fun hg => ?_
    rw [sum_dualBasis_eq hτ hf hg]

/-- Without a finite dual basis the dimension is infinite. -/
theorem traceDimension_eq_top_iff : traceDimension τ V = ∞ ↔
    ¬∃ (n : ℕ) (x : Fin n → V) (f : Fin n → V →ₗ[A] A), ∀ v, ∑ i, f i v • x i = v := by
  simp [traceDimension]

end Published2
