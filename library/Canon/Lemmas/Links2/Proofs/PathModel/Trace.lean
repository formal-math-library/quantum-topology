import Canon.Lemmas.Links2.Proofs.PathModel.StringAlgebra
import Canon.Other.Proofs.Lemmas.Subfactor.PathModel.State

/-!
# The Markov functional of the path model

## Main statements

* `Published2.Links.PathModel.state_levelEquiv`: the Markov functional of the path model is the
  official trace of the string algebra of the half-line on which the model lives.
-/

namespace Published2.Links.PathModel

open Canon.PathModel Published2.Paragroup

variable {δ : ℝ}

/-- The half-line has a single edge from outside. -/
instance uniqueStart : Unique (Σ j : Vertex δ, {_x : Unit // j.1 = 0}) where
  default := ⟨⟨0, fun _ hi => Nat.le_zero.1 hi ▸ one_pos⟩, ⟨(), rfl⟩⟩
  uniq := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl

/-- The Markov functional of the path model is the official trace of its string algebra. -/
theorem state_levelEquiv (hδ : IsAdmissible δ) (n : ℕ) (x : (stringGraph hδ).Level n) :
    state n (levelEquiv hδ n x) = (stringGraph hδ).levelTrace n x := by
  let e : (Σ j : Reach δ n, (stringGraph hδ).Path n j.1) ≃ Σ j, (stringGraph hδ).Path n j := {
    toFun q := ⟨q.1.1, q.2⟩
    invFun p := ⟨⟨p.1, (pathEquiv hδ n p.1 p.2).le_length⟩, p.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h1 : ∑ᶠ s : Σ j : Vertex δ, {_x : Unit // j.1 = 0}, s.1.weight = 1 := finsum_unique _
  have h2 : ∑ᶠ p : Σ j, (stringGraph hδ).Path n j, (p.1.weight : ℂ) * x p.1 p.2 p.2 =
      ∑ j : Reach δ n, j.1.weight * (x j.1).trace := by
    rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    simp_rw [Matrix.trace, Finset.mul_sum]
    rfl
  have h3 (j : Reach δ n) : (levelEquiv hδ n x j.1).trace = (x j.1).trace :=
    Equiv.sum_comp (pathEquiv hδ n j.1).symm fun p => x j.1 p p
  refine Eq.trans ?_ (congrArg₂ (fun a (b : ℝ) => a / ((δ ^ n * b : ℝ) : ℂ)) h2.symm h1.symm)
  rw [state_apply, mul_one, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_div, div_mul_eq_mul_div, h3]

end Published2.Links.PathModel
