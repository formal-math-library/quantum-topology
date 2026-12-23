import Canon.Lemmas.FloerLinks.Greene.TorsionCoefficients
import Canon.Published2.LensSpaceCorrection.Torsion

/-!
# Torsion coefficients

The proofs on lens space surgeries write the torsion coefficient of a Laurent polynomial as a sum
over its coefficients, the official version as a sum over the positive integers.

## Main results

* `Published2.Links.LensSpace.torsionValue_eq_torsionCoefficient`
-/

open scoped LaurentPolynomial

namespace Published2.Links.LensSpace

/-- The torsion coefficients of the proofs are the official ones, for every Laurent polynomial and
every integer. -/
theorem torsionValue_eq_torsionCoefficient (Δ : ℤ[T;T⁻¹]) (n : ℤ) :
    FloerLinks.Greene.torsionValue Δ n = LensSpaceCorrection.torsionCoefficient Δ n := by
  let f : ℤ → ℤ := fun x => max (x - |n|) 0 * Δ.coeff x
  let g : ℕ → ℤ := fun j => |n| + j
  have hg : Function.Injective g := fun i j h => by simpa [g] using h
  have hf : Function.support f ⊆ Set.range g := fun x hx => by
    have h : 0 < x - |n| := by
      by_contra h
      exact hx (by simp [f, max_eq_right (not_lt.1 h)])
    exact ⟨(x - |n|).toNat, by simp only [g]; omega⟩
  calc FloerLinks.Greene.torsionValue Δ n = ∑ᶠ x, f x :=
        (finsum_eq_sum_of_support_subset f fun x hx => by
          simpa using right_ne_zero_of_mul hx).symm
    _ = ∑ᶠ x ∈ Set.range g, f x := by
        rw [finsum_mem_def, Set.indicator_eq_self.2 hf]
    _ = ∑ᶠ j, f (g j) := finsum_mem_range hg
    _ = LensSpaceCorrection.torsionCoefficient Δ n := finsum_congr fun j => by simp [f, g]

end Published2.Links.LensSpace
