/-
Integral cochains read in the rational numbers.
-/
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Integral cochains read in the rational numbers

## Main results

* `AlgebraicTopology.ratCochain`: the change of coefficients, with its naturality.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- An integral cochain with its values read as rational numbers. -/
def ratCochain (φ : singularCochain X ℤ k) : singularCochain X ℚ k := fun σ => (φ σ : ℚ)

/-- The values of a cochain read in the rational numbers. -/
theorem ratCochain_apply (φ : singularCochain X ℤ k)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) : ratCochain φ σ = (φ σ : ℚ) := rfl

/-- Reading in the rational numbers commutes with differences. -/
theorem ratCochain_sub (φ ψ : singularCochain X ℤ k) :
    ratCochain (φ - ψ) = ratCochain φ - ratCochain ψ := by
  funext σ
  simp [ratCochain]

/-- Reading in the rational numbers commutes with sums. -/
theorem ratCochain_add (φ ψ : singularCochain X ℤ k) :
    ratCochain (φ + ψ) = ratCochain φ + ratCochain ψ := by
  funext σ
  simp [ratCochain]

/-- Reading in the rational numbers commutes with integral multiples. -/
theorem ratCochain_smul (n : ℤ) (φ : singularCochain X ℤ k) :
    ratCochain (n • φ) = (n : ℚ) • ratCochain φ := by
  funext σ
  simp [ratCochain]

/-- Reading in the rational numbers commutes with the coboundary. -/
theorem ratCochain_singularCoboundary (φ : singularCochain X ℤ k) :
    ratCochain (singularCoboundary ℤ X ℤ k φ) = singularCoboundary ℚ X ℚ k (ratCochain φ) := by
  funext σ
  simp only [ratCochain, singularCoboundary_apply_eq_sum, zsmul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

/-- Reading in the rational numbers commutes with pull-backs. -/
theorem ratCochain_singularCochainMap (f : C(X, Y)) (φ : singularCochain Y ℤ k) :
    ratCochain (singularCochainMap ℤ ℤ k f φ) = singularCochainMap ℚ ℚ k f (ratCochain φ) := rfl

/-- Reading in the rational numbers keeps the sets of vanishing. -/
theorem IsVanishingOn.ratCochain {φ : singularCochain X ℤ k} {S : Set X}
    (h : IsVanishingOn φ S) : IsVanishingOn (ratCochain φ) S := fun σ hσ => by
  simp [AlgebraicTopology.ratCochain, h σ hσ]

/-- The value on a chain of a cochain read in the rational numbers. -/
theorem linearCombination_ratCochain (φ : singularCochain X ℤ k) (c : singularChain X k) :
    Finsupp.linearCombination ℤ (ratCochain φ) c = (Finsupp.linearCombination ℤ φ c : ℚ) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum, ratCochain,
    zsmul_eq_mul, Int.cast_mul, Int.cast_id]

end AlgebraicTopology
