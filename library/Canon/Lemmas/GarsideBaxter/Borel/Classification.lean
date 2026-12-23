/-
Simple objects of category O.
-/
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Borel.Rational
import Canon.Lemmas.GarsideBaxter.Borel.SimpleObjects

/-!
# Simple objects of category `O`

The highest ℓ-weight of an object of category `O` is rational, and a simple object of category
`O` is of highest ℓ-weight for exactly one rational ℓ-weight.

## Main statements

* `GarsideBaxter.Borel.isRationalLWeight_of_isCategoryO`.
* `GarsideBaxter.Borel.existsUnique_isSimpleOfLWeight`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

include hC hind hq

/-- The highest ℓ-weight of a nonzero object of category `O` is rational. -/
theorem isRationalLWeight_of_isCategoryO [Nontrivial V] (hV : QuantumAffine.Borel.IsCategoryO C q V)
    {Ψ : I → PowerSeries ℂ} (hΨ : QuantumAffine.Borel.IsHighestLWeight C q V Ψ) :
    QuantumAffine.Borel.IsRationalLWeight Ψ := by
  obtain ⟨ω, v, hv0, -, -, hv, hx, hφ, -⟩ := exists_highestVector hC hind hq hΨ
  exact isRationalLWeight_of_finite_weightSpace hC hind hq hv0 hv hx hφ fun _ => hV.2.1 _

/-- **A simple object of category `O` has exactly one highest ℓ-weight, a rational one.** -/
theorem existsUnique_isSimpleOfLWeight (hV : QuantumAffine.Borel.IsCategoryO C q V)
    (hs : IsSimpleModule (borel C q) V) :
    ∃! Ψ : I → PowerSeries ℂ, QuantumAffine.Borel.IsRationalLWeight Ψ ∧
      QuantumAffine.Borel.IsSimpleOfLWeight C q V Ψ := by
  have := IsSimpleModule.nontrivial (borel C q) V
  obtain ⟨Ψ, hΨ⟩ := exists_isSimpleOfLWeight_of_isSimpleModule V hC hind hq hV hs
  exact ⟨Ψ, ⟨isRationalLWeight_of_isCategoryO hC hind hq hV hΨ.2, hΨ⟩,
    fun Φ hΦ => IsHighestLWeight.unique hC hind hq hΦ.2.2 hΨ.2⟩

end Borel

end GarsideBaxter
