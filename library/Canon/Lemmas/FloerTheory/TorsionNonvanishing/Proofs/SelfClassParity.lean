/-
Degrees from a generator to itself are even.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.HeegaardFloer.MaslovParity

/-!
# Parity of the self degrees

The parity of the index of a class is the product of the signs of the two tori at its ends.  So a
class from a generator to itself has even index, and each degree of a generator over itself is
even.

## Main results

* `FloerTheory.TorsionNonvanishing.even_maslov_self`: the index of such a class is even.
* `FloerTheory.TorsionNonvanishing.even_of_hasDegreeDifference_self`: the self degrees are even.
-/

open Set Function HeegaardFloer FloerAnalysis
open HeegaardFloer.ClassMaslov (cornerSign)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {D : PointedDiagram}

/-- **A class from a generator to itself has even index.** -/
theorem even_maslov_self (x : D.Generator)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) x}
    {μ : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) : Even μ := by
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  choose σ hσ using hp
  choose τ hτ using hq
  obtain rfl : (fun j => D.lower j (σ j)) = p := funext hσ
  obtain rfl : (fun j => D.upper j (τ j)) = q := funext hτ
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hpx.trans hqx.symm)
  have h := MaslovParity.negOnePow_eq_of_isMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses hμ hpx hρ hpx hρ
  rwa [Int.units_mul_self, Int.negOnePow_eq_one_iff] at h

/-- **The self degrees are even.** -/
theorem even_of_hasDegreeDifference_self {x : D.Generator} {m : ℤ}
    (h : D.HasDegreeDifference x x m) : Even m := by
  obtain ⟨φ, μ, nw, hμ, -, rfl⟩ := h
  rw [maslovDifference]
  exact (even_maslov_self x hμ).sub (even_two_mul _)

end FloerTheory.TorsionNonvanishing

end
