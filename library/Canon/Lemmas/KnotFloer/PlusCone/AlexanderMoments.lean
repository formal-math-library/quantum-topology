/-
The moments of the gradings of a knot complex read from the Alexander polynomial.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Casson.Walker
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.KnotFloer.PlusCone.EulerSumMoments
import Canon.Lemmas.KnotFloer.PlusCone.TorsionSum

/-!
# The moments `∑ (-1) ^ M x * A x ^ j` and the symmetrised Alexander polynomial

When the sum `∑ (-1) ^ M x * t ^ A x` over the generators is symmetric under `t ↦ t⁻¹` with value
`1` at `t = 1`, there are finitely many generators, the moments of orders zero and one are `1` and
`0`, and the moment of order two is the number `Γ` of Walker's surgery formula.  This holds of
every complex `CFK^∞(K)`.

## Main results

* `KnotFloer.PlusCone.eulerMoment_of_isKnotComplex`: the three moments of a knot complex of `K`.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace KnotFloer.PlusCone

open HeegaardFloer.IsKnotFilteredComplex (eulerSum)
open Casson.IsWalkerInvariant (gamma)

variable {G : Type*} {M A : G → ℤ}

/-- A non-zero sum `∑ (-1) ^ M x * t ^ A x` has finitely many terms. -/
theorem finite_of_eulerSum_ne_zero (h : eulerSum M A ≠ 0) : Finite G := by
  by_contra hG
  refine h (finsum_of_infinite_support ?_)
  have hsupp : (Function.support fun x : G =>
      ((M x).negOnePow : ℤ) • (T (A x) : ℤ[T;T⁻¹])) = Set.univ := by
    refine Set.eq_univ_of_forall fun x hx => ?_
    have h : ((((M x).negOnePow : ℤ) • (T (A x) : ℤ[T;T⁻¹]))).coeff (A x) = 0 := by simp only at hx; rw [hx]; rfl
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T_apply, if_pos rfl, smul_eq_mul,
      mul_one] at h
    exact Units.ne_zero _ h
  rw [hsupp, Set.infinite_univ_iff]
  exact not_finite_iff_infinite.1 hG

/-- A knot complex with symmetric Euler sum of value one at one has moments `1`, `0` and `Γ`. -/
theorem eulerMoment_of_symmetric {C : KnotComplex G}
    (hinv : invert (eulerSum C.maslov C.alexander) = eulerSum C.maslov C.alexander)
    (hone : eval₂ (RingHom.id ℤ) 1 (eulerSum C.maslov C.alexander) = 1) :
    eulerMoment C 0 = 1 ∧ eulerMoment C 1 = 0 ∧
      (eulerMoment C 2 : ℚ) = gamma (eulerSum C.maslov C.alexander) := by
  have : Finite G := finite_of_eulerSum_ne_zero fun h =>
    zero_ne_one (α := ℤ) (by rw [← hone, h, map_zero])
  have := Fintype.ofFinite G
  simpa only [eulerMoment, finsum_eq_sum_of_fintype, pow_zero, mul_one, pow_one] using
    moments_eulerSum hinv hone

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}
  {J : D.StructurePath}

/-- The moments of a complex `CFK^∞(K)` are `1`, `0` and the number `Γ` of an Alexander
polynomial of the complement of `K`. -/
theorem eulerMoment_of_isKnotComplex {C} (hC : IsKnotComplex K D z J C) :
    eulerMoment C 0 = 1 ∧ eulerMoment C 1 = 0 ∧
      ∃ Δ : ℤ[T;T⁻¹], Alexander.IsAlexanderPolynomial ↥K.complement Δ ∧
        (eulerMoment C 2 : ℚ) = gamma Δ := by
  obtain ⟨_, _, h⟩ := hC
  obtain ⟨h0, h1, h2⟩ := eulerMoment_of_symmetric h.euler.2.1 h.euler.2.2
  exact ⟨h0, h1, _, h.euler.1, h2⟩

end KnotFloer.PlusCone

end
