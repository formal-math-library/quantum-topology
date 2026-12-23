/-
Closed braids are independent products of closed cycles.
-/
import Canon.Lemmas.Homfly.Annulus.LinkingFunctional
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Annulus.SchurValues

/-!
# Turaev's independence for closed braids in the annulus

A multiplicative map from polynomials that sends the variables to the closures of the cycles is
injective when `v` is transcendental over a field containing `x` and `s`, and `s` is
transcendental: the functionals of parallel circles separate the monomials.

## Main results

* `Homfly.Annulus.polynomialMap_closure_injective`: injectivity.
* `Homfly.Annulus.map_weightedHomogeneous_eq_closureSpan`: the degree `n` goes onto the span of
  the closures of the braids on `n` strands.
-/

noncomputable section

namespace Homfly.Annulus

open MvPolynomial

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}
  {f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v z}
  (hmul : ∀ p q, f (p * q) = mul x v z (f p) (f q))
  (hf1 : f 1 = ClosedSkein.mk x v z (ClosedLink.empty region))
  (hX : ∀ j, f (X j) = braidClosure x v z
    ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod)

include hmul hf1 hX in
/-- The polynomials of degree `n` fill the span of the closures of the braids on `n` strands. -/
theorem map_weightedHomogeneous_eq_closureSpan (n : ℕ) :
    (weightedHomogeneousSubmodule R (fun i : ℕ => i + 1) n).map f = closureSpan x v z n := by
  rw [← range_closure]
  exact map_weightedHomogeneousSubmodule_eq_range
    (a := fun j => braidClosure x v z
      ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod)
    (closure x v z) (closure_one_zero v) (closure_ofBraid_mul_comm v) (closure_cast_mul_cycle v) hmul hf1 hX n

variable (hz : IsUnit z) {K : Type*} [Field K] {φ : R →+* K} (hφ : Function.Injective φ)
  {x' v' s' : Kˣ} (hx : φ (x : R) = (x' : K)) (hv : φ (v : R) = (v' : K))
  (hzz : φ z = (s' : K) - (s' : K)⁻¹) {k : Subfield K} (hvt : Transcendental k (v' : K))
  (hst : Transcendental ℤ (s' : K)) (hxk : (x' : K) ∈ k) (hsk : (s' : K) ∈ k)

include hmul hf1 hX hz hφ hx hv hzz hvt hst hxk hsk in
/-- **The polynomial map onto the closed braids is injective.** -/
theorem polynomialMap_closure_injective : Function.Injective f := by
  have hv2 : (v' : K) ^ 2 ≠ 1 := fun h => hvt ⟨Polynomial.X ^ 2 - 1,
    (Polynomial.monic_X_pow_sub_C (1 : k) two_ne_zero).ne_zero, by simp [h]⟩
  obtain ⟨g, hg0, hg⟩ := exists_linkingFunctional hz φ hx hv hzz hv2
    (planeValue (F := Set.univ) x v hz) (planeValue_mk x v hz)
  exact polynomialMap_injective (x := x) (z := z) (μ := mul x v z)
    (a := fun j => braidClosure x v z
      ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod)
    (closure x v z) (closure_one_zero v) (closure_ofBraid_mul_comm v) (closure_cast_mul_cycle v)
    hmul hf1 hX (σ := φ) hφ hvt hst hxk hsk g hg0 fun m j β => by rw [closure_ofBraid, hg]

end Homfly.Annulus
