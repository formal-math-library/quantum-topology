/-
The perturbative PSU(n) invariant of the lens spaces L(f, 1).
-/
import Canon.Lemmas.FurtherNotions.LensSeries.PSUValue
import Canon.Lemmas.WRT.RationalOhtsukiCongruence
import Canon.WRT.PerturbativeInvariant

/-!
# The perturbative `PSU(n)` invariant of the lens spaces `L(f, 1)`

Surgery on the unknot with framing `f > 0` gives the lens space `L(f, 1)` with the orientation
opposite to that of the quotient of the 3-sphere.  Where its quantum `PSU(n)` invariant has one
value, this has the series of the lens space as its expansion.

## Main results

* `FurtherNotions.LensSeries.isExpansion_of_isSurgery`: the expansion of the value at a prime.
* `FurtherNotions.LensSeries.eq_lensSeries`: there is no other perturbative `PSU(n)` series.
-/

open scoped Manifold
open QuantumGroup QuantumInvariant WRT WRT.Lie

namespace FurtherNotions.LensSeries

variable {n p f k : ℕ} {M : BordismB.ClosedOrientedManifold 3}
  (hM : Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => f⟩ :
    Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    M.carrier M.orientation)
  (hf : 0 < f) (hh : Manifold3.firstHomologyOrder M.carrier = f)
include hM hf hh

/-- The one value of the quantum `PSU(n)` invariant of the lens space at a prime `p > f` has the
series of the lens space as its expansion. -/
theorem isExpansion_of_isSurgery (hp : p.Prime) (hfp : f < p) (hk : k ≤ p - 2) {t : ℂ}
    (ht : ∀ s, IsPSUValue n p M.carrier M.orientation s ↔ s = t) :
    IsCongruentAtPrime.IsExpansion n p (Manifold3.firstHomologyOrder M.carrier) t
      (lensSeries n f) k := by
  have := Fact.mk hp
  obtain ⟨b, w, e, hw⟩ := Knot.IntFramedLink.exists_isFramedClosure
    (⟨Knot.unknot.toSphere, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  obtain ⟨hn, hnp, hsimp, h0, hsub, N, ρ, col, w₀, -, -, hρ, hmod, -, -⟩ := (ht t).2 rfl
  rw [hh, ← (ht _).1 ⟨hn, hnp, hsimp, h0, hsub, N, ρ, col, w₀, b, w, hρ, hmod, ⟨1, _, e, hw, hM⟩,
    rfl⟩]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ((isCongr_formula_unknot (by omega) hnp hρ hw
    fun h => absurd (Nat.le_of_dvd hf h) (by omega)).mono hk).exists_congruence

/-- **The series of lens spaces.** A perturbative `PSU(n)` invariant of the lens space is its
series. -/
theorem eq_lensSeries {x : PowerSeries ℚ}
    (hx : IsPerturbativePSUSeries n M.carrier M.orientation x) : x = lensSeries n f := by
  refine PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext (a := fun i => PowerSeries.coeff i x)
    (b := fun i => PowerSeries.coeff i (lensSeries n f)) fun k N => ?_))
  obtain ⟨P, hP⟩ := hx.2 k
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P f) (max N (k + 3)) + 1)
  obtain ⟨t, ht, hc⟩ := hP p hp (hp.odd_of_ne_two (by omega)) (by omega)
  exact ⟨p, by omega, hp, _, _, Complex.isPrimitiveRoot_exp p hp.ne_zero, hc.2,
    (isExpansion_of_isSurgery hM hf hh hp (by omega) (by omega) ht).2⟩

end FurtherNotions.LensSeries
