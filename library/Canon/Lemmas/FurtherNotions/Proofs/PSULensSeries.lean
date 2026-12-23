/-
The perturbative PSU(n) invariant of the lens spaces L(f, 1), with no hypothesis.
-/
import Canon.Bridge.Proofs.Lescop.WalkerValue
import Canon.Lemmas.FurtherNotions.LensSeries.LensSpace
import Canon.WRT.PerturbativeInvariant.Proofs.SlWeight

/-!
# The perturbative `PSU(n)` invariant of lens spaces

Surgery on the unknot with framing `f > 0` gives the lens space `L(f, 1)` with the orientation
opposite to that of the quotient of the 3-sphere. By Lê's theorem it has a perturbative `PSU(n)`
series, and the values of its quantum `PSU(n)` invariants at primes determine it.

## Main statements

* `FurtherNotions.isPerturbativePSUSeries_lens_iff`
-/

open scoped Manifold
open WRT

namespace FurtherNotions

/-- **The perturbative `PSU(n)` invariant of the lens spaces `L(f, 1)`**, for `n ≥ 2`, is
`q ^ (-n (n² - 1) s(1, f) / 2) ∏ ([i / f] / [i]) ^ (n - i)`, the product over `0 < i < n`, where
`[r] = (q ^ (r / 2) - q ^ (-r / 2)) / (q ^ (1 / 2) - q ^ (-1 / 2))`: for the orientation of the
surgery on the unknot with framing `f`. -/
theorem isPerturbativePSUSeries_lens_iff {n f : ℕ} (hn : 2 ≤ n) (hf : 0 < f)
    {M : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      M.carrier M.orientation) (x : PowerSeries ℚ) :
    IsPerturbativePSUSeries n M.carrier M.orientation x ↔
      x * ∏ i ∈ Finset.Ico 1 n, (PowerSeries.binomialSeries ℚ (i / 2 : ℚ) -
          PowerSeries.binomialSeries ℚ (-i / 2 : ℚ)) ^ (n - i) =
        PowerSeries.binomialSeries ℚ (-(n * (n ^ 2 - 1) * dedekindSum 1 f / 2)) *
          ∏ i ∈ Finset.Ico 1 n, (PowerSeries.binomialSeries ℚ (i / f / 2 : ℚ) -
            PowerSeries.binomialSeries ℚ (-i / f / 2 : ℚ)) ^ (n - i) := by
  have hdet : ((Knot.unknot.toSphere : Knot.Link (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1).linkingMatrix fun _ => (f : ℤ)).det =
      f := by
    rw [Matrix.det_unique]
    simp [Knot.Link.linkingMatrix]
  have hR := hM.isRationalHomologySphere_iff_det_ne_zero.2
    (hdet.trans_ne (Int.natCast_ne_zero.2 hf.ne'))
  have hh := (hM.firstHomologyOrder_eq hR).trans (congrArg Int.natAbs hdet)
  obtain ⟨y, hy, -⟩ := (slWeightSeries_eq_perturbativePSUSeries_proved n hn M hR).1
  obtain rfl := LensSeries.eq_lensSeries hM hf hh hy
  rw [LensSeries.mul_prod_eq_iff n hf.ne']
  exact ⟨LensSeries.eq_lensSeries hM hf hh, fun h => h ▸ hy⟩

end FurtherNotions
