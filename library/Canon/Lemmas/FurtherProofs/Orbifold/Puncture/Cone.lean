/-
Points of a four-orbifold near which it is a cone.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap

/-!
# Cones over three-orbifolds

Near a point the metric of a four-orbifold with a bundle may be that of a cone over a closed
three-orbifold, and some connection may not depend on the radius.  In the time which is minus the
logarithm of the radius the punctured neighbourhood is then conformal to one half of a cylinder.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsConeAt F N q c r`: near `q` the orbifold is a cone
  over the slice `N`.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4}

/-- The map `c` identifies the times after `0` of the cylinder over `N` with a neighbourhood of `q`
without this point, which is the limit of large times.  The curves in the direction of the time are
straight in some chart.  Lengths are divided by the distance from `q`, which is `r` at the time `0`,
and some connection of `F` does not depend on the time. -/
structure IsConeAt (F : QuaternionBundle T) (N : SliceDatum J) (q : M)
    (c : OpenPartialHomeomorph (ℝ × N.Slice) M) (r : ℝ) : Prop where
  source_eq : c.source = {p | 0 < p.1}
  notMem : q ∉ c.target
  mem_nhds (R : ℝ) : insert q (c '' {p | R < p.1}) ∈ 𝓝 q
  tendsto : Tendsto c (comap Prod.fst atTop) (𝓝 q)
  isPositive : N.frame.cylinder.IsPositive T c
  radius_pos : 0 < r
  exists_rays : ∃ P : EuclideanSpace ℝ (Fin 4) → Cover I M,
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ∞ P 0 ∧
      ∀ θ, ‖θ‖ = 1 → ∃ y, ∀ t, 0 < t → proj (P ((r * Real.exp (-t)) • θ)) = c (t, y)
  exists_static : ∃ (U : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (B : ℝ × N.Slice → Matrix (Fin 4) (Fin 4) ℝ) (b : ℝ × N.Slice → PropertyP.FormSpace),
    N.bundle.cylinder.IsBundleMap F c U B b ∧
      (∀ p, 0 < p.1 → B p * (B p)ᵀ = (r * Real.exp (-p.1)) ^ 2 • 1) ∧
        ∃ (A : M → PropertyP.FormSpace) (β : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
          F.IsConnection A ∧
            ∀ p, 0 < p.1 → formMap (B p) (U p).symm (A (c p)) + b p = liftForm (β p.2)

end FurtherProofs.Orbifold.QuaternionBundle
