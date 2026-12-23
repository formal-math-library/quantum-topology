/-
The signs of crossings of curves in space over the plane.
-/
import Canon.Lemmas.Links3.Knot.IntervalBundle

/-!
# Crossings in space

Space is an interval bundle over the plane, with the vertical projection.  There the sign of a
crossing can be read off the velocities and the heights of the two branches.

## Main results

* `Published3.nonempty_intervalBundle_vertProj`: space is an interval bundle over the plane.
* `Published3.isPositiveCrossing_vertProj_iff`: the sign of a crossing in space.
-/

open Set
open scoped Manifold ContDiff

namespace Published3

open Diagram SpaceCharts

/-- The coordinates `(x, y, 2 / π * arctan z)` of space are product coordinates. -/
theorem isProductChart_slab : IsProductChart (Manifold.Orientation.euclidean 3)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj slab (OpenPartialHomeomorph.refl _) where
  contMDiffOn := contDiff_slab.contMDiff.contMDiffOn
  preservesAt q _ := preserves_slab q
  base := ⟨contMDiffOn_id, contMDiffOn_id⟩
  domain := slab_domain
  vertProj_eq _ _ := rfl

/-- Space is an interval bundle over the plane. -/
theorem nonempty_intervalBundle_vertProj : Nonempty (IntervalBundle
    (Manifold.Orientation.euclidean 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj) :=
  ⟨⟨.inl isSmoothFiberBundle_vertProj, {(slab, OpenPartialHomeomorph.refl _)},
    by rintro _ rfl; exact isProductChart_slab, fun _ _ => ⟨_, rfl, mem_univ _⟩,
    by rintro _ rfl _ rfl _ -; rfl⟩⟩

/-- The sign of a crossing in space is the sign of the determinant of the two projected velocities
times the difference of the heights. -/
theorem isPositiveCrossing_vertProj_iff {c d : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u v : EuclideanSpace ℝ (Fin 3)} {s t : ℝ} (hc : HasDerivAt c u s) (hd : HasDerivAt d v t)
    (h : vertProj (c s) = vertProj (d t)) : IsPositiveCrossing (Manifold.Orientation.euclidean 3)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) vertProj c d s t ↔
        0 < planeDet (vertProj u) (vertProj v) * (c s 2 - d t 2) := by
  rw [isPositiveCrossing_iff isProductChart_slab hc.differentiableAt.mdifferentiableAt
    hd.differentiableAt.mdifferentiableAt h (mem_univ _) (mem_univ _)]
  have h1 {c : ℝ → EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
      (hc : HasDerivAt c u s) :
      deriv (OpenPartialHomeomorph.refl _ ∘ vertProj ∘ c) s = vertProj u :=
    (vertProjL.hasFDerivAt.comp_hasDerivAt s hc).deriv
  have h2 : 0 < slab (c s) 2 - slab (d t) 2 ↔ 0 < c s 2 - d t 2 := by
    change 0 < 2 / Real.pi * Real.arctan (c s 2) - 2 / Real.pi * Real.arctan (d t 2) ↔ _
    rw [sub_pos, sub_pos, mul_lt_mul_iff_right₀ (by positivity), Real.arctan_strictMono.lt_iff_lt]
  have h3 : slab (c s) 2 - slab (d t) 2 < 0 ↔ c s 2 - d t 2 < 0 := by
    change 2 / Real.pi * Real.arctan (c s 2) - 2 / Real.pi * Real.arctan (d t 2) < 0 ↔ _
    rw [sub_neg, sub_neg, mul_lt_mul_iff_right₀ (by positivity), Real.arctan_strictMono.lt_iff_lt]
  rw [h1 hc, h1 hd, mul_pos_iff, mul_pos_iff, h2, h3]

end Published3
