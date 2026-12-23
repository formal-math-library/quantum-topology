/-
One more handle of a planar handlebody, beyond a banded point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorChart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.HoleFunctions
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OuterCylinder
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct

/-!
# One more handle beyond a banded point

A handlebody in a thickened surface fills the part over a surface with a rim.  The surface grows
beyond the rim, round a hole next to a banded point, and the handlebody with it.  The growth lies in
the cylinder over the boundary of the handlebody.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.Arch o P i ρ κ`: the larger handlebody beyond the banded point `i`.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Metric
open Canon.Skein.LineKink (Space)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {S E : ExtendedSurface}

/-- **One more handle beyond a banded point.**  A handlebody `H`, mapped by `κ` to a thickened
surface, fills the part over `ρ ≥ 0`.  It grows beyond the rim, round the centre of a plane next to
the banded point `i`. -/
structure Arch (o : Manifold.Orientation (𝓡 2) F) (P : BandedPoints S) (i : Fin P.count)
    (ρ : F → ℝ) {H : ExtendedBordismB E S} (κ : H.toBordismB.carrier → F × ℝ) where
  /-- The plane at the rim. -/
  plane : ℝ × ℝ → F
  /-- The square of the distance from the hole. -/
  den : F → ℝ
  /-- The larger handlebody consists of the points `(x, t)` with `t² den x ≤ num x`. -/
  num : F → ℝ
  /-- The boundary of the larger handlebody. -/
  surface : ExtendedSurface
  /-- The part of the cylinder which belongs to the larger handlebody. -/
  inner : ExtendedBordismB S surface
  /-- The rest of the cylinder. -/
  outer : ExtendedBordismB surface S
  /-- The inclusion of the inner part. -/
  left : inner.toBordismB.carrier → (cylinder S.surface).carrier
  /-- The inclusion of the outer part. -/
  right : outer.toBordismB.carrier → (cylinder S.surface).carrier
  /-- The cylinder in the thickened surface. -/
  outside : (cylinder S.surface).carrier → F × ℝ
  /-- Coordinates round the hole. -/
  chart : Space → (cylinder S.surface).carrier
  /-- The levels of the coordinates. -/
  level : ℝ → ℝ
  /-- The rim is the line `y = 4` of the plane. -/
  isRimChart : IsRimChart ρ plane
  /-- The banded point lies on the rim. -/
  rim_eq : ∀ t ∈ Icc (-1 : ℝ) 1,
    κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) =
      (plane (3 + 3 / 2 * t, 4), 0)
  /-- The denominator is smooth. -/
  contMDiff_den : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ den
  /-- The numerator is smooth. -/
  contMDiff_num : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ num
  /-- The denominator vanishes in the centre of the hole only. -/
  den_pos : ∀ x, x ≠ plane (3, 0) → 0 < den x
  /-- The denominator vanishes in the centre of the hole. -/
  den_centre : den (plane (3, 0)) = 0
  /-- The centre of the hole does not belong to the larger surface. -/
  num_centre : num (plane (3, 0)) < 0
  /-- The quotient has compact superlevel sets. -/
  isCompact : ∀ s, IsCompact {x | s * den x ≤ num x}
  /-- The quotient has no critical point outside the larger surface. -/
  mfderiv_ne_zero : ∀ x, x ≠ plane (3, 0) → num x ≤ 0 →
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => num x / den x) x ≠ 0
  /-- The larger handlebody contains the handlebody in its interior. -/
  sq_mul_lt : ∀ q : F × ℝ, q.2 ^ 2 ≤ ρ q.1 → q.2 ^ 2 * den q.1 < num q.1
  /-- The larger surface goes round the hole. -/
  num_plane_pos : ∀ z : ℝ × ℝ, -(3 / 2) ≤ z.2 → 21 / 20 ≤ holeDist z → 0 < num (plane z)
  /-- The two parts make up the cylinder. -/
  isGluing : inner.IsGluing outer
    (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) left right
  /-- The inner part is smooth in the cylinder. -/
  contMDiff_left : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ left
  /-- The outer part is smooth in the cylinder. -/
  contMDiff_right : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ right
  /-- The inner part has the orientation of the cylinder. -/
  preserves_left : inner.toBordismB.orientation.Preserves (cylinder S.surface).orientation left
  /-- The cylinder continues the handlebody. -/
  isOuterCylinder : IsOuterCylinder (Skein.thickenedOrientation o) κ outside
  /-- The inner part is the growth of the handlebody. -/
  range_left : range left = {z | (outside z).2 ^ 2 * den (outside z).1 ≤ num (outside z).1}
  /-- The outer part is the rest of the cylinder. -/
  range_right : range right = {z | num (outside z).1 ≤ (outside z).2 ^ 2 * den (outside z).1}
  /-- The inner part does not meet the outgoing end. -/
  level_left_lt : ∀ w, ((cylinderDiffeomorph S.surface (left w)).1 : ℝ) < 1
  /-- The larger handlebody is the handlebody with its growth. -/
  range_union : {q | q.2 ^ 2 * den q.1 ≤ num q.1} = range κ ∪ outside '' range left
  /-- The coordinates are coordinates round a hole at the banded point. -/
  isDoorChart : IsDoorChart P i (range left) (range right) chart level (1 / 20)
  /-- The coordinates lie over a disc. -/
  exists_disc : ∃ d : ℂ → S.surface.carrier, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d ∧ Injective d ∧
    ∀ p, (cylinderDiffeomorph S.surface (chart p)).2 ∈ d '' ball 0 1
  /-- The lines over the banded point lie in the plane. -/
  exists_place : ∃ y : ℝ → ℝ, ContDiff ℝ ∞ y ∧ (∀ u, deriv y u < 0) ∧ y 0 = 4 ∧
    (∀ v ∈ Icc (-(13 / 2) : ℝ) 3, y (level v) = v) ∧ ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1,
      (cylinderDiffeomorph S.surface z).2 = P.interval i t →
      ((cylinderDiffeomorph S.surface z).1 : ℝ) ≤ level (-(13 / 2)) →
        outside z = (plane (3 + 3 / 2 * t, y (cylinderDiffeomorph S.surface z).1), 0)

/-- The larger surface contains the surface with its rim. -/
theorem Arch.num_pos {o : Manifold.Orientation (𝓡 2) F} {P : BandedPoints S} {i : Fin P.count}
    {ρ : F → ℝ} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
    (A : Arch o P i ρ κ) {x : F} (hx : 0 ≤ ρ x) : 0 < A.num x := by
  simpa using A.sq_mul_lt (x, 0) (by simpa using hx)

end FurtherTheorems.GraphLikeBasis
