/-
The three changes of a crossing and the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Plane
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Monomial
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Saddles

/-!
# The three changes of a crossing and the projective plane

One after the other, the three changes of a crossing are a surface in the line times a ball.  Its
branched double cover is the part of the projective plane off one level of the function `angle`.

## Main definitions

* `FurtherProofs.SkeinTriangle.tripleMap`: the symmetric matrix of a time and a place.
* `FurtherProofs.SkeinTriangle.cutPlane`: the part of the plane.
* `FurtherProofs.SkeinTriangle.IsClock τ c`: the level `c t` belongs to the time `t`.
* `FurtherProofs.SkeinTriangle.IsInnerMap τ c m`: the map `m` gives the lines in `ℂ³` of the
  matrices, in the interior of the ball.
* `FurtherProofs.SkeinTriangle.IsTripleCover h τ c Θ β`: the branched double cover.
* `FurtherProofs.SkeinTriangle.tripleProj c Θ`: its projection to the times and places.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot (direction)
open FurtherProofs.InstantonKnot.Circuit
open scoped ContDiff Manifold Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The change at the time `t`, when the change from the picture `j` to `j - 1` begins at the time
`τ j`.  The order is `2`, `1`, `0`. -/
def change (τ : Fin 3 → ℝ) (t : ℝ) : Fin 3 := if t < τ 1 then 2 else if t < τ 0 then 1 else 0

/-- The direction of the diagonal during the three changes. -/
def tripleAxis (τ : Fin 3 → ℝ) (t : ℝ) : ℂ := turnAxis (change τ t) (t - τ (change τ t))

/-- The matrix of a time and a place during the three changes. -/
def tripleMap (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (τ : Fin 3 → ℝ)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  saddleMap h (change τ x.1) (x.1 - τ (change τ x.1), x.2)

/-- The plane less a torus and one level. -/
def cutPlane : Set ProjectivePlane := {p | imbalance p ≠ 0 ∧ angle p ≠ -1}

/-- The level `c t` has the direction of the diagonal at the time `t`, near the middle of each
change.  Between them it is on the same arc. -/
structure IsClock (τ : Fin 3 → ℝ) (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞) : Prop where
  source_eq : c.source = univ
  target_eq : c.target = {-1}ᶜ
  eventually_eq (j : Fin 3) : ∀ᶠ t in 𝓝 (τ j + 1 / 2), c t = (direction (tripleAxis τ t))⁻¹
  mem_arc_iff (t : ℝ) (k : Fin 3) : c t ∈ arc k ↔ (direction (tripleAxis τ t))⁻¹ ∈ arc k

/-- The map `m` multiplies the homogeneous coordinates by positive numbers, and exchanges two of
them, so that the points of the level `c t` go to those with the direction of the time `t`. -/
structure IsInnerMap (τ : Fin 3 → ℝ) (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞)
    (m : ProjectivePlane → ProjectivePlane) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 4) (𝓡 4) ∞ m cutPlane
  exists_eq_monomial {p : ProjectivePlane} : p ∈ cutPlane → ∃ r, m p = monomial (Equiv.swap 1 2) r p
  exists_eq_mul {p : ProjectivePlane} : p ∈ cutPlane →
    ∃ s : ℝ, 0 < s ∧ (coneMap (1, m p)).1 = s * tripleAxis τ (c.symm (angle p))
  injOn : InjOn (fun p => (angle p, m p)) cutPlane
  eq_zero {p : ProjectivePlane} (v : TangentSpace (𝓡 4) p) : p ∈ cutPlane →
    mfderiv (𝓡 4) (𝓡 1) angle p v = 0 → mfderiv (𝓡 4) (𝓡 4) m p v = 0 → v = 0
  exists_eq {t s : ℝ} {q : ProjectivePlane} : 0 < s → (coneMap (1, q)).1 = s * tripleAxis τ t →
    ∃ p ∈ cutPlane, angle p = c t ∧ m p = q
  share_eq {p p' : ProjectivePlane} (k : Fin 3) : p ∈ cutPlane → p' ∈ cutPlane →
    angle p = angle p' → ‖(tube 0 p).2‖ = ‖(tube 0 p').2‖ → share k (m p) = share k (m p')
  norm_mul_le {p : ProjectivePlane} : p ∈ cutPlane →
    ‖(coneMap (1, m p)).1‖ * ‖(tube 0 p).2‖ ≤ 1
  eq_of_rest {p p' : ProjectivePlane} : p ∈ cutPlane → p' ∈ cutPlane → tube 0 p = tube 0 p' →
    c.symm (angle p) ∉ Ioo (τ 2) (τ 0 + 1) → c.symm (angle p') ∉ Ioo (τ 2) (τ 0 + 1) → m p = m p'

/-- The time and the place over which a point of the plane lies. -/
def tripleProj (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞)
    (Θ : ProjectivePlane → ℝ × ProjectivePlane) (p : ProjectivePlane) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (c.symm (angle p), (√3)⁻¹ • (coneMap (Θ p)).2)

/-- The plane, less a torus and one level, is the branched double cover of the surface of the three
changes.  The vectors in `ℂ³`, up to phases, over the matrix of a time and a place are given by `Θ`.
Near the two ends and outside the ball the place depends only on the coordinates of the solid tori,
by the map `β`. -/
structure IsTripleCover (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (τ : Fin 3 → ℝ)
    (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞) (Θ : ProjectivePlane → ℝ × ProjectivePlane)
    (β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ Θ cutPlane
  pos {p : ProjectivePlane} : p ∈ cutPlane → 0 < (Θ p).1
  exists_eq_monomial {p : ProjectivePlane} : p ∈ cutPlane →
    ∃ r, (Θ p).2 = monomial (Equiv.swap 1 2) r p
  map_conjugate {p : ProjectivePlane} : p ∈ cutPlane →
    Θ (conjugate p) = ((Θ p).1, conjugate (Θ p).2)
  coneMap_eq {p : ProjectivePlane} : p ∈ cutPlane → coneMap (Θ p) = tripleMap h τ (tripleProj c Θ p)
  injOn : InjOn (fun p => (angle p, Θ p)) cutPlane
  eq_zero {p : ProjectivePlane} (v : TangentSpace (𝓡 4) p) : p ∈ cutPlane →
    mfderiv (𝓡 4) (𝓡 1) angle p v = 0 →
      mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 4)) Θ p v = 0 → v = 0
  exists_eq {t : ℝ} {x : ℝ × ProjectivePlane} : 0 < x.1 →
    coneMap x = tripleMap h τ (t, (√3)⁻¹ • (coneMap x).2) → ∃ p ∈ cutPlane, angle p = c t ∧ Θ p = x
  eq_of_rest {p : ProjectivePlane} : p ∈ cutPlane →
    c.symm (angle p) ∉ Ioo (τ 2) (τ 0 + 1) ∨ 1 ≤ ‖β (tube 0 p)‖ →
      (tripleProj c Θ p).2 = β (tube 0 p)

end FurtherProofs.SkeinTriangle
