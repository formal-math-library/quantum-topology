/-
Solid tori on a ground round the end of the arc of a cube of links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Ground
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Along
import Canon.Lemmas.FurtherProofs.SingularCube.CubeSurface

/-!
# Solid tori round the end of an arc

The links of a cube have an arc, which ends on a component common to all of them.  A solid torus
goes round this component, and over it the bundle of a ground is that of the two coordinates.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.IsRing`

## Main result

* `FurtherProofs.SingularCube.SaddleCube.isRing_of_isRingTube`
-/

open scoped Manifold ContDiff
open Function Manifold Metric Set

namespace FurtherProofs.SingularCube

open Orbifold

variable {N : ℕ}

/-- The solid torus `τ` goes round the component of the links on which their arc ends, and the arc
is a radius of it.  The solid torus does not meet the balls, and over it the bundle of the ground is
that of the two coordinates. -/
structure SaddleCube.IsRing (X : SaddleCube N)
    (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ
  injective : Injective τ
  preserves : (Orientation.euclidean 3).Preserves (sphereOrientation 3)
    fun p => τ (tonguePoint 1 p)
  mem_carrier_iff (v : Fin N → Fin 3) (x : Circle × ℂ) : τ x ∈ (X.link v).link.carrier ↔ x.2 = 0
  mem_arc_iff (v : Fin N → Fin 3) (x : Circle × ℂ) :
    τ x ∈ (X.link v).arc '' Icc 0 1 ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r
  disjoint_ball (i : Fin N) : Disjoint (range τ) (X.ball i '' closedBall 0 2)
  mem_region {x : Circle × ℂ} : ‖x.2‖ ≤ 1 → τ x ∈ G.region
  exists_isHopfAlong : ∃ j : OpenPartialHomeomorph (Circle × ℂ) G.Space, j.source = univ ∧
    (∀ x, G.point (j x) = τ x) ∧ ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      o.Preserves (sphereOrientation 3) τ → G.bundle.IsHopfAlong o (fun x => (x.2, x.1)) j

/-- A solid torus for one of the links is one for all of them. -/
theorem SaddleCube.isRing_of_isRingTube (X : SaddleCube N)
    {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {v₀ : Fin N → Fin 3}
    {Ψ : Quaternion ℝ → ℂ × ℂ} {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hτ : SingularModel.IsRingTube (X.link v₀) Ψ τ)
    (hτB : ∀ i, Disjoint (range τ) (X.ball i '' closedBall 0 2))
    (hτG : τ '' {x | ‖x.2‖ ≤ 1} ⊆ G.region) {j : OpenPartialHomeomorph (Circle × ℂ) G.Space}
    (hj : j.source = univ) (hjτ : ∀ x, G.point (j x) = τ x)
    (hjG : ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      o.Preserves (sphereOrientation 3) τ → G.bundle.IsHopfAlong o (fun x => (x.2, x.1)) j) :
    X.IsRing G τ where
  isLocalDiffeomorph := hτ.isLocalDiffeomorph
  injective := hτ.injective
  preserves := hτ.preserves
  mem_carrier_iff v x := by
    refine (X.isSaddleCube.mem_iff_of_notMem v v₀ fun h => ?_).trans (hτ.mem_carrier_iff x)
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hτB i) (mem_range_self x)
      (image_mono (closedBall_subset_closedBall (by norm_num)) hi)
  mem_arc_iff v x := by rw [X.image_arc v v₀, hτ.mem_arc_iff]
  disjoint_ball := hτB
  mem_region hx := hτG (mem_image_of_mem _ hx)
  exists_isHopfAlong := ⟨j, hj, hjτ, hjG⟩

end FurtherProofs.SingularCube
