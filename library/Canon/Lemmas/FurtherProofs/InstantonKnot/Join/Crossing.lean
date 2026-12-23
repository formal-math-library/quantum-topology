/-
Oriented three-manifolds glued crosswise, and the join of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Basic
import Canon.Manifold3.MappingTorus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Crossings

An oriented closed three-manifold `Y` is cut along two copies of a surface `S` and glued again
crosswise.  The join of the cylinder over `Y` is a four-manifold, the slice of which at time zero is
the new manifold.  Off a compact set it is the cylinder over `Y`.

## Main definitions

* `FurtherProofs.InstantonKnot.Join.IsCrossing oS o o' u v Ψ`: the new manifold.
* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin o oZ u i r t`: the join of the cylinder.
-/

open scoped Manifold ContDiff
open Set Manifold
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- At this distance from the slits nothing is changed. -/
def far : ℝ := Real.exp (6 * Real.pi)

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [TopologicalSpace Z]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]

/-- One of the two copies of `S`. -/
def copy (b : Bool) (s : S) : S ⊕ S := bif b then .inl s else .inr s

/-- The oriented manifold `Y'` is `Y`, cut along the middles of the collars `u` of two copies of the
surface `S` and glued again crosswise, by the bijection `Ψ`. -/
structure IsCrossing (oS : Manifold.Orientation (𝓡 2) S) (o : Manifold.Orientation (𝓡 3) Y)
    (o' : Manifold.Orientation (𝓡 3) Y') (u : (S ⊕ S) × ℝ → Y) (v : (S ⊕ S) × ℝ → Y')
    (Ψ : Y ≃ Y') : Prop where
  isReglued : IsReglued u v (Homeomorph.sumComm S S) Ψ
  source_inl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => u (.inl p.1, p.2)
  source_inr : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => u (.inr p.1, p.2)
  target_inl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => v (.inl p.1, p.2)
  target_inr : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => v (.inr p.1, p.2)
  isLocalDiffeomorphAt : ∀ y ∉ range fun p => u (p, 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y
  preserves_inl : (oS.prod realLine).Preserves o fun p : S × ℝ => u (.inl p.1, p.2)
  preserves_inr : (oS.prod realLine).Preserves o fun p : S × ℝ => u (.inr p.1, p.2)
  preservesAt : ∀ y ∉ range fun p => u (p, 0), o.PreservesAt o' Ψ y

/-- The oriented manifold `Z` with the proper time `t` is the join of the cylinder over `Y` along
the tubes that the collars `u` give: it consists of the complement of the slits, by the map `i`, and
of the product of `S` and the punctured plane, by the map `r`. -/
structure IsCylinderJoin (o : Manifold.Orientation (𝓡 3) Y)
    (oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z) (u : (S ⊕ S) × ℝ → Y)
    (i : OpenPartialHomeomorph (ℝ × Y) Z) (r : OpenPartialHomeomorph (S × ℂ) Z) (t : Z → ℝ) :
    Prop where
  source_left : i.source = (slits (collarTube u))ᶜ
  source_right : r.source = {p | p.2 ≠ 0}
  contMDiffOn_left : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i i.source
  contMDiffOn_symm_left :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i.symm i.target
  contMDiffOn_right : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ r r.source
  contMDiffOn_symm_right :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ r.symm r.target
  preservesAt_left : ∀ q ∈ i.source, (realLine.prod o).PreservesAt oZ i q
  /-- Outside the unit circle the second part lies in the first tube. -/
  apply_eq_inl : ∀ s w, 1 < ‖w‖ → r (s, w) = i (collarTube u (.inl s, fold w))
  /-- Inside the unit circle it lies in the second tube. -/
  apply_eq_inr : ∀ s w, w ≠ 0 → ‖w‖ < 1 → r (s, w) = i (collarTube u (.inr s, fold w))
  compl_target : i.targetᶜ = r '' {p | ‖p.2‖ = 1}
  continuous_time : Continuous t
  time_left : ∀ q ∈ i.source, t (i q) = q.1
  isCompact_time : ∀ a b, IsCompact (t ⁻¹' Icc a b)

end FurtherProofs.InstantonKnot.Join
