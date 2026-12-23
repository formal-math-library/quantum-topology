/-
The cylinder over an X-manifold with a given characteristic map.
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct

/-!
# Cylinders with a given characteristic map

Turaev's axiom for cylinders (*Homotopy field theory in dimension 2 and group-algebras*, (1.2.7))
takes an X-manifold `(M, g)` and any map `F : M × [0, 1] → X` that is `g` at both ends and
constant on the segments over the base points, and views `(M × [0, 1], F)` as an X-cobordism.  Every
such `F` is the characteristic map of a cylinder over `M`, and the characteristic map of every
cylinder is such an `F`.

## Main results

* `HQFT.XManifold.exists_cylinder_charMap_iff`.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold.ProdOverHalfSpace InstantonFloer

universe u v

namespace HQFT.XManifold

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} (M : XManifold.{u} X x n)

/-- **The characteristic maps of the cylinders over `(M, g)`** are the maps `F : M × [0, 1] → X`
that are `g` on `M × 0` and on `M × 1` and have the value `x` on `m × [0, 1]` for every base point
`m`. -/
theorem exists_cylinder_charMap_iff (F : C(M.M × Icc (0 : ℝ) 1, X)) :
    (∃ (W : XCobordism.{u} X x n) (C : M.Cylinder W), ∀ p, W.charMap (C.toDiffeomorph p) = F p) ↔
      (∀ m, F (m, 0) = M.charMap m) ∧ (∀ m, F (m, 1) = M.charMap m) ∧
        ∀ m ∈ M.basepoints, ∀ t, F (m, t) = x := by
  constructor
  · rintro ⟨W, C, h⟩
    refine ⟨fun m => ?_, fun m => ?_, fun m hm t => (h _).symm.trans (C.charMap_basepoint m hm t)⟩
    · exact ((h _).symm.trans (congrArg W.charMap (C.zero m))).trans (C.base₀.charMap_comp m)
    · exact ((h _).symm.trans (congrArg W.charMap (C.one m))).trans (C.base₁.charMap_comp m)
  · rintro ⟨h₀, h₁, hb⟩
    let F' : C(OrientedCylinder.Space n M.M, X) := ⟨fun p => F ((toProd p).2, (toProd p).1),
      F.continuous.comp (continuous_swap.comp (ModelChange.homeomorph _ _ _).symm.continuous)⟩
    let W : XCobordism.{u} X x n := { M.cylinderCobordism with
      charMap := F'
      charMap_basepoint₀ := fun p hp => hb p hp _
      charMap_basepoint₁ := fun p hp => hb p hp _ }
    refine ⟨W, { M.cylinderData with
      base₀ := { XHomeomorph.refl M with charMap_comp := h₀ }
      base₁ := { XHomeomorph.refl M with charMap_comp := h₁ }
      charMap_basepoint := hb }, fun p => rfl⟩

end HQFT.XManifold
