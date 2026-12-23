import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Basic facts about link diagrams on a surface

Equality of link diagrams, the germs that record marked corners, the image of a diagram under a
map of the surface, and the fact that isotopy of diagrams is an equivalence relation.
-/

open scoped Manifold ContDiff Topology

open Set

namespace FurtherProofs.DInvariant.Skein

namespace SurfaceDiagram

section Germ

variable {X : Type*} [TopologicalSpace X]

/-- The time-`t` map of a homeomorphism of `ℝ × X` that preserves the first coordinate. -/
def timeMap (Φ : (ℝ × X) ≃ₜ (ℝ × X)) (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) : X ≃ₜ X where
  toFun p := (Φ (t, p)).2
  invFun p := (Φ.symm (t, p)).2
  left_inv p := by
    have h : Φ (t, p) = (t, (Φ (t, p)).2) := Prod.ext (hΦ _) rfl
    change (Φ.symm (t, (Φ (t, p)).2)).2 = p
    rw [← h, Φ.symm_apply_apply]
  right_inv p := by
    have h1 : (Φ.symm (t, p)).1 = t := by
      have := hΦ (Φ.symm (t, p))
      rw [Φ.apply_symm_apply] at this
      exact this.symm
    have h : Φ.symm (t, p) = (t, (Φ.symm (t, p)).2) := Prod.ext h1 rfl
    change (Φ (t, (Φ.symm (t, p)).2)).2 = p
    rw [← h, Φ.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem timeMap_apply (Φ : (ℝ × X) ≃ₜ (ℝ × X)) (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) (p : X) :
    timeMap Φ hΦ t p = (Φ (t, p)).2 :=
  rfl

end Germ

end SurfaceDiagram

end FurtherProofs.DInvariant.Skein
