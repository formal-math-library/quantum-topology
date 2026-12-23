/-
Two punctured tori, with different points removed.
-/
import Canon.Models.Given_fb98a9a5
import Canon.Surface.PuncturedTorus

/-!
# The once-punctured torus

The official `Surface.puncturedTorus` is the torus without the point `(1, 1)`; the surface
`Given_fb98a9a5.Pinned.puncturedTorus` is the torus without `(-1, -1)`.  The translation of the
torus by `(-1, -1)` carries the one onto the other.

## Main definition

* `Published2.Links.Surface.puncturedTorusDiffeomorph`: the diffeomorphism of the two surfaces.

## Main results

* `Published2.Links.Surface.image_puncturedTorus`: it is the restriction of a translation.
* `Published2.Links.Surface.puncturedTorus_ne`: the two subsets of the torus are different.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Surface

/-- The point `(-1, -1)` of the torus. -/
abbrev halfPoint : Circle × Circle :=
  (Circle.exp Real.pi, Circle.exp Real.pi)

/-- The translation by `(-1, -1)` carries the points of the official punctured torus to the points
of the other one, and no others. -/
theorem halfPoint_mul_mem_iff {x : Circle × Circle} :
    halfPoint * x ∈ Given_fb98a9a5.Pinned.puncturedTorus ↔ x ∈ Surface.puncturedTorus :=
  (mul_eq_left (a := halfPoint)).not

/-- The translation by `(-1, -1)` maps the official punctured torus onto the other one. -/
theorem image_puncturedTorus :
    (halfPoint * ·) '' (Surface.puncturedTorus : Set (Circle × Circle)) =
      Given_fb98a9a5.Pinned.puncturedTorus := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, halfPoint * x = y := ⟨halfPoint⁻¹ * y, mul_inv_cancel_left _ _⟩
  exact (Function.Injective.mem_set_image (mul_right_injective halfPoint)).trans
    halfPoint_mul_mem_iff.symm

/-- **The two punctured tori agree** up to a translation: `x ↦ (-1, -1) x` is a diffeomorphism of
the official punctured torus onto the other one. -/
def puncturedTorusDiffeomorph :
    Surface.puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
      Given_fb98a9a5.Pinned.puncturedTorus where
  toFun x := ⟨halfPoint * x, halfPoint_mul_mem_iff.2 x.2⟩
  invFun y := ⟨halfPoint⁻¹ * y, halfPoint_mul_mem_iff.1 (by
    rw [mul_inv_cancel_left]
    exact y.2)⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv y := Subtype.ext (mul_inv_cancel_left _ _)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    (contMDiff_mul_left.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    (contMDiff_mul_left.comp contMDiff_subtype_val)

/-- As subsets of the torus the two surfaces are different: the point `(1, 1)` lies in the one and
not in the official one. -/
theorem puncturedTorus_ne : Given_fb98a9a5.Pinned.puncturedTorus ≠ Surface.puncturedTorus := fun h =>
  (h ▸ show (1 : Circle × Circle) ∈ Given_fb98a9a5.Pinned.puncturedTorus from
    fun h1 => Circle.exp_pi_ne_one (congrArg Prod.fst h1).symm :
      (1 : Circle × Circle) ∈ Surface.puncturedTorus) rfl

end Published2.Links.Surface
