/-
Exact triangles of abelian groups without grading.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.Hom.Instances

/-!
# Exact triangles without grading

For a space that is the union of two pieces, the total homology groups of the seam, of the pieces
and of the space form an exact triangle.  Of its third map only the consequences for homomorphisms
to the complex numbers are kept.

## Main definitions

* `FurtherTheory.OddTheory.IsExactTriangle a b f g`: the groups `M`, `A × B` and `C`, with the maps
  `a, b` and `f, g`, form such a triangle.
-/

namespace FurtherTheory.OddTheory

/-- The maps `a : M → A`, `b : M → B` and `f : A → C`, `g : B → C` form an **exact triangle**:
elements of `A` and `B` agree in `C` exactly if they come from one element of `M`; if `M → A × B` is
injective, then `A × B → C` is surjective; if it is not injective, a nonzero homomorphism from `C`
to the complex numbers vanishes on `A` and `B`. -/
structure IsExactTriangle {M A B C : Type*} [AddCommGroup M] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (a : M →+ A) (b : M →+ B) (f : A →+ C) (g : B →+ C) : Prop where
  /-- Elements of the two pieces agree exactly if they come from the seam. -/
  eq_iff : ∀ u v, f u = g v ↔ ∃ z, a z = u ∧ b z = v
  /-- If no element of the seam dies in both pieces, they generate the whole. -/
  exists_add_eq : (∀ z, a z = 0 → b z = 0 → z = 0) → ∀ y, ∃ u v, f u + g v = y
  /-- If an element of the seam dies in both pieces, they do not span the whole. -/
  exists_hom : ∀ z, z ≠ 0 → a z = 0 → b z = 0 →
    ∃ φ : C →+ ℂ, φ ≠ 0 ∧ (∀ u, φ (f u) = 0) ∧ ∀ v, φ (g v) = 0

end FurtherTheory.OddTheory
