import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Shape

/-!
# The label of an edge of an ideal tetrahedron

The official shape parameter `UpperHalfSpace.shapeParameter a b c d` of an ideal tetrahedron is the
label of its edge from `a` to `b`. Some proofs use `SpineCalculus.edgeShape` for the same edge. Its
imaginary part is positive exactly for the tetrahedra that are positive in the Klein model. It is
the official label of the tetrahedron with its last two vertices interchanged, and thus the inverse
of the official label of the tetrahedron itself.
-/

open SpineCalculus
open scoped OnePoint

namespace Published3.Links

/-- **Labels of edges.** For an ideal tetrahedron with distinct vertices, `SpineCalculus.edgeShape`
is the official shape parameter with the last two vertices interchanged. -/
theorem edgeShape_eq_shapeParameter {p : Fin 4 → OnePoint ℂ} (hp : Function.Injective p) :
    edgeShape p = UpperHalfSpace.shapeParameter (p 0) (p 1) (p 3) (p 2) := by
  have h₁ : p 0 ≠ p 1 := hp.ne (by decide)
  have h₂ : p 3 ≠ p 2 := hp.ne (by decide)
  rw [edgeShape_eq]
  generalize p 0 = a, p 1 = b, p 2 = c, p 3 = d at h₁ h₂ ⊢
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;> induction d using OnePoint.rec <;>
    simp [Hyperbolic.idealBracket, Hyperbolic.homogeneousCoord, UpperHalfSpace.shapeParameter]
      at h₁ h₂ ⊢
  all_goals first | rw [← neg_div_neg_eq, neg_sub, neg_sub] | (congr 1 <;> ring)

/-- For an ideal tetrahedron with distinct vertices, `SpineCalculus.edgeShape` is the inverse of the
official shape parameter. -/
theorem edgeShape_eq_inv_shapeParameter {p : Fin 4 → OnePoint ℂ} (hp : Function.Injective p) :
    edgeShape p = (UpperHalfSpace.shapeParameter (p 0) (p 1) (p 2) (p 3))⁻¹ := by
  have h := edgeShape_eq_shapeParameter (hp.comp (Equiv.swap (2 : Fin 4) 3).injective)
  have e : (p ∘ Equiv.swap (2 : Fin 4) 3) 0 = p 0 ∧ (p ∘ Equiv.swap (2 : Fin 4) 3) 1 = p 1 ∧
      (p ∘ Equiv.swap (2 : Fin 4) 3) 2 = p 3 ∧ (p ∘ Equiv.swap (2 : Fin 4) 3) 3 = p 2 := by
    simp [Equiv.swap_apply_def]
  rw [edgeShape_eq, e.1, e.2.1, e.2.2.1, e.2.2.2] at h
  rw [edgeShape_eq, ← h, inv_div]

end Published3.Links
