/-
The classes of two pairs of a quadruple whose product of tops is one at the top.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleAssembly
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMapLevels

/-!
# A quadruple moves the classes injectively

In a quadruple let `θ`, `θ'` be cycles of the pairs `(1, 2)`, `(2, 3)` and let their product have
coefficient one at `θ''`; nothing is asked of its other coefficients.  The composite of the maps
with `θ` and with `θ'` is then homotopic to the map with that product.  When the latter is one at
the translates `e x` and its other entries lie on non-negative domains without cycle, while no
such domain runs through another generator to `e x`, the first map is injective on the homology
of every value of labels that are kept by discs and by the triangles through `θ`.
-/

noncomputable section

open Set HeegaardFloer Finsupp Module
open scoped Manifold TensorProduct Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FloerAnalysis.HS (slot tri)

variable {Q : MultiDiagram 4}

/-- An entry of the triangle map with a generator in the middle comes from a rigid triangle. -/
theorem exists_mem_rigidTriangles_of_slot_ne_zero {i j l : Fin 4} (hil : i ≠ l)
    {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    {x : Q.Generator i j} {v : Q.Generator j l} {y : Q.Generator i l}
    (h : slot (tri Q K i j l) v (single x 1) y ≠ 0) :
    ∃ u, u ∈ rigidTriangles (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) Q.w
      (K i j l) x.1 v.1 y.1 := by
  have : Finite ↥(torus (range ∘ Q.curve i) ∩ torus (range ∘ Q.curve l)) :=
    (Q.pair i l hil).finite_generator
  rw [HS.slot_apply, tri, triangleMap_single_tmul_single_apply] at h
  exact Set.nonempty_of_ncard_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero])

/-- `y` is reached from `x` by a non-negative triangle domain through some generator that ends at
the translate of `y` and avoids the basepoints. -/
def TriangleStep (e : Q.Generator 0 1 ≃ Q.Generator 0 3) (x y : Q.Generator 0 1) : Prop :=
  x ≠ y ∧ ∃ z f, HS.IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 z (e y).1 f ∧
    (∀ p ∈ range Q.w, f p = 0) ∧
    ∀ p ∈ (univ \ (Manifold3.circleSet (Q.curve 0) ∪ Manifold3.circleSet (Q.curve 1))) \
      Manifold3.circleSet (Q.curve 3), 0 ≤ f p

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
