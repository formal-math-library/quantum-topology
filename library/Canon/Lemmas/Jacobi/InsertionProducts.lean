/-
The products of open Jacobi diagrams and of Vogel's algebra, given on graphs.
-/
import Canon.Jacobi.FullOpenAlgebra
import Canon.Jacobi.VogelRing

/-!
# Two products given on graphs

The product of open Jacobi diagrams is the only bilinear one in which the product of two graphs is
their disjoint union.  In Vogel's algebra the product of `x` and the class of a graph is `x`
inserted at any trivalent vertex of the graph.

## Main results

* `Jacobi.FullOpenSpace.eq_mulHom_iff`: the product of open diagrams.
* `Jacobi.Lambda.val_mul_of_eq_cls`: the product of Vogel's algebra.
-/

universe u

namespace Jacobi

/-- **The product of open Jacobi diagrams is the bilinear extension of the disjoint union.** -/
theorem FullOpenSpace.eq_mulHom_iff {R : Type u} [CommRing R]
    (m : FullOpenSpace R →ₗ[R] FullOpenSpace R →ₗ[R] FullOpenSpace R) :
    m = mulHom R ↔ ∀ (V L W M : Type) [Fintype V] [Fintype L] [Fintype W] [Fintype M]
      (D : Diagram V L) (E : Diagram W M), m (cls R D) (cls R E) = cls R (D.sum E) := by
  refine ⟨fun h V L W M _ _ _ _ D E => h ▸ mulHom_cls_cls D E, fun h => ?_⟩
  refine hom_ext fun n a D => hom_ext fun n' b E => ?_
  rw [mulHom_of_of, ← h, cls_fin, cls_fin]

/-- **The product of Vogel's algebra is the insertion at a vertex**: if `y` is the class of a
connected graph, then `x * y` is `x` inserted at any trivalent vertex of the graph. -/
theorem Lambda.val_mul_of_eq_cls (x : Lambda) {y : Lambda} {V : Type u} [Fintype V] [DecidableEq V]
    {E : Diagram V (Fin 3)} (hE : E.Connected) (hy : val y = E.cls ℚ) (v : V) :
    val (x * y) = E.insertAt ℚ v (val x) := by
  rw [val_mul, hy, act_cls x E hE v]

end Jacobi
