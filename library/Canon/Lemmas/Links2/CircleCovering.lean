/-
The differential of the cellular chain complex of the universal covering of the circle.
-/
import Canon.Published2.CircleCovering

/-!
# The differential of the chain complex of the circle

## Main results

* `Published2.CircleCovering.d_apply`: the differential multiplies by `t - 1`.
* `Published2.CircleCovering.d_basis`: the differential of the edge.
-/

open CategoryTheory UnitAddCircle

namespace Published2.CircleCovering

universe u

variable {G : Type u} [Group G] (t : G)

/-- The differential of the chain complex of the circle multiplies by `t - 1`. -/
theorem d_apply (x : Fin 1 → MonoidAlgebra ℤ G) :
    ((chainComplex t).d 1 0).hom x = fun _ : Fin 1 => x 0 * (MonoidAlgebra.of ℤ G t - 1) := by
  have h : (chainComplex t).d 1 0 = ModuleCat.ofHom (boundary t 0) :=
    ChainComplex.of_d
      (fun n => ModuleCat.of (MonoidAlgebra ℤ G) (Fin (cellCount n) → MonoidAlgebra ℤ G))
      (fun n => ModuleCat.ofHom (boundary t n)) 0
  rw [h]
  exact funext fun i : Fin 1 => by
    obtain rfl := Subsingleton.elim i 0
    exact Finset.sum_singleton _ _

/-- The differential of the edge of the circle is `t - 1` times the vertex. -/
theorem d_basis :
    ((chainComplex t).d 1 0).hom (basis t 1 (0 : Fin 1)) =
      (MonoidAlgebra.of ℤ G t - 1) • basis t 0 (0 : Fin 1) := by
  refine (d_apply t (Pi.basisFun (MonoidAlgebra ℤ G) (Fin 1) 0)).trans (funext fun i : Fin 1 => ?_)
  obtain rfl := Subsingleton.elim i 0
  have h : (Pi.basisFun (MonoidAlgebra ℤ G) (Fin 1)) 0 0 = 1 := by simp
  change _ = (MonoidAlgebra.of ℤ G t - 1) * (Pi.basisFun (MonoidAlgebra ℤ G) (Fin 1)) 0 0
  rw [h, one_mul, mul_one]

end Published2.CircleCovering
