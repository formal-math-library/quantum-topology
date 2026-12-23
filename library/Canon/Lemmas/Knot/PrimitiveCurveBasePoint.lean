/-
The base point of a primitive curve makes no difference.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The base point of a primitive curve

Whether a curve of a handlebody is primitive is read off at the point of parameter `0`.  Carrying
the class of the curve along a path to any other point of the handlebody gives the same answer.

## Main results

* `Manifold3.isPrimitiveCurve_iff_of_path`: the base point may be any point joined to the curve.
-/

open scoped Manifold

namespace IsFreeGroup

universe u

/-- An isomorphism of groups carries the primitive elements to the primitive elements. -/
theorem isPrimitiveElement_mulEquiv_iff {G G' : Type u} [Group G] [Group G'] (e : G ≃* G')
    {g : G} : IsPrimitiveElement (e g) ↔ IsPrimitiveElement g := by
  refine ⟨fun ⟨ι, b, i, h⟩ => ⟨ι, b.map e.symm, i, ?_⟩, fun ⟨ι, b, i, h⟩ => ⟨ι, b.map e, i, ?_⟩⟩
  · rw [FreeGroupBasis.map_apply, h, e.symm_apply_apply]
  · rw [FreeGroupBasis.map_apply, h]

end IsFreeGroup

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A knot in `H` is a primitive curve of `H` if and only if its loop, carried along a path of `H`
to the base point `x`, is a primitive element of the fundamental group of `H` at `x`. -/
theorem isPrimitiveCurve_iff_of_path {H : Set M} {k : Knot.Link (𝓡 3) M 1}
    (hk : ∀ t, k 0 t ∈ H) {x : H} (p : Path ⟨k 0 0, hk 0⟩ x) :
    IsPrimitiveCurve H k ↔ IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (curveLoop H k hk)))) := by
  rw [IsFreeGroup.isPrimitiveElement_mulEquiv_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hk, h⟩⟩

end Manifold3
