import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core

/-!
# Trivial maps on fundamental groups induced by inclusions

The map on fundamental groups induced by a continuous map is trivial for the product of
`FundamentalGroup.Concat` exactly when it is trivial for Mathlib's product, and the map induced by
the inclusion of a subset is trivial as soon as the map induced by the inclusion of a larger
subset is.

## Main results

* `FundamentalGroup.Concat.map_eq_one_iff_mapOfEq_eq_one`: triviality of the induced map does not
  depend on the order of the product.
* `FundamentalGroup.mapOfEq_val_eq_comp`: for `U ⊆ N`, the map induced by the inclusion of `U`
  factors through the map induced by the inclusion of `N`.
* `FundamentalGroup.mapOfEq_val_eq_one_of_subset`: if the inclusion of `N` induces the trivial
  map, so does the inclusion of every smaller set.
-/

universe u

namespace FundamentalGroup

variable {X : Type u} [TopologicalSpace X]

/-- The map on fundamental groups induced by a continuous map is trivial for the product of
`FundamentalGroup.Concat` exactly when it is trivial for Mathlib's product: the former group is
the opposite of the latter. -/
theorem Concat.map_eq_one_iff_mapOfEq_eq_one {Y : Type u} [TopologicalSpace Y] (φ : C(X, Y))
    {x : X} {y : Y} (h : φ x = y) :
    FundamentalGroup.Concat.map φ h = 1 ↔ FundamentalGroup.mapOfEq φ h = 1 := by
  constructor
  · intro H
    exact MonoidHom.ext fun q => congrArg MulOpposite.unop (DFunLike.congr_fun H (.op q))
  · intro H
    exact MonoidHom.ext fun p => congrArg MulOpposite.op (DFunLike.congr_fun H p.unop)

/-- For `U ⊆ N ⊆ X`, the map `π₁(U, x) → π₁(X, x)` induced by the inclusion of `U` is the map
induced by the inclusion of `N` after the map induced by the inclusion of `U` in `N`. -/
theorem mapOfEq_val_eq_comp {U N : Set X} (hUN : U ⊆ N) {x : X} (hxU : x ∈ U) :
    FundamentalGroup.mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
        (x := ⟨x, hxU⟩) rfl =
      (FundamentalGroup.mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X))
          (x := ⟨x, hUN hxU⟩) rfl).comp
        (FundamentalGroup.mapOfEq (⟨Set.inclusion hUN, continuous_inclusion hUN⟩ : C(U, N))
          (x := ⟨x, hxU⟩) rfl) := by
  ext p
  rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    FundamentalGroup.mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  induction p using Quotient.inductionOn
  rfl

/-- If the inclusion of a set `N ∋ x` induces the trivial map on `π₁` at `x`, so does the
inclusion of any smaller set `U ∋ x`. -/
theorem mapOfEq_val_eq_one_of_subset {U N : Set X} (hUN : U ⊆ N) {x : X} (hxU : x ∈ U)
    (hN : FundamentalGroup.mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X))
      (x := ⟨x, hUN hxU⟩) rfl = 1) :
    FundamentalGroup.mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
      (x := ⟨x, hxU⟩) rfl = 1 := by
  rw [mapOfEq_val_eq_comp hUN hxU, hN, MonoidHom.one_comp]

end FundamentalGroup
