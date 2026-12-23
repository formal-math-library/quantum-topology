/-
Cocycles with constant coefficients under a homomorphism of the coefficient groups.
-/
import Canon.GroupCohomology.Cocycle
import Canon.Lemmas.GroupCohomology.Cocycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Change of coefficients for cocycles with constant coefficients

* `groupCohomology.mulCoboundaryOf_one_map`: a homomorphism of the coefficient groups commutes
  with the coboundary for constant coefficients.
* `groupCohomology.IsMulCocycleOf.map`, `groupCohomology.isMulCocycleOf_map_iff`: it takes
  cocycles to cocycles, and when it is injective it detects them.
* `AddCircle.toCircleHom`: the exponential `x ↦ e^{2πix}` from `ℝ / ℤ`, written
  multiplicatively, to the circle.
* `groupCohomology.isMulCocycleOf_toCircle_iff`: a function with values in `ℝ / ℤ` is a cocycle
  exactly when its exponential is a cocycle with values in the circle.
-/

namespace groupCohomology

variable {G M N : Type*} [Group G] [CommGroup M] [CommGroup N]

/-- A homomorphism of the coefficient groups commutes with the coboundary for constant
coefficients. -/
theorem mulCoboundaryOf_one_map (φ : M →* N) {n : ℕ} (ω : (Fin n → G) → M)
    (g : Fin (n + 1) → G) :
    mulCoboundaryOf (1 : G →* MulAut N) (fun x => φ (ω x)) g =
      φ (mulCoboundaryOf (1 : G →* MulAut M) ω g) := by
  rw [mulCoboundaryOf_one_apply, mulCoboundaryOf_one_apply, map_mul, map_prod]
  simp only [map_zpow]

/-- A homomorphism of the coefficient groups takes cocycles for constant coefficients to
cocycles. -/
theorem IsMulCocycleOf.map {n : ℕ} {ω : (Fin n → G) → M}
    (h : IsMulCocycleOf (1 : G →* MulAut M) ω) (φ : M →* N) :
    IsMulCocycleOf (1 : G →* MulAut N) fun x => φ (ω x) := fun g => by
  rw [mulCoboundaryOf_one_map, h g, map_one]

/-- An injective homomorphism of the coefficient groups detects the cocycles for constant
coefficients. -/
theorem isMulCocycleOf_map_iff (φ : M →* N) (hφ : Function.Injective φ) {n : ℕ}
    (ω : (Fin n → G) → M) :
    IsMulCocycleOf (1 : G →* MulAut N) (fun x => φ (ω x)) ↔
      IsMulCocycleOf (1 : G →* MulAut M) ω := by
  refine ⟨fun h g => hφ ?_, fun h => h.map φ⟩
  rw [← mulCoboundaryOf_one_map, h g, map_one]

end groupCohomology

/-- The exponential `x ↦ e^{2πix}` as a homomorphism from `ℝ / ℤ`, written multiplicatively, to
the circle group. -/
noncomputable def AddCircle.toCircleHom : Multiplicative UnitAddCircle →* Circle where
  toFun x := (Multiplicative.toAdd x).toCircle
  map_one' := AddCircle.toCircle_zero
  map_mul' _ _ := AddCircle.toCircle_add _ _

/-- The value of `AddCircle.toCircleHom` at `x` is `AddCircle.toCircle` of the element of `ℝ / ℤ`
underlying `x`. -/
theorem AddCircle.toCircleHom_apply (x : Multiplicative UnitAddCircle) :
    AddCircle.toCircleHom x = (Multiplicative.toAdd x).toCircle :=
  rfl

/-- The homomorphism `AddCircle.toCircleHom` is injective. -/
theorem AddCircle.toCircleHom_injective : Function.Injective AddCircle.toCircleHom :=
  fun _ _ h => Multiplicative.toAdd.injective (AddCircle.injective_toCircle one_ne_zero h)

namespace groupCohomology

variable {G : Type*} [Group G]

/-- The exponential of a cocycle with values in `ℝ / ℤ` is a cocycle with values in the
circle. -/
theorem isMulCocycleOf_toCircle {n : ℕ} {α : (Fin n → G) → UnitAddCircle}
    (h : IsMulCocycleOf (1 : G →* MulAut (Multiplicative UnitAddCircle))
      fun g => Multiplicative.ofAdd (α g)) :
    IsMulCocycleOf (1 : G →* MulAut Circle) fun g => (α g).toCircle :=
  h.map AddCircle.toCircleHom

/-- A function with values in `ℝ / ℤ` is a cocycle exactly when its exponential is a cocycle
with values in the circle. -/
theorem isMulCocycleOf_toCircle_iff {n : ℕ} (α : (Fin n → G) → UnitAddCircle) :
    IsMulCocycleOf (1 : G →* MulAut Circle) (fun g => (α g).toCircle) ↔
      IsMulCocycleOf (1 : G →* MulAut (Multiplicative UnitAddCircle))
        fun g => Multiplicative.ofAdd (α g) :=
  isMulCocycleOf_map_iff AddCircle.toCircleHom AddCircle.toCircleHom_injective _

end groupCohomology
