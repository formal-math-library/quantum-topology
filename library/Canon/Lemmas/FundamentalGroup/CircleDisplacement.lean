/-
The displacement of a path along a map to the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Displacements along maps to the circle

A map `ℓ` from a space to the circle gives every path a real number, the change of a continuous
angle along its image, counted in turns. It is additive and invariant under homotopy relative to
the ends.

## Main definitions

* `Circle.displacement ℓ γ`: the turns of the image of the path `γ`.
-/

noncomputable section

open scoped unitInterval

namespace Circle

variable {X : Type*} [TopologicalSpace X] (ℓ : C(X, Circle))

/-- The image of a path on the circle begins at the image of its angle. -/
theorem image_source {x y : X} (γ : Path x y) :
    (ℓ.comp γ.toContinuousMap) 0 = Circle.exp (Complex.arg (ℓ x)) := by
  simp [Circle.exp_arg]

/-- The turns along `ℓ` of a path. -/
def displacement {x y : X} (γ : Path x y) : ℝ :=
  (Circle.isCoveringMap_exp.liftPath (ℓ.comp γ.toContinuousMap) (Complex.arg (ℓ x))
      (image_source ℓ γ) 1 - Complex.arg (ℓ x)) / (2 * Real.pi)

/-- Any continuous angle along the image of a path computes its displacement. -/
theorem displacement_eq {x y : X} (γ : Path x y) (L : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = ℓ (γ s)) :
    displacement ℓ γ = (L 1 - L 0) / (2 * Real.pi) := by
  have h : (⟨fun s => L s + (Complex.arg (ℓ x) - L 0), by fun_prop⟩ : C(I, ℝ)) =
      Circle.isCoveringMap_exp.liftPath (ℓ.comp γ.toContinuousMap) (Complex.arg (ℓ x))
        (image_source ℓ γ) := by
    refine (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun s => ?_, by simp⟩
    simp [Circle.exp_add, Circle.exp_sub, Circle.exp_arg, hL]
  rw [displacement, ← h]
  simp only [ContinuousMap.coe_mk]
  ring

/-- Every path has a continuous angle. -/
theorem exists_angle {x y : X} (γ : Path x y) :
    ∃ L : C(I, ℝ), ∀ s, Circle.exp (L s) = ℓ (γ s) :=
  ⟨_, fun s => congrFun (Circle.isCoveringMap_exp.liftPath_lifts (ℓ.comp γ.toContinuousMap)
    (Complex.arg (ℓ x)) (image_source ℓ γ)) s⟩

/-- Homotopic paths have the same displacement. -/
theorem displacement_homotopic {x y : X} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    displacement ℓ γ = displacement ℓ γ' := by
  obtain ⟨H⟩ := h
  simp only [displacement]
  rw [Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    ⟨H.compContinuousMap ℓ⟩ _ (image_source ℓ γ) (image_source ℓ γ')]

/-- Displacements add under concatenation. -/
theorem displacement_trans {x y z : X} (γ : Path x y) (γ' : Path y z) :
    displacement ℓ (γ.trans γ') = displacement ℓ γ + displacement ℓ γ' := by
  obtain ⟨L, hL⟩ := exists_angle ℓ γ
  obtain ⟨L', hL'⟩ := exists_angle ℓ γ'
  let P : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  let P' : Path (L 1) (L' 1 + (L 1 - L' 0)) :=
    ⟨⟨fun s => L' s + (L 1 - L' 0), by fun_prop⟩, by simp, by simp⟩
  have hP : ∀ s, Circle.exp ((P.trans P').toContinuousMap s) = ℓ ((γ.trans γ') s) := by
    intro s
    change Circle.exp ((P.trans P') s) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hL _
    · change Circle.exp (L' _ + (L 1 - L' 0)) = _
      simp [Circle.exp_add, Circle.exp_sub, hL, hL']
  rw [displacement_eq ℓ _ _ hP, displacement_eq ℓ γ L hL, displacement_eq ℓ γ' L' hL']
  change ((P.trans P') 1 - (P.trans P') 0) / _ = _
  rw [Path.target, Path.source]
  ring

/-- Reversing a path negates its displacement. -/
theorem displacement_symm {x y : X} (γ : Path x y) :
    displacement ℓ γ.symm = -displacement ℓ γ := by
  obtain ⟨L, hL⟩ := exists_angle ℓ γ
  rw [displacement_eq ℓ γ L hL, displacement_eq ℓ γ.symm (L.comp ⟨σ, unitInterval.continuous_symm⟩)
    fun s => hL _]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_one,
    unitInterval.symm_zero]
  ring

end Circle
