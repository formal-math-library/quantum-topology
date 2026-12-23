/-
Lemmas of `TubeLinking`, with lighter imports.
-/
import Canon.Lemmas.Knot.TubeProduct
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Topology.Homotopy.Lifting

/-!
# Linking numbers inside a tube

The lemmas of `Knot.TubeLinking` that the proofs of the Floer groups use.

## Main results

* `Knot.Tube.exists_continuous_lift_to_coordinates'`
-/

open scoped Manifold ContDiff unitInterval

open Set Function Real

noncomputable section

namespace Knot

namespace Tube

section lift

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A map of a simply connected space into the open solid torus of a tube lifts to `ℝ × ℂ`. -/
theorem exists_continuous_lift_to_coordinates' (A : Tube L) (i : Fin n) {Y : Type*}
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (f : C(Y, M)) (hf : ∀ y, f y ∈ range (A i)) :
    ∃ g : C(Y, ℝ × ℂ), ∀ y, A i (g y) = f y := by
  let r : C(Y, AddCircle (2 * π) × ℂ) :=
    ⟨fun y => (A.rangeHomeomorph i).symm ⟨f y, hf y⟩,
      (A.rangeHomeomorph i).symm.continuous.comp (f.continuous.subtype_mk _)⟩
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (r y₀).1
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * π)).existsUnique_continuousMap_lifts
      ((⟨Prod.fst, continuous_fst⟩ : C(AddCircle (2 * π) × ℂ, AddCircle (2 * π))).comp r) y₀ x₀ hx₀
  refine ⟨⟨fun y => (θ y, (r y).2), θ.continuous.prodMk (continuous_snd.comp r.continuous)⟩,
    fun y => ?_⟩
  have h1 : ((θ y : AddCircle (2 * π)), (r y).2) = r y := Prod.ext (congrFun hθ y) rfl
  show A i (θ y, (r y).2) = f y
  rw [← A.coe_rangeHomeomorph_coe i, h1]
  exact congrArg Subtype.val ((A.rangeHomeomorph i).apply_symm_apply ⟨f y, hf y⟩)

end lift

end Tube

end Knot
