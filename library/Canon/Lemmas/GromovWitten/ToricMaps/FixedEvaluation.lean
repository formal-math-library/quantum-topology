/-
The evaluation maps on the space of the fixed maps to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.Evaluation
import Canon.Lemmas.GromovWitten.ToricMaps.FixedSpace

/-!
# Evaluation maps on the space of fixed maps

The evaluation map at a marked point sends a fixed map to a fixed point of the toric threefold.  It
is locally constant.

## Main definitions

* `GromovWitten.ToricMaps.FixedSpace.evaluation`

## Main results

* `GromovWitten.ToricMaps.FixedSpace.evaluation_glue`: its value on the maps with one graph.
* `GromovWitten.ToricMaps.FixedSpace.isLocallyConstant_evaluation`
-/

noncomputable section

namespace GromovWitten.ToricMaps.FixedSpace

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

/-- The **evaluation map** at the `k`-th marked point: the image of this point. -/
def evaluation (k : Fin n) (x : FixedSpace X g n β) : X.ComplexPoints :=
  ToricTriangulation.StableMap.Moduli.evaluation k x.1

/-- The maps with one graph send a marked point to the fixed point at its vertex. -/
@[simp]
theorem evaluation_glue (k : Fin n) (Γ : NumberedGraph X g n β) (y : Γ.Space) :
    evaluation k (Γ.glue y) = X.fixedPoint (Γ.graph.place (Γ.graph.mark k)) := by
  obtain ⟨C, rfl⟩ := NumberedGraph.exists_mk_eq y
  obtain ⟨f, i, j, hA⟩ := Γ.exists_isAssembly C
  exact (congrArg (ToricTriangulation.StableMap.Moduli.evaluation k)
    (NumberedGraph.glueMap_mk hA)).trans (hA.apply_mark Γ.exists_slotVertex_eq k)

/-- The values of the evaluation maps are fixed points. -/
theorem exists_evaluation_eq (k : Fin n) (x : FixedSpace X g n β) :
    ∃ σ, evaluation k x = X.fixedPoint σ := by
  obtain ⟨Γ, y, rfl⟩ := exists_glue_eq x
  exact ⟨_, evaluation_glue k Γ y⟩

/-- **The evaluation maps are locally constant** on the space of fixed maps. -/
theorem isLocallyConstant_evaluation (k : Fin n) :
    IsLocallyConstant (evaluation k : FixedSpace X g n β → X.ComplexPoints) := fun s =>
  isOpen_fixedSpace_iff.2 fun Γ =>
    (IsLocallyConstant.of_constant (fun y : Γ.Space => evaluation k (Γ.glue y)) fun y y' =>
      (evaluation_glue k Γ y).trans (evaluation_glue k Γ y').symm) s

end GromovWitten.ToricMaps.FixedSpace
