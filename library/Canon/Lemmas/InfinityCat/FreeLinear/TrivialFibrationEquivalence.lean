import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.ModuleUnit.CylinderEnds

/-!
# Edges in the fibres of trivial fibrations

For a map with the right lifting property against monomorphisms into a quasicategory, the source
is a quasicategory and the edges over degenerate ones are invertible.  That the map is an
equivalence is `InfinityCat.isEquivalence_of_trivialFibration`.

## Main results

* `InfinityCat.quasicategory_of_rlp`, `InfinityCat.isInvertibleEdge_of_rlp`.
* `InfinityCat.areNaturallyEquivalentOver_of_rlp`: maps with the same composite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}} {φ : X ⟶ Y} (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
include hφ

/-- A trivial fibration is an inner fibration. -/
theorem innerFibration_of_rlp : InnerFibration φ :=
  ⟨fun _ _ i hi => hφ i (innerHornInclusions_le_monomorphisms _ hi)⟩

/-- The source of a trivial fibration over a quasicategory is a quasicategory. -/
theorem quasicategory_of_rlp [Quasicategory Y] : Quasicategory X where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ φ)
    obtain ⟨σ, hσ, -⟩ := exists_lift_of_rlp_mono hφ Λ[n + 2, i].ι σ₀ τ hτ
    exact ⟨σ, hσ.symm⟩

/-- An edge over a degenerate one along a trivial fibration is invertible. -/
theorem isInvertibleEdge_of_rlp [Quasicategory Y] {e : X _⦋1⦌} {y : Y _⦋0⦌}
    (he : φ.app _ e = Y.σ 0 y) : X.IsInvertibleEdge e := by
  have := innerFibration_of_rlp hφ
  have hc : IsCoCartesianEdge φ e := by
    rw [← Category.comp_id φ, isCoCartesianEdge_comp_iff_of_rlp hφ]
    exact isCoCartesianEdge_id _
  exact hc.invStruct_of_degenerate he

/-- Two maps with the same composite with a trivial fibration are naturally equivalent over it. -/
theorem areNaturallyEquivalentOver_of_rlp {K : SSet.{u}} [Quasicategory Y] {f g : K ⟶ X}
    (h : f ≫ φ = g ≫ φ) : AreNaturallyEquivalentOver φ f g := by
  have := innerFibration_of_rlp hφ
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift_of_rlp_mono hφ (cylinderEnds K).ι
    (cylinderEnds.glue ![f, g]) (fst K Δ[1] ≫ f ≫ φ) (cylinderEnds.hom_ext₀ fun j => by
      rw [cylinderEnds.incl_glue_assoc, cylinderEnds.incl_ι_assoc, lift_fst_assoc,
        Category.id_comp]
      fin_cases j
      · rfl
      · exact h.symm)
  have hend : ∀ j : Fin 2,
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ l = ![f, g] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, hl₁, cylinderEnds.incl_glue]
  refine areNaturallyEquivalentOver_of_transformation l (hend 0) (hend 1) hl₂ fun k => ?_
  obtain ⟨I⟩ := isInvertibleEdge_of_rlp hφ (y := (f ≫ φ).app _ k) (app_component_eq hl₂ k)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
