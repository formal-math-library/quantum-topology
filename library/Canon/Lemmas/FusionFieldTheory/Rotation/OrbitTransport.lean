import Canon.Lemmas.FusionFieldTheory.FixedPoints.Connected
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Constant maps at vertices of one component

Two vertices of a Kan complex in one component give homotopic constant maps out of any simplicial
set, by a homotopy along an edge between them.

## Main results

* `FusionFieldTheory.Rotation.exists_homotopy_const_of_π₀`: the homotopy.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.Rotation

variable {G Y : SSet.{u}}

/-- The constant maps at two vertices in one component are homotopic. -/
theorem exists_homotopy_const_of_π₀ [SSet.KanComplex Y] {y y' : Y _⦋0⦌}
    (h : SSet.π₀.mk y = SSet.π₀.mk y') :
    ∃ q : G ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ q = SSet.const y ∧ SSet.ι₁ ≫ q = SSet.const y' := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  refine ⟨snd G Δ[1] ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
  · have hv : (SSet.ι₀ : G ⟶ G ⊗ Δ[1]) ≫ snd G Δ[1] =
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : G ⟶ Δ[0]) ≫ intervalVertex 0 := by
      rw [SSet.ι₀_snd, intervalVertex, SSet.comp_const]
    rw [← Category.assoc, hv, Category.assoc, intervalVertex_zero_comp_edge, SSet.comp_const]
  · have hv : (SSet.ι₁ : G ⟶ G ⊗ Δ[1]) ≫ snd G Δ[1] =
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : G ⟶ Δ[0]) ≫ intervalVertex 1 := by
      rw [SSet.ι₁_snd, intervalVertex, SSet.comp_const]
    rw [← Category.assoc, hv, Category.assoc, intervalVertex_one_comp_edge, SSet.comp_const]

end FusionFieldTheory.Rotation
