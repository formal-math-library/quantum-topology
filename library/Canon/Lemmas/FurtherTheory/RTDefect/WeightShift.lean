/-
Shifting the weight of a defect cobordism.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.LagrangianChange

/-!
# The weight of a defect cobordism

A defect cobordism followed by a cylinder of weight `n` over its outgoing surface is the same
cobordism with its weight increased by `n`, so in a theory weights act by the cylinders.

## Main results

* `FurtherTheory.represents_iff`: representing a morphism of decorated bordisms.
* `FurtherTheory.exists_isGluing_weight`: the weighted cylinder at the outgoing end.
-/

open CategoryTheory BordismB LinearMap.BilinForm DefectTQFT DefectTQFT.RTDefect

noncomputable section

universe u

namespace FurtherTheory

variable {D : DefectData.{u} 3} {S T : DefectSurface D}

/-- A defect cobordism represents the class of its decorated bordism, and no other morphism. -/
theorem represents_iff {X : DefectCobordism S T} {φ : S.shape ⟶ T.shape} :
    X.Represents φ ↔ X.shape.toHom = φ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  exact DefectBordism.toHom_eq_toHom_iff.symm

/-- A cobordism followed by a cylinder of weight `n` is that cobordism with `n` added to its
weight. -/
theorem exists_isGluing_weight (M : DefectCobordism S T) (n : ℤ) :
    ∃ J : DefectCobordism T T, J.weight = n ∧ J.shape.toHom = 𝟙 T.shape ∧
      DefectCobordism.IsGluing M J
        (withEnds M S.lagrangian S.isLagrangian T.lagrangian T.isLagrangian (M.weight + n)) := by
  obtain ⟨J, hJe, hJs⟩ := exists_cylinder T n
  have hJ : J.shape.toHom = 𝟙 T.shape :=
    (congrArg DefectBordism.toHom hJs).trans (DefectBordism.toHom_cylinder _)
  refine ⟨J, congrArg ExtendedBordismB.weight hJe, hJ, ?_, ?_⟩
  · rw [hJe]
    obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_self_cylinder M.toBordismB
    obtain ⟨γ, hγ, hL⟩ := T.isLagrangian
    refine ⟨j₁, j₂, hj, γ, hγ, ?_⟩
    show M.weight + n = M.weight + n - γ.maslovIndexB (M.toBordismB.pushLagrangian S.lagrangian)
      T.lagrangian ((BordismB.cylinder T.surface).pullLagrangian T.lagrangian)
    rw [show (BordismB.cylinder T.surface).pullLagrangian T.lagrangian = T.lagrangian from
        map_comap_map_outEnd_cylinder _ _,
      maslovIndexB_eq_zero_of_forall_mem γ hL.1 fun x _ y hy hxy => by
        simpa using T.lagrangian.sub_mem hxy hy, sub_zero]
  · exact represents_iff.2 (by
      show M.shape.toHom = M.shape.toHom ≫ J.shape.toHom
      rw [hJ, Category.comp_id])

end FurtherTheory

end
