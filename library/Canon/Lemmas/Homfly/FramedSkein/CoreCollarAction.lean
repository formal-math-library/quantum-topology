/-
Gluing along the collar with the core in the direction of the second circle.
-/
import Canon.Lemmas.Homfly.FramedSkein.CollarModule
import Canon.Lemmas.Homfly.FramedSkein.CoreCollar
import Canon.Lemmas.Homfly.FramedSkein.SlopePowerSums

/-!
# Gluing onto the solid torus, the core along the second circle

The shell puts the first circle of the boundary torus along the core of the solid torus.  Gluing
with the core in the direction `(0, 1)` is gluing along the shell after a turn of the torus.

* `Homfly.FramedAnnulus.collarAction_coreCollar`.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open TorusPlacement TorusAlgebra Skein

/-- The gluing along the collar with the core in the direction `(0, 1)` is the gluing along the
shell after a turn of the torus. -/
theorem collarAction_coreCollar {R : Type*} [CommRing R] (a z δ : R) :
    FramedSkein.collarAction a z δ isCollarOfEnd_coreCollar =
      (FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell).comp
        (mappingClassMap a z δ coreTurn) := by
  have ho : ∀ p, Collar.outer coreCollar p = Collar.outer Lens.shell (thickMatrix coreTurn p) :=
    fun p => congrFun coreCollar_eq (p.1, Collar.lift p.2)
  have hs : Collar.shrink coreCollar = Collar.shrink Lens.shell := by
    rw [coreCollar_eq, thickMatrix_eq]
    exact Collar.push_comp_prodMap Lens.injective_shell (Homeomorph.bijective _) _
  refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m c hc => ?_
  rw [LinearMap.comp_apply, map_thickMatrix_mk]
  obtain ⟨_, h⟩ := FramedSkein.collarAction_apply_mk a z δ isCollarOfEnd_coreCollar b hb c hc
  obtain ⟨_, h'⟩ := FramedSkein.collarAction_apply_mk a z δ Lens.isCollarOfEnd_shell _
    (hb.comp_of_preserves (contMDiff_thickMatrix coreTurn) (injective_thickMatrix coreTurn)
      (preserves_thickMatrix coreTurn)) c hc
  refine h.trans (Eq.trans ?_ h'.symm)
  simp only [ho, hs]

end Homfly.FramedAnnulus
