/-
Closed level curves as injective images of the circle.
-/
import Canon.Lemmas.Knot.LevelPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Closed curves in a plane `x = c` as images of the circle

A continuous periodic curve in a plane `x = c` of `ℝ³` that takes equal values only at times
that differ by a multiple of the period is, read in the complex coordinate of the plane, the
image of the circle under an injective continuous map
(`Knot.exists_circle_of_periodic`).
-/

open Set

namespace Knot

/-- The complex coordinate of the projection to a plane `x = const` is continuous. -/
theorem continuous_planeCoord : Continuous planeCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk
      (EuclideanSpace.proj (2 : Fin 3)).continuous)

/-- **A periodic curve without double points in a plane `x = c` is a circle.**  Let `g` be a
continuous curve in the plane `x = c` of `ℝ³`, of period `T > 0`, that takes equal values only
at times differing by a multiple of `T`.  Then its image is the image, under the complex
coordinate of the plane, of an injective continuous map from the circle to `ℂ`. -/
theorem exists_circle_of_periodic {c T : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : Continuous g) (hT : 0 < T) (hper : ∀ t, g (t + T) = g t)
    (hinj : ∀ s t, g s = g t → ∃ m : ℤ, s - t = m * T) (hlev : ∀ t, g t 0 = c) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      levelPoint c '' Set.range γ = Set.range g := by
  have hgc : ∀ t, levelPoint c (planeCoord (g t)) = g t := fun t => by
    rw [← hlev t, levelPoint_planeCoord]
  have hp : Function.Periodic (fun t => planeCoord (g t)) T := fun t => by
    show planeCoord (g (t + T)) = planeCoord (g t)
    rw [hper t]
  have hcont : Continuous hp.lift := by
    refine (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff.2 ?_
    exact continuous_planeCoord.comp hg
  have hlinj : Function.Injective hp.lift := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ s => ?_
    induction y using QuotientAddGroup.induction_on with | _ t => ?_
    rw [hp.lift_coe, hp.lift_coe] at hxy
    have hst : g s = g t := by rw [← hgc s, ← hgc t, hxy]
    obtain ⟨m, hm⟩ := hinj s t hst
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by rw [hm, zsmul_eq_mul]⟩
  refine ⟨hp.lift ∘ (AddCircle.homeomorphCircle hT.ne').symm,
    hcont.comp (AddCircle.homeomorphCircle hT.ne').symm.continuous,
    hlinj.comp (AddCircle.homeomorphCircle hT.ne').symm.injective, ?_⟩
  rw [range_comp, (AddCircle.homeomorphCircle hT.ne').symm.surjective.range_eq, image_univ]
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    induction x using QuotientAddGroup.induction_on with | _ s => ?_
    rw [hp.lift_coe, hgc s]
    exact mem_range_self s
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨(t : AddCircle T), rfl⟩, by rw [hp.lift_coe, hgc t]⟩

end Knot
