/-
The group of the unlink of two parallel circles maps onto a free group of rank two.
-/
import Canon.Lemmas.Knot.TwoUnlink
import Canon.Lemmas.Surface.PointPush.PantsGroup

/-!
# The group of the unlink of two parallel circles

The projection `(z, w) ↦ z / max(|w|, 1/2)` maps the complement of the unlink
`Knot.TwoUnlink.unlink` to the plane without `0` and `1`, and it has a section over the disc
`|ζ| ≤ 3/2`, which contains the two loops that generate the fundamental group of the plane
without two points freely.  So the group of the unlink maps onto a free group of rank two.

## Main results

* `Knot.TwoUnlink.exists_surjective_freeGroup`: a surjective homomorphism from the group of the
  unlink onto the free group on two generators.
-/

open scoped Manifold ContDiff
open Metric Real Knot.SphereTube Surface.PointPush

noncomputable section

namespace Knot.TwoUnlink

/-- The projection sends the base point of the complement of the unlink to the point `1/2`. -/
theorem toPlane_base : toPlane base = pantsBase :=
  toPlane_lift pantsBase (by
    show ‖(1 / 2 : ℂ)‖ ≤ 3 / 2
    norm_num)

/-- The loop around `0` stays in the disc `|ζ| ≤ 3/2`. -/
theorem norm_pantsLoopZero_le (t : unitInterval) : ‖(pantsLoopZero t : ℂ)‖ ≤ 3 / 2 := by
  show ‖(1 / 2 : ℂ) * (Circle.loop 0 1 t : ℂ)‖ ≤ 3 / 2
  rw [norm_mul, Circle.norm_coe]
  norm_num

/-- The loop around `1` stays in the disc `|ζ| ≤ 3/2`. -/
theorem norm_pantsLoopOne_le (t : unitInterval) : ‖(pantsLoopOne t : ℂ)‖ ≤ 3 / 2 := by
  show ‖1 + (1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ)‖ ≤ 3 / 2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Circle.norm_coe]
  norm_num

/-- The projection sends the class of the lift of a loop in the disc `|ζ| ≤ 3/2` to the class of
the loop. -/
theorem mapOfEq_toPlane_lift (γ : Path pantsBase pantsBase) (h : ∀ t, ‖(γ t : ℂ)‖ ≤ 3 / 2) :
    FundamentalGroup.mapOfEq toPlane toPlane_base
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.map lift.continuous : Path base base))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  rw [FundamentalGroup.mapOfEq_apply]
  change (Path.Homotopic.Quotient.mk _).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_cast]
  congr 1
  ext t
  simp only [Path.cast_coe]
  exact congrArg Subtype.val (toPlane_lift (γ t) (h t))

/-- **The group of the unlink of two components maps onto a free group of rank two.**  The
projection of the complement to the plane without two points induces a surjective homomorphism
of fundamental groups, since the two free generators lift. -/
theorem exists_surjective_freeGroup :
    ∃ ρ : FundamentalGroup unlink.complement base →* FreeGroup (Fin 2),
      Function.Surjective ρ := by
  obtain ⟨eP, h0, h1⟩ := exists_mulEquiv_freeGroup_pantsLoop
  refine ⟨eP.toMonoidHom.comp (FundamentalGroup.mapOfEq toPlane toPlane_base), ?_⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨_, (congrArg eP (mapOfEq_toPlane_lift pantsLoopZero norm_pantsLoopZero_le)).trans h0⟩
  · exact ⟨_, (congrArg eP (mapOfEq_toPlane_lift pantsLoopOne norm_pantsLoopOne_le)).trans h1⟩

end Knot.TwoUnlink
