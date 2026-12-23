/-
The thickened equator is all of the round 3-sphere but its poles.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.EquatorPush
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The thickened equator

The push of the equator of the round 3-sphere along its normal is an embedding of the round
2-sphere times the line which preserves orientation everywhere.

## Main results

* `FurtherNotions.RTDefect.injective_equatorThickening`,
  `FurtherNotions.RTDefect.preserves_equatorThickening`.
-/

open scoped Manifold ContDiff
open Manifold Module Metric BordismB DefectTQFT.RTDefect

noncomputable section

namespace FurtherNotions.RTDefect

/-- The projection of `ℝ⁴` to `ℝ³`. -/
def equatorProjection : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).smulRight (EuclideanSpace.single i 1)

theorem equatorProjection_apply (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    equatorProjection y i = y i.castSucc := by
  fin_cases i <;> simp [equatorProjection, Fin.sum_univ_three]

/-- The place on the equator and the height of a point off the poles. -/
def equatorReturn (y : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
  (SphereCone.radial ⟨EuclideanSpace.single 0 1, by simp⟩ (equatorProjection y),
    y 3 / ‖equatorProjection y‖)

/-- The projection of a point of the thickened equator. -/
theorem equatorProjection_push (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    equatorProjection (equatorPush p) =
      ‖equatorInclusion p.1.1 + p.2 • northPole‖⁻¹ • p.1.1 := by
  obtain ⟨a, b, c, -⟩ := equatorInclusion_apply p.1.1
  rw [coe_equatorPush]
  ext i
  rw [equatorProjection_apply]
  fin_cases i <;> simp [a, b, c]

/-- The place and the height of a point of the thickened equator. -/
theorem equatorReturn_push (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    equatorReturn (equatorPush p) = p := by
  have hn : 0 < ‖equatorInclusion p.1.1 + p.2 • northPole‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (equatorInclusion_add_ne_zero p.1 p.2))
  refine Prod.ext ?_ ?_
  · rw [equatorReturn, equatorProjection_push]
    exact SphereCone.radial_smul _ hn p.1
  · rw [equatorReturn, equatorProjection_push, coe_equatorPush, norm_smul,
      mem_sphere_zero_iff_norm.1 p.1.2, mul_one, norm_inv, norm_norm]
    obtain ⟨-, -, -, d⟩ := equatorInclusion_apply p.1.1
    simp only [PiLp.smul_apply, PiLp.add_apply, d, smul_eq_mul, zero_add]
    simp
    rw [mul_right_comm, inv_mul_cancel₀ (inv_pos.1 hn).ne', one_mul]

theorem mdifferentiableAt_equatorReturn (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod 𝓘(ℝ)) equatorReturn
      (equatorPush p : EuclideanSpace ℝ (Fin 4)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hx : equatorProjection (equatorPush p) ≠ 0 := by
    rw [equatorProjection_push]
    exact smul_ne_zero (inv_pos.2 (norm_pos_iff.2 (equatorInclusion_add_ne_zero p.1 p.2))).ne'
      (ne_zero_of_mem_unit_sphere p.1)
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 2)
      (fun y => SphereCone.radial ⟨EuclideanSpace.single 0 1, by simp⟩ (equatorProjection y))
      (equatorPush p : EuclideanSpace ℝ (Fin 4)) :=
    MDifferentiableAt.comp _ (((SphereCone.contMDiffOn_radial (n := 2) _).contMDiffAt
      (isOpen_ne.mem_nhds hx)).mdifferentiableAt (by simp))
      equatorProjection.differentiableAt.mdifferentiableAt
  have h2 : DifferentiableAt ℝ (fun y => ‖equatorProjection y‖)
      (equatorPush p : EuclideanSpace ℝ (Fin 4)) := equatorProjection.differentiableAt.norm ℝ hx
  have h3 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => y 3 / ‖equatorProjection y‖)
      (equatorPush p : EuclideanSpace ℝ (Fin 4)) := by
    simp only [div_eq_mul_inv]
    exact (EuclideanSpace.proj (𝕜 := ℝ) 3).differentiableAt.mul (h2.inv (norm_ne_zero_iff.2 hx))
  exact h1.prodMk h3.mdifferentiableAt

/-- The thickening of the equator is injective. -/
theorem injective_equatorThickening : Function.Injective equatorThickening := fun p q h => by
  have h1 := (ModelChange.equiv _ _ _).injective h
  exact (equatorReturn_push p).symm.trans
    ((congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => equatorReturn y) h1).trans
      (equatorReturn_push q))

/-- It preserves orientation everywhere. -/
theorem preserves_equatorThickening (p : (ClosedOrientedManifold.sphere 2).carrier × ℝ) :
    ((ClosedOrientedManifold.sphere 2).orientation.prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation)).PreservesAt
      (BordismB.sphere 2).orientation equatorThickening p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (x₀ := (p.1, 0))
    (isPreconnected_singleton.prod isPreconnected_univ : IsPreconnected ({p.1} ×ˢ Set.univ))
    (fun x _ => (contMDiff_equatorThickening.1 x).of_le (by simp)) (fun x _ => ?_)
    ⟨rfl, trivial⟩ (contMDiff_equatorThickening.2 p.1) ⟨rfl, trivial⟩
  refine bijective_mfderiv_comp_diffeomorph (n := ∞) (by simp)
    (OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    ((contMDiff_equatorPush x).mdifferentiableAt (by simp)) ?_
  refine bijective_mfderiv_of_leftInverse (f := equatorPush)
    (g := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => equatorReturn y)
    ((contMDiff_equatorPush x).mdifferentiableAt (by simp)) ?_
    (Filter.Eventually.of_forall equatorReturn_push) (by simp [Module.finrank_prod])
  exact (mdifferentiableAt_equatorReturn x).comp _
    ((contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero)

end FurtherNotions.RTDefect
