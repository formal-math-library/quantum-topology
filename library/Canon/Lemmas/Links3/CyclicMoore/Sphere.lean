/-
The disc with its boundary collapsed is the sphere.
-/
import Canon.Lemmas.Links3.CyclicMoore.Cells
import Canon.Lemmas.Topology.CWComplex.Sphere

/-!
# The case of the infinite cyclic group

For `m = 0` the relation `Published3.mooreSetoid m` collapses the boundary of the disc to a point,
and the quotient is the sphere: the one-point compactification of the plane.

## Main results

* `Published3.CyclicMoore.homeomorphSphere`: the homeomorphism.
-/

open Metric Set Topology Function Canon.CubeBall

noncomputable section

namespace Published3.CyclicMoore

/-- The map of the closed disc onto the sphere which stretches the open disc onto the plane. -/
def toSphere : C(closedBall (0 : ℂ) 1, OnePoint (Fin 2 → ℝ)) :=
  ⟨fun z => OnePoint.radialCell 2 (cubeToDisc.symm z),
    (OnePoint.continuousOn_radialCell 2).comp_continuous (by fun_prop) fun z => by
      rw [mem_closedBall_zero_iff, ← norm_cubeToDisc, Homeomorph.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 z.2⟩

theorem norm_symm (z : closedBall (0 : ℂ) 1) : ‖cubeToDisc.symm z‖ = ‖(z : ℂ)‖ := by
  rw [← norm_cubeToDisc, Homeomorph.apply_symm_apply]

theorem toSphere_eq_iff (u v : closedBall (0 : ℂ) 1) :
    toSphere u = toSphere v ↔ proj 0 u = proj 0 v := by
  have hb : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → toSphere w = OnePoint.infty := fun w hw =>
    OnePoint.radialCell_apply_of_le ((norm_symm w).trans hw).ge
  have hi : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≠ 1 →
      cubeToDisc.symm w ∈ (OnePoint.radialCell 2).source := fun w hw =>
    mem_ball_zero_iff.2 ((norm_symm w).trans_lt
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2) hw))
  rw [proj_eq_iff]
  simp only [pow_zero, and_true]
  constructor
  · intro h
    by_cases hu : ‖(u : ℂ)‖ = 1 <;> by_cases hv : ‖(v : ℂ)‖ = 1
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd ((hb u hu).symm.trans h).symm ((OnePoint.radialCell 2).map_source (hi v hv))
    · exact absurd (h.trans (hb v hv)) ((OnePoint.radialCell 2).map_source (hi u hu))
    · exact Or.inl (Subtype.ext (cubeToDisc.symm.injective
        ((OnePoint.radialCell 2).injOn (hi u hu) (hi v hv) h)))
  · rintro (rfl | ⟨hu, hv⟩)
    · rfl
    · rw [hb u hu, hb v hv]

theorem toSphere_surjective : Surjective toSphere := fun p => by
  induction p using OnePoint.rec with
  | infty => exact ⟨⟨1, by simp⟩, OnePoint.radialCell_apply_of_le (by
      rw [norm_symm]
      simp)⟩
  | coe x =>
    have hx := OnePoint.coe_ne_infty x
    have h := (OnePoint.radialCell 2).map_target hx
    refine ⟨⟨cubeToDisc ((OnePoint.radialCell 2).symm x), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_cubeToDisc]
      exact (mem_ball_zero_iff.1 h).le
    · change OnePoint.radialCell 2 (cubeToDisc.symm (cubeToDisc _)) = _
      rw [Homeomorph.symm_apply_apply]
      exact (OnePoint.radialCell 2).right_inv hx

/-- The disc with its boundary collapsed to a point is homeomorphic to the sphere. -/
def homeomorphSphere : Space 0 ≃ₜ OnePoint (Fin 2 → ℝ) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Quotient.lift toSphere fun u v h => (toSphere_eq_iff u v).2 (Quotient.sound h))
    ⟨by
      intro p q h
      obtain ⟨u, rfl⟩ := proj_surjective 0 p
      obtain ⟨v, rfl⟩ := proj_surjective 0 q
      exact (toSphere_eq_iff u v).1 h,
    fun p => by
      obtain ⟨z, rfl⟩ := toSphere_surjective p
      exact ⟨proj 0 z, rfl⟩⟩) (toSphere.continuous.quotient_lift _)

end Published3.CyclicMoore

end
