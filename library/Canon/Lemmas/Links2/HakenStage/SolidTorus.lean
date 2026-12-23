/-
The boundary of the solid torus is compressible.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TopManifold.Boundary

/-!
# The boundary of the solid torus

The meridian of the solid torus `D² × S¹` bounds a disc in the solid torus, but not on its
boundary.
-/

open Metric Set

namespace Published2.HakenStage

/-- The boundary of the solid torus is a torus. -/
noncomputable def boundarySolidTorusHomeomorph :
    TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) ≃ₜ Circle × Circle :=
  (Homeomorph.setCongr TopManifold.boundary_solidTorus).trans
    { toFun := fun z => (⟨z.1.1, mem_sphere_zero_iff_norm.2 z.2⟩, z.1.2)
      invFun := fun z => ⟨(Circle.toClosedBall z.1, z.2), Circle.norm_coe z.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)
      continuous_invFun := by fun_prop }

/-- The boundary of the solid torus is not injective on fundamental groups. -/
theorem not_isPi1Injective_boundary_solidTorus :
    ¬ Manifold3.IsPi1Injective (TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle)) := by
  rw [TopManifold.boundary_solidTorus]
  intro h
  obtain ⟨g, hg, hgS, hgd⟩ := h.exists_extension (fun z => (z, 1)) (by fun_prop) fun z hz => hz
  classical
  let r : ℂ → ℂ := fun x => if hx : x ∈ closedBall (0 : ℂ) 1 then ((g ⟨x, hx⟩).1 : ℂ) else 0
  refine Brouwer.not_exists_retraction (E := ℂ) (r := r) ?_ (fun x hx => ?_) fun x hx => ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun w => ((g w).1 : ℂ)) (by fun_prop) fun w => ?_
    simp [r, domRestrict_apply, mem_closedBall_zero_iff.1 w.2]
  · have hm : x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx
    simp only [r, dif_pos hm]
    exact hgS (mem_range_self (⟨x, hm⟩ : closedBall (0 : ℂ) 1))
  · have hm : x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx.le
    simp only [r, dif_pos hm, hgd ⟨x, hm⟩ hx]

end Published2.HakenStage
