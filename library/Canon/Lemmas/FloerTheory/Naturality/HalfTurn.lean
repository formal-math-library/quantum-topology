/-
The half turn of the based three-sphere is isotopic to the identity.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices

/-!
# The half turn of the sphere

The half turn of the coordinates `x₁`, `x₂` of the three-sphere is the last member of the family
of rotations of these coordinates, which fix the chosen point.

## Main results

* `FloerAnalysis.SphereVertices.isIsotopicToId_turn`: the half turn is isotopic to the identity.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis.SphereVertices

/-- The rotation of the coordinates `x₁`, `x₂` of four-space by the angle `t`. -/
noncomputable def turnIsometry (t : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (swapOneThree.trans (Manifold.rotLastTwo (Circle.exp t))).trans
    swapOneThree.symm

/-- The rotation by the angle `t` as a diffeomorphism of the based sphere. -/
noncomputable def turnBy (t : ℝ) :
    BasedDiffeomorphism StabilisationExample.baseSphere StabilisationExample.baseSphere :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  { toDiffeomorph :=
      { toEquiv := Manifold.sphereEquiv (turnIsometry t)
        contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
        contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
    preserves := (Manifold.preserves_sphereEquiv_iff 3 _).2 (by
      have h : ((turnIsometry t).toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
          swapOneThree.symm.toLinearEquiv.toLinearMap ∘ₗ
            (Manifold.rotLastTwo (Circle.exp t)).toLinearEquiv.toLinearMap ∘ₗ
              swapOneThree.symm.toLinearEquiv.symm.toLinearMap := rfl
      rw [h, LinearMap.det_conj]
      exact Grid.det_rotLastTwo_pos _)
    map_basepoint := by
      refine Subtype.ext ?_
      show turnIsometry t (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)).1 =
        (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)).1
      simp only [turnIsometry, LinearIsometryEquiv.trans_apply]
      rw [Manifold.rotLastTwo_apply_of_eq_zero, LinearIsometryEquiv.symm_apply_apply] <;>
        simp [swapOneThree, Manifold.swapPairs_apply, Manifold.swapZeroTwo_apply,
          SphereDiagram.embed_zero, SphereDiagram.coe_wPt] }

/-- The turns of the last two coordinates by the angles `tθ` depend smoothly on `t` and the
point. -/
theorem contMDiff_rotLastTwo (θ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (p.1 * θ))) p.2 := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have hd : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      Manifold.rotLastTwo (Circle.exp (p.1 * θ)) p.2 := by
    have hre : ∀ a : ℝ, (Circle.exp a : ℂ).re = Real.cos a := fun a => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : ∀ a : ℝ, (Circle.exp a : ℂ).im = Real.sin a := fun a => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [-Circle.coe_exp, hre, him] <;> fun_prop
  exact (hd.contMDiff.comp (contMDiff_fst.prodMk_space
    ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (m := ∞)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))))).codRestrict_sphere _

/-- **The half turn of the sphere is isotopic to the identity.** -/
theorem isIsotopicToId_turn : turn.IsIsotopicToId := by
  refine ⟨turnBy 0, fun x => Subtype.ext ?_, fun t => turnBy (t * Real.pi), ?_,
    fun x => by simp, fun x => Subtype.ext ?_⟩
  · show turnIsometry 0 x.1 = x.1
    simp only [turnIsometry, LinearIsometryEquiv.trans_apply, Circle.exp_zero,
      Manifold.rotLastTwo_one_apply, LinearIsometryEquiv.symm_apply_apply]
  · have := Manifold.fact_finrank_euclideanSpace_succ 3
    have h := (Manifold.contMDiff_sphereEquiv (n := 3)
        swapOneThree.symm).of_le (m := ∞) le_top |>.comp
      ((contMDiff_rotLastTwo Real.pi).comp
        (contMDiff_fst.prodMk (((Manifold.contMDiff_sphereEquiv (n := 3)
          swapOneThree).of_le (m := ∞) le_top).comp contMDiff_snd)))
    exact h
  · show turnIsometry (1 * Real.pi) x.1 = _
    rw [one_mul]
    rfl

end FloerAnalysis.SphereVertices
