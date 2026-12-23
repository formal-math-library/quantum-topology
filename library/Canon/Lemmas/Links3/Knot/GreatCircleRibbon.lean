/-
The points of the round annulus in the 3-sphere, in coordinates of four-space.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.RibbonGraph.RoundSphere

/-!
# The framed great circle

The round annulus in the 3-sphere is the great circle on which the last two coordinates vanish,
framed by the third unit vector.

## Main results

* `Published3.fderiv_coe_roundChart_vertical`: the vertical framing of the round circle of the cube
  goes to a multiple of the third unit vector.
* `Published3.mem_strands_roundGraph`: the points of the great circle, with the velocity and this
  framing, are points of the round annulus.
-/

open CategoryTheory RibbonGraphB Set Metric
open scoped Manifold ContDiff

namespace Published3

/-- Four-space has dimension 4. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The image in `ℝ⁴` of the vertical vector at a point of the round circle. -/
theorem fderiv_coe_roundChart_vertical (s : ℝ) :
    fderiv ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4))) (roundStrand s)
        ((0, 0, 1) : ℝ × ℝ × ℝ) = !₂[0, 0, 4, 0] := by
  have hG : DifferentiableAt ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4)))
      (roundStrand s) :=
    mdifferentiableAt_iff_differentiableAt.1 ((((contMDiff_coe_sphere (n := 3) (m := 1))
      (roundChart (roundStrand s))).mdifferentiableAt one_ne_zero).comp _
        (contMDiff_roundChart.mdifferentiableAt (by simp)))
  have hs : HasDerivAt (fun h : ℝ => roundStrand s + h • ((0, 0, 1) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, 1) : ℝ × ℝ × ℝ)).const_add
      (roundStrand s)
  refine (hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)).unique ?_
  have h2 : ∀ h : ℝ, roundScale (roundStrand s + h • ((0, 0, 1) : ℝ × ℝ × ℝ)) =
      !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 4 * h] := fun h => by
    rw [roundScale, Skein.ofCoords3_apply]
    ext i
    fin_cases i <;> simp [roundStrand]
  have hn : ∀ h : ℝ, ‖(!₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 4 * h] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 + 16 * h ^ 2 := fun h => by
    rw [Knot.norm_sq_eq_sum_three]
    show Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2 + (4 * h) ^ 2 = _
    rw [Real.cos_sq_add_sin_sq]
    ring
  have hd : ∀ a b c : ℝ, HasDerivAt (fun h : ℝ => (a + b * h + c * h ^ 2) / (1 + 16 * h ^ 2 + 1))
      (b / 2) 0 := fun a b c => by
    have h1 : HasDerivAt (fun h : ℝ => a + b * h + c * h ^ 2) b 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
    have h2 : HasDerivAt (fun h : ℝ => 1 + 16 * h ^ 2 + 1) 0 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 16).const_add 1).add_const 1
    refine (h1.fun_div h2 (by norm_num)).congr_deriv ?_
    norm_num
    ring
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  simp only [roundChart, Function.comp_apply, Knot.stereoInv_apply, h2, hn]
  fin_cases i
  · exact (hd (2 * Real.cos (2 * Real.pi * s)) 0 0).congr_deriv (by simp) |>.congr_of_eventuallyEq
      (.of_forall fun h => by simp)
  · exact (hd (2 * Real.sin (2 * Real.pi * s)) 0 0).congr_deriv (by simp) |>.congr_of_eventuallyEq
      (.of_forall fun h => by simp)
  · exact (hd 0 8 0).congr_deriv (by norm_num) |>.congr_of_eventuallyEq
      (.of_forall fun h => by simp; ring)
  · exact (hd 0 0 16).congr_deriv (by simp) |>.congr_of_eventuallyEq
      (.of_forall fun h => by simp)

/-- A point of the great circle with a positive multiple of its velocity and of the third unit
vector as framing is a point of the round annulus. -/
theorem mem_strands_roundGraph {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ Sphere3.greatCircle)
    {u w : TangentSpace (𝓡 3) x} {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β)
    (hu : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x u =
      κ • !₂[-x.1 1, x.1 0, 0, 0])
    (hw : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x w =
      β • !₂[0, 0, 1, 0]) :
    (⟨x, u, w, X⟩ : Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ (roundGraph X true).strands := by
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, roundChart (roundStrand s) = x := by
    rw [← roundChart_image_range_roundStrand] at hx
    obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hx
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, congrArg roundChart ?_⟩
    exact roundStrand_eq_iff.2 ⟨-⌊s⌋, by rw [Int.fract]; push_cast; ring⟩
  have hpi := Real.pi_pos
  have hinj := injective_mvfderiv_subtypeVal_sphere (n := 3) (roundChart (roundStrand s))
  have key := Manifold.fderiv_coe_sphere_comp_apply 3
    (contMDiff_roundChart.mdifferentiableAt (x := roundStrand s) (by simp))
  have h1 : u = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s)
      ((κ / (2 * Real.pi)) • deriv roundStrand s) := hinj (by
    rw [← key, map_smul, fderiv_coe_roundChart_deriv_roundStrand, smul_smul,
      div_mul_cancel₀ _ (by positivity)]
    exact hu.trans (by rw [coe_roundChart_roundStrand]; rfl))
  have h2 : w = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s)
      ((β / 4) • ((0, 0, 1) : ℝ × ℝ × ℝ)) := hinj (by
    rw [← key, map_smul, fderiv_coe_roundChart_vertical]
    refine hw.trans ?_
    ext i
    fin_cases i <;> simp)
  rw [h1, h2]
  refine ⟨_, ⟨(0 : Fin 1), s, hs, κ / (2 * Real.pi), by positivity, β / 4, by positivity, 0, rfl⟩,
    congrArg (Sigma.mk _) (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
  · exact congrArg (fun a => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s)
      (a • deriv roundStrand s)) (mul_one (κ / (2 * Real.pi)))
  · exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s))
      ((congrArg (_ + ·) (zero_smul ℝ (deriv roundStrand s))).trans (add_zero _))

end Published3
