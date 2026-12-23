/-
The circles of a diagram of genus one of the product of the 2-sphere and the circle.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.SphereCircle.Combing
import Canon.Lemmas.Manifold3.HeegaardSphereCircle

/-!
# A diagram of genus one of the product of the 2-sphere and the circle

The surface is the plane `z = 0` of punctured space modulo the dilation. The lower circle is the
circle of radius `7` in it, based at `(7, 0, 0)`; the upper one is the circle of radius `8`,
based at `(-8, 0, 0)`.

## Main results

* `Kuperberg.SphereCircle.isHeegaardDiagram`: the two circles form a Heegaard diagram.
* `Kuperberg.SphereCircle.frameGradient_height`: the differential of the height in the frame,
  on the surface.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Module

namespace Kuperberg.SphereCircle

/-- The third coordinate of the sphere factor; its zero set is the surface. -/
def height (p : Space) : ℝ := (p.1 : EuclideanSpace ℝ (Fin 3)) 2

/-- The lower handlebody. -/
def lowerBody : Set Space := {p | height p ≤ 0}

/-- The upper handlebody. -/
def upperBody : Set Space := {p | 0 ≤ height p}

/-- The height at the image of a vector. -/
theorem height_proj {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    height (proj u) = ‖u‖⁻¹ * u 2 := by
  rw [height, proj, coe_direction hu]
  rfl

/-- A point of the circle `z = 0` of the unit sphere, with the angle shifted by a half turn for
`ρ = -1`. -/
noncomputable def equator (ρ : ℝ) (u : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ * (u : ℂ).re, ρ * (u : ℂ).im, 0]

/-- A point of the equator has length one. -/
theorem norm_equator {ρ : ℝ} (hρ : ρ ^ 2 = 1) (u : Circle) : ‖equator ρ u‖ = 1 := by
  have h : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [equator, mul_pow, hρ, h]

/-- The circle of radius `R` in the surface. -/
noncomputable def circleAt (R ρ : ℝ) (u : Circle) : Space := proj (R • equator ρ u)

/-- The lower circle. -/
noncomputable def lowerCircle : Fin 1 → Circle → Space := fun _ => circleAt 7 1

/-- The upper circle. -/
noncomputable def upperCircle : Fin 1 → Circle → Space := fun _ => circleAt 8 (-1)

/-- The two coordinates of a point of a circle in the surface. -/
theorem circleAt_eq {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ^ 2 = 1) (u : Circle) :
    ((circleAt R ρ u).1 : EuclideanSpace ℝ (Fin 3)) = equator ρ u ∧
      (circleAt R ρ u).2 = Circle.exp (Real.log R / logRate) := by
  have hn := norm_equator hρ u
  have hu : R • equator ρ u ≠ 0 :=
    smul_ne_zero hR.ne' (fun h => by simp [h] at hn)
  have hR' : ‖R • equator ρ u‖ = R := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  refine ⟨?_, ?_⟩
  · rw [circleAt, proj, coe_direction hu, hR', smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  · rw [circleAt, proj, hR']

/-- The two circles form a Heegaard diagram. -/
theorem isHeegaardDiagram :
    Manifold3.IsHeegaardDiagram 1 lowerBody upperBody lowerCircle upperCircle := by
  obtain ⟨γ, hγ₁, hγ₂⟩ :=
    Manifold3.exists_sphereCircle_equator (Circle.exp (Real.log 8 / logRate))
  have h := Manifold3.isHeegaardDiagram_sphereCircle (Circle.exp (Real.log 7 / logRate))
    (Circle.exp (Real.log 8 / logRate)) (α := lowerCircle) (β := γ)
    (fun i u => (circleAt_eq (by norm_num) (by norm_num) u).1.trans (by simp [equator]))
    (fun i u => (circleAt_eq (by norm_num) (by norm_num) u).2) hγ₁ hγ₂
  obtain ⟨h1, h2, h3⟩ := Manifold3.isHeegaardDiagram_iff.1 h
  have e : (fun j u => γ j (Circle.exp π * u)) = upperCircle := by
    funext j u
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [hγ₁]
      refine Eq.trans ?_ (circleAt_eq (by norm_num) (by norm_num) u).1.symm
      simp [equator, Circle.coe_exp]
    · rw [hγ₂]
      exact (circleAt_eq (by norm_num) (by norm_num) u).2.symm
  exact Manifold3.isHeegaardDiagram_iff.2 ⟨h1, h2, e ▸ h3.comp_mul (Circle.exp π)⟩

/-- The two circles do not meet. -/
theorem lowerCircle_ne_upperCircle (i j : Fin 1) (u v : Circle) :
    lowerCircle i u ≠ upperCircle j v := by
  intro h
  have hu := norm_equator (ρ := 1) (by norm_num) u
  have hv := norm_equator (ρ := -1) (by norm_num) v
  have e1 : ‖(7 : ℝ) • equator 1 u‖ = 7 := by rw [norm_smul, hu]; norm_num
  have e2 : ‖(8 : ℝ) • equator (-1) v‖ = 8 := by rw [norm_smul, hv]; norm_num
  have e := eq_of_proj_eq (norm_pos_iff.1 (by rw [e1]; norm_num))
    (norm_pos_iff.1 (by rw [e2]; norm_num)) h (by rw [e1, e2]; norm_num)
    (by rw [e1, e2]; norm_num)
  rw [e, e2] at e1
  norm_num at e1

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff model 𝓘(ℝ, ℝ) ∞ height := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ height :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.comp
      (contMDiff_coe_sphere.comp contMDiff_fst))
  exact h1.comp ((ContinuousLinearEquiv.toTransContinuousLinearEquiv ((𝓡 2).prod (𝓡 1)) Space
    (n := ∞) modelEquiv).symm.contMDiff)

/-- The differential of the height at a point of the surface, in the coordinates of punctured
space. -/
theorem mfderiv_height {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hz : u 2 = 0)
    (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv model 𝓘(ℝ, ℝ) height (proj u) (mfderiv (𝓡 3) model proj u w) = ‖u‖⁻¹ * w 2 := by
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖⁻¹ * v 2)
      (‖u‖⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) u := by
    have hd : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖⁻¹) u :=
      ((contDiffAt_norm ℝ hu (n := 1)).inv (norm_ne_zero_iff.2 hu)).differentiableAt (by simp)
    have h := hd.hasFDerivAt.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    refine h.congr_fderiv ?_
    rw [show EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) u = u 2 from rfl, hz]
    simp
  have e : (height ∘ proj) =ᶠ[𝓝 u] fun v => ‖v‖⁻¹ * v 2 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v hv
    exact height_proj hv
  have hc := mfderiv_comp u (contMDiff_height.mdifferentiable (by simp) _)
    (mdifferentiableAt_proj hu)
  rw [e.mfderiv_eq, mfderiv_eq_fderiv, h1.fderiv] at hc
  exact (congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => f w) hc).symm

/-- The differential of the height at a point of the surface in the frame: the last row of the
rotation. -/
theorem frameGradient_height {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hz : u 2 = 0)
    (i : Fin 3) : frameGradient frame height (proj u) i = turnMatrix (combing (proj u)) 2 i := by
  rw [frameGradient, frame_proj hu]
  refine (mfderiv_height hu hz _).trans ?_
  show ‖u‖⁻¹ * (‖u‖ * turnLin (combing (proj u)) (EuclideanSpace.single i 1) 2) = _
  rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu), one_mul, turnLin_apply,
    Fin.sum_univ_three]
  fin_cases i <;> simp [turnMatrix]

end Kuperberg.SphereCircle
