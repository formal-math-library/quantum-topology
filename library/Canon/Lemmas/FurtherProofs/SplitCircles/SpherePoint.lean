/-
Two angles and a height as coordinates of the 3-sphere.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.SphereCharts
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.SphereParts

/-!
# Split coordinates of the 3-sphere

Off two great circles a point of the 3-sphere is given by two angles and a height.

## Main definitions and results

* `FurtherProofs.SplitCircles.spherePoint`: the point with these coordinates.
-/

open scoped Manifold ContDiff
open Set Metric Lasagna.SphereSquare FurtherProofs.SingularDetection FarTopology.Excision
open Manifold3

noncomputable section

namespace FurtherProofs.SplitCircles

/-- The point of the 3-sphere with two angles and a height. -/
def spherePoint (p : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  unitPoint ((Circle.exp p.2.1 : ℂ), Complex.exp (p.2.2 + p.1 * Complex.I))

/-- The three coordinates of a point of space. -/
def tripleEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, x 1, x 2)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun p => !₂[p.1, p.2.1, p.2.2]
      left_inv := fun x => by ext k; fin_cases k <;> rfl
      right_inv := fun p => rfl }

/-- The coordinates of a point of space. -/
theorem tripleEquiv_apply (x : EuclideanSpace ℝ (Fin 3)) : tripleEquiv x = (x 0, x 1, x 2) := rfl

/-- The coordinates preserve orientation. -/
theorem preservesAt_spherePoint (x : EuclideanSpace ℝ (Fin 3)) :
    TorusModel.spaceOrientation.PreservesAt (Manifold.sphereOrientation 3)
      (spherePoint ∘ tripleEquiv) x := by
  let κ : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun x =>
    (x 1, Complex.exp (x 2 + x 0 * Complex.I))
  have hP (j : Fin 3) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt κ _ x := (hP 1).prodMk (((Complex.ofRealCLM.hasFDerivAt.comp x (hP 2)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp x (hP 0)).mul_const Complex.I)).cexp)
  have h2 : TorusModel.spaceOrientation.PreservesAt solidOrientation κ x := by
    refine preservesAt_of_det_pos h1 ?_
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, realComplexBasis_repr_zero, realComplexBasis_repr_one,
      realComplexBasis_repr_two]
    have hw := Complex.normSq_pos.2 (Complex.exp_ne_zero (x 2 + x 0 * Complex.I))
    rw [Complex.normSq_apply] at hw
    simp
    nlinarith
  obtain ⟨h3, h4⟩ := isSolidChart_unitPoint (κ x).1 (κ x).2 trivial
  exact Manifold.Orientation.PreservesAt.comp (f := κ) h4 h2 (h3.mdifferentiableAt (by simp))
    h1.differentiableAt.mdifferentiableAt

/-- The coordinates are smooth. -/
theorem contMDiff_spherePoint : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ spherePoint := fun p => by
  let κ : ℝ × ℝ × ℝ → ℝ × ℂ := fun p => (p.2.1, Complex.exp (p.2.2 + p.1 * Complex.I))
  have h1 : ContDiff ℝ ∞ κ := (contDiff_fst.comp contDiff_snd).prodMk (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)))
  exact ContMDiffAt.comp (f := κ) p (isSolidChart_unitPoint (κ p).1 (κ p).2 trivial).1
    h1.contMDiff.contMDiffAt

/-- The coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_spherePoint :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ spherePoint := fun p => by
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (spherePoint ∘ tripleEquiv) (tripleEquiv.symm p) :=
    (preservesAt_spherePoint _).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (.of_forall fun x => contMDiff_spherePoint.contMDiffAt.comp x
        tripleEquiv.contDiff.contMDiff.contMDiffAt)
  have h2 := IsLocalDiffeomorphAt.comp _ _
    (tripleEquiv.symm.toDiffeomorph.isLocalDiffeomorph p) h1
  have h3 : (spherePoint ∘ tripleEquiv) ∘ tripleEquiv.symm = spherePoint :=
    funext fun p => congrArg spherePoint (tripleEquiv.apply_symm_apply p)
  exact h3 ▸ h2

/-- The frame of the coordinates is positive. -/
theorem frameSign_spherePoint (h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (p : ℝ × ℝ × ℝ) : Manifold.frameSign ((Manifold.sphereOrientation 3).toFun (spherePoint p))
      (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) spherePoint p
        (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] (Fin.cast h i))) = 1 := by
  obtain ⟨x, rfl⟩ := tripleEquiv.surjective p
  refine (congrArg (Manifold.frameSign _) (funext fun i => ?_)).trans
    (TorusModel.frameSign_of_preservesAt (preservesAt_spherePoint x))
  rw [mfderiv_comp x (contMDiff_spherePoint.mdifferentiableAt (by simp))
    tripleEquiv.differentiableAt.mdifferentiableAt]
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) spherePoint (tripleEquiv x)) ?_
  rw [mfderiv_eq_fderiv, tripleEquiv.fderiv]
  generalize Fin.cast h i = k
  show _ = tripleEquiv (EuclideanSpace.single k 1)
  fin_cases k <;> simp [tripleEquiv_apply]

/-- Angles and heights of equal points. -/
theorem spherePoint_eq_iff {p p' : ℝ × ℝ × ℝ} : spherePoint p = spherePoint p' ↔
    ∃ k l : ℤ, p' = p + (k * (2 * Real.pi), l * (2 * Real.pi), 0) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := unitPoint_fst_injective h
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 h1.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2.symm
    have h3 := congrArg Complex.re hk
    have h4 := congrArg Complex.im hk
    simp at h3 h4
    exact ⟨k, l, Prod.ext h4 (Prod.ext hl (by simpa using h3))⟩
  · rintro ⟨k, l, rfl⟩
    have h1 : Circle.exp (p.2.1 + l * (2 * Real.pi)) = Circle.exp p.2.1 :=
      Circle.exp_eq_exp.2 ⟨l, rfl⟩
    have h2 : Complex.exp ((p.2.2 + 0 : ℝ) + (p.1 + k * (2 * Real.pi) : ℝ) * Complex.I) =
        Complex.exp (p.2.2 + p.1 * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
    exact congrArg unitPoint (Prod.ext (congrArg (fun z : Circle => (z : ℂ)) h1.symm) h2.symm)

/-- The complex coordinates of a point. -/
theorem complexCoords_spherePoint (p : ℝ × ℝ × ℝ) : ∃ c : ℝ, 0 < c ∧
    complexCoords (spherePoint p) =
      ((c : ℂ) * Circle.exp p.2.1, (c * Real.exp p.2.2 : ℝ) * (Circle.exp p.1 : ℂ)) := by
  have h0 : ((Circle.exp p.2.1 : ℂ), Complex.exp (p.2.2 + p.1 * Complex.I)) ≠ 0 := fun h =>
    Complex.exp_ne_zero _ (congrArg Prod.snd h)
  refine ⟨_, inv_norm_pos h0, (complexCoords_unitPoint h0).trans (Prod.ext ?_ ?_)⟩
  · exact Complex.real_smul
  · rw [Complex.exp_add, Circle.coe_exp]
    simp [mul_assoc]

/-- The point is off the first great circle. -/
theorem complexCoords_spherePoint_snd_ne_zero (p : ℝ × ℝ × ℝ) :
    (complexCoords (spherePoint p)).2 ≠ 0 := by
  obtain ⟨c, hc, h⟩ := complexCoords_spherePoint p
  rw [h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hc (Real.exp_pos _)).ne')
    (Circle.coe_ne_zero _)

/-- The points off the two great circles have coordinates. -/
theorem exists_spherePoint_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h1 : (complexCoords x).1 ≠ 0) (h2 : (complexCoords x).2 ≠ 0) : ∃ p, spherePoint p = x := by
  rw [← unitPoint_complexCoords x]
  generalize complexCoords (x : EuclideanSpace ℝ (Fin 4)) = z at h1 h2
  have h3 : 0 < ‖z.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h1)
  have h4 : ‖z.1‖⁻¹ • z.2 ≠ 0 := smul_ne_zero h3.ne' h2
  rw [← unitPoint_smul h3]
  set w := Complex.log (‖z.1‖⁻¹ • z.2)
  refine ⟨(w.im, Complex.arg z.1, w.re), congrArg unitPoint (Prod.ext ?_ ?_)⟩
  · exact coe_phase_eq_smul h1
  · show Complex.exp (w.re + w.im * Complex.I) = ‖z.1‖⁻¹ • z.2
    rw [Complex.re_add_im, Complex.exp_log h4]

end FurtherProofs.SplitCircles
