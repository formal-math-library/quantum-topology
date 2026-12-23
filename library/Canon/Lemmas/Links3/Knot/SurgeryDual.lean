/-
Orientations of the tubes of two knots with the same complement.
-/
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Manifold3.OrientedSurgery

/-!
# Tubes of dual knots and orientations

An orientation-preserving diffeomorphism between the complements of two knots, which matches the
coordinates of their tubes up to a shear, makes the second tube preserve orientation when the first
one does.
-/

open scoped Manifold ContDiff

namespace Published3.SurgeryDual

/-- The map `(t, z) ↦ (t + n y, exp z)` of `ℝ × ℂ`, with `z = x + i y`. -/
noncomputable def shearExp (n : ℤ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1 + n * p.2.im, Complex.exp p.2)

/-- The map `shearExp n` is smooth. -/
theorem contDiff_shearExp (n : ℤ) : ContDiff ℝ ∞ (shearExp n) :=
  (contDiff_fst.add (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd))).prodMk
    contDiff_snd.cexp

/-- The derivative of the map `shearExp n` at the origin. -/
noncomputable def shearExpDeriv (n : ℤ) : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ + (n : ℝ) • (Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The map `shearExp n` has this derivative. -/
theorem hasFDerivAt_shearExp (n : ℤ) : HasFDerivAt (shearExp n) (shearExpDeriv n) 0 := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => p.1 + n * p.2.im) (ContinuousLinearMap.fst ℝ ℝ ℂ +
      (n : ℝ) • (Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℂ)) 0 :=
    hasFDerivAt_fst.add ((Complex.imCLM.hasFDerivAt.comp (0 : ℝ × ℂ) hasFDerivAt_snd).const_mul _)
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => Complex.exp p.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) 0 := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℂ))).cexp
  exact h1.prodMk h2

/-- The map `shearExp n` preserves the standard orientation at the origin. -/
theorem preservesAt_shearExp (n : ℤ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (shearExp n) 0 := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [(hasFDerivAt_shearExp n).fderiv]
  change 0 < LinearMap.det (shearExpDeriv n : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
  rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, shearExpDeriv]

variable {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y']
  [T2Space Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']

/-- Let an orientation-preserving diffeomorphism of the complements of two knots carry the point `T
(t + n θ, exp (u + i θ))` of the tube `T` of the first to the point `T' (t, exp (u + i θ))` of the
tube `T'` of the second. If `T` preserves orientation, so does `T'`. -/
theorem preservesOrientation_of_diffeomorph {oY : Manifold.Orientation (𝓡 3) Y}
    {oY' : Manifold.Orientation (𝓡 3) Y'} {n : ℤ} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {K' : Knot.Link (𝓡 3) Y' 1} {T' : Knot.Tube K'} (D : K.complement ≃ₘ⟮𝓡 3, 𝓡 3⟯ K'.complement)
    (hD : (oY.restrictOpens K.complement).Preserves (oY'.restrictOpens K'.complement) D)
    (h : ∀ (x : K.complement) (t u θ : ℝ),
      (x : Y) = T 0 (t + n * θ, Complex.exp (u + θ * Complex.I)) →
        (D x : Y') = T' 0 (t, Complex.exp (u + θ * Complex.I)))
    (hT : T.PreservesOrientation oY) : T'.PreservesOrientation oY' := by
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hc (n : ℤ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (shearExp n) :=
    (contDiff_shearExp n).contMDiff
  have hd (n : ℤ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (shearExp n) 0 :=
    (hc n).mdifferentiableAt (by simp)
  let g (p : ℝ × ℂ) : K.complement :=
    ⟨T 0 (shearExp n p), T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g 0 :=
    (Manifold.contMDiff_opens_iff.2 ((T.contMDiff_self 0).comp (hc n))).mdifferentiableAt
      (by simp)
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (oY.restrictOpens K.complement) g 0 := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (oY.restrictOpens_preserves _ (g 0)) ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hg
    exact (hT 0 _).comp (preservesAt_shearExp n)
      ((T.contMDiff_self 0).mdifferentiableAt (by simp)) (hd n)
  have h2 : T' 0 ∘ shearExp 0 = fun p => (D (g p) : Y') := funext fun p => by
    have h3 := h (g p) p.1 p.2.re p.2.im (by simp [g, shearExp, Complex.re_add_im])
    simp [h3, shearExp, Complex.re_add_im]
  have h3 := (hD (g 0)).comp h1 (D.mdifferentiable (by simp) _) hg
  have h4 := Manifold.Orientation.PreservesAt.comp (f := D ∘ g)
    (oY'.restrictOpens_preserves _ (D (g 0))) h3
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((D.mdifferentiable (by simp) _).comp 0 hg)
  have h5 := Manifold.Orientation.PreservesAt.of_comp_right (ψ := T' 0) (preservesAt_shearExp 0)
    (by rw [h2]; exact h4) ((T'.contMDiff_self 0).mdifferentiableAt (by simp)) (hd 0)
  exact T'.preserves_of_preservesAt 0 h5

end Published3.SurgeryDual
