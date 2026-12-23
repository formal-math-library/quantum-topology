/-
A knot in Euclidean 3-space that bounds a smoothly embedded disc is unknotted.
-/
import Canon.Knot.Ambient
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Knots that bound an embedded disc

Let a component of a link in `ℝ³` be the boundary circle `t ↦ d (e^{it})` of a disc
`d : ℂ → ℝ³` which is smooth and, on the closed unit disc, injective with injective
differential.  The concentric circles `t ↦ d (s e^{it})`, `0 < s ≤ 1`, shrink the component
towards the centre of the disc; blown up about the centre by the factor `1 / s`, they converge
for `s → 0` to the ellipse `t ↦ d 0 + d'(0) e^{it}`, and by the lemma of Hadamard the blown-up
circles form a smooth family up to `s = 0`.  This is an isotopy from the component to an
ellipse, and an ellipse is the image of the standard unknot under an affine bijection.

* `Knot.SpanningDisc.circles`: the blown-up concentric circles of a disc.
* `Knot.SpanningDisc.coarseEquivalent_range_unknot`: a homeomorphism of `ℝ³` maps the image of
  the component onto the image of the standard unknot.

If other components of the link do not meet the disc, they cannot be blown up with it.  The
component is then shrunk along the disc to a small circle and made an ellipse inside a small ball
about the centre of the disc that the other components do not meet; a linear automorphism of
positive determinant and a translation carry the ellipse to the unit circle of the plane.

* `Knot.SpanningDisc.scaledCircle`: the circles of a disc, blown up by an arbitrary factor.
* `Knot.SpanningDisc.exists_isotopic_flat`: the link is isotopic to a link whose component in
  question is the unit circle of the plane of the first two coordinates, the other components
  missing the flat unit disc.
-/

open scoped ContDiff Manifold

namespace Knot

namespace SpanningDisc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {d : ℂ → F}

/-- The concentric circles of a disc `d : ℂ → F`, blown up about its centre: for `s ≠ 0` the
curve `t ↦ d 0 + (d (s e^{it}) - d 0) / s`, and for `s = 0` its limit, the ellipse
`t ↦ d 0 + d'(0) e^{it}`. -/
noncomputable def circles (d : ℂ → F) (s t : ℝ) : F :=
  d 0 + Hadamard.meanFDeriv (fun w => d w - d 0) (s • Complex.exp (t * Complex.I))
    (Complex.exp (t * Complex.I))

/-- For `s ≠ 0` the blown-up circle is `t ↦ d 0 + (d (s e^{it}) - d 0) / s`. -/
theorem circles_of_ne (hd : ContDiff ℝ ∞ d) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    circles d s t = d 0 + s⁻¹ • (d (s • Complex.exp (t * Complex.I)) - d 0) := by
  unfold circles
  rw [Hadamard.meanFDeriv_smul_apply (hd.sub contDiff_const) (by simp) hs]

/-- For `s = 0` the blown-up circle is the ellipse `t ↦ d 0 + d'(0) e^{it}`. -/
theorem circles_zero (d : ℂ → F) (t : ℝ) :
    circles d 0 t = d 0 + fderiv ℝ d 0 (Complex.exp (t * Complex.I)) := by
  unfold circles
  rw [zero_smul, Hadamard.meanFDeriv_zero, fderiv_sub_const]

/-- The circle with `s = 1` is the boundary circle of the disc. -/
theorem circles_one (hd : ContDiff ℝ ∞ d) (t : ℝ) :
    circles d 1 t = d (Complex.exp (t * Complex.I)) := by
  rw [circles_of_ne hd one_ne_zero]
  simp

/-- The blown-up circles of a smooth disc depend smoothly on the radius and the angle jointly. -/
theorem contDiff_circles (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => circles d p.1 p.2 := by
  have hexp : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (p.2 * Complex.I) :=
    Tube.contDiff_cexp_mul_I.comp contDiff_snd
  have hm := Hadamard.contDiff_meanFDeriv (f := fun w => d w - d 0) (hd.sub contDiff_const)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      Hadamard.meanFDeriv (fun w => d w - d 0) (p.1 • Complex.exp (p.2 * Complex.I))
        (Complex.exp (p.2 * Complex.I)) :=
    (hm.comp (contDiff_fst.smul hexp)).clm_apply hexp
  unfold circles
  exact contDiff_const.add h3

omit [CompleteSpace F] in
/-- The blown-up circles are closed curves of period `2π`. -/
theorem periodic_circles (d : ℂ → F) (s : ℝ) : Function.Periodic (circles d s) (2 * Real.pi) := by
  intro t
  unfold circles
  have h : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [h]

/-- Two angles with the same point on the unit circle differ by a multiple of `2π`. -/
theorem exists_int_of_exp_eq {t t' : ℝ}
    (h : Complex.exp (t * Complex.I) = Complex.exp (t' * Complex.I)) :
    ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have h1 : ((t : ℂ) - t' - k * (2 * Real.pi)) * Complex.I = 0 := by
    rw [sub_mul, sub_mul, hk]
    ring
  have h2 : ((t - t' - k * (2 * Real.pi) : ℝ) : ℂ) = 0 := by
    push_cast
    exact (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
  have h3 := Complex.ofReal_eq_zero.1 h2
  linarith

/-- The blown-up circles of an embedded disc are simple closed curves. -/
theorem circles_injective (hd : ContDiff ℝ ∞ d) (hinj : Set.InjOn d (Metric.closedBall 0 1))
    (h0 : Function.Injective (fderiv ℝ d 0)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : circles d s t = circles d s t') : ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [circles_zero, circles_zero] at h
    exact exists_int_of_exp_eq (h0 (add_left_cancel h))
  · rw [circles_of_ne hd hs0, circles_of_ne hd hs0] at h
    have h1 : d (s • Complex.exp (t * Complex.I)) = d (s • Complex.exp (t' * Complex.I)) := by
      have h2 := smul_right_injective F (inv_ne_zero hs0) (add_left_cancel h)
      exact sub_left_injective h2
    have hmem : ∀ u : ℝ, s • Complex.exp (u * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro u
      rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hs.1]
      exact hs.2
    exact exists_int_of_exp_eq (smul_right_injective ℂ hs0 (hinj (hmem t) (hmem t') h1))

/-- The blown-up circles of an immersed disc have nowhere vanishing velocity. -/
theorem deriv_circles_ne_zero (hd : ContDiff ℝ ∞ d)
    (himm : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ d w)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : deriv (circles d s) t ≠ 0 := by
  have hne : Complex.exp (t * Complex.I) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  rcases eq_or_ne s 0 with rfl | hs0
  · have hfun : circles d 0 = fun u : ℝ => d 0 + fderiv ℝ d 0 (Complex.exp (u * Complex.I)) :=
      funext (circles_zero d)
    have h1 : HasDerivAt (fun u : ℝ => d 0 + fderiv ℝ d 0 (Complex.exp (u * Complex.I)))
        (fderiv ℝ d 0 (Complex.exp (t * Complex.I) * Complex.I)) t :=
      ((fderiv ℝ d 0).hasFDerivAt.comp_hasDerivAt t (Tube.hasDerivAt_cexp_mul_I t)).const_add
        (d 0)
    rw [hfun, h1.deriv]
    intro h
    exact hne (himm 0 (by simp) (h.trans (map_zero _).symm))
  · have hfun : circles d s =
        fun u : ℝ => d 0 + s⁻¹ • (d (s • Complex.exp (u * Complex.I)) - d 0) :=
      funext (circles_of_ne hd hs0)
    have h0 : HasDerivAt (fun u : ℝ => s • Complex.exp (u * Complex.I))
        (s • (Complex.exp (t * Complex.I) * Complex.I)) t :=
      (Tube.hasDerivAt_cexp_mul_I t).const_smul s
    have hdd : HasFDerivAt d (fderiv ℝ d (s • Complex.exp (t * Complex.I)))
        (s • Complex.exp (t * Complex.I)) := (hd.differentiable (by simp) _).hasFDerivAt
    have h1 : HasDerivAt (fun u : ℝ => d 0 + s⁻¹ • (d (s • Complex.exp (u * Complex.I)) - d 0))
        (s⁻¹ • fderiv ℝ d (s • Complex.exp (t * Complex.I))
          (s • (Complex.exp (t * Complex.I) * Complex.I))) t :=
      (((hdd.comp_hasDerivAt t h0).sub_const (d 0)).const_smul s⁻¹).const_add (d 0)
    rw [hfun, h1.deriv, map_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    intro h
    have hmem : s • Complex.exp (t * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hs.1]
      exact hs.2
    exact hne (himm _ hmem (h.trans (map_zero _).symm))

/-- An injective real linear map `J` from `ℂ` to `ℝ³` extends to a linear automorphism of `ℝ³`:
one that maps the first two basis vectors to `J 1` and `J i`. -/
theorem exists_linearEquiv_single (J : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hJ : Function.Injective J) :
    ∃ B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      B (EuclideanSpace.single 0 1) = J 1 ∧ B (EuclideanSpace.single 1 1) = J Complex.I := by
  have hv : LinearIndependent ℝ ![J 1, J Complex.I] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : J ((a : ℂ) + b * Complex.I) = 0 := by
      have h2 : ((a : ℂ) + b * Complex.I) = a • (1 : ℂ) + b • Complex.I := by
        simp [Complex.real_smul]
      rw [h2, map_add, map_smul, map_smul]
      exact hab
    have h3 : ((a : ℂ) + b * Complex.I) = 0 := hJ (h1.trans (map_zero J).symm)
    have hre := congrArg Complex.re h3
    have him := congrArg Complex.im h3
    simp at hre him
    exact ⟨hre, him⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by rw [hdim]; norm_num)
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hx (by rw [hdim]; simp)
  let B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv b (Equiv.refl _)
  have hB0 : B (EuclideanSpace.single 0 1) = J 1 := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv_apply (b' := b) 0 (Equiv.refl _)
    simpa [b, B, Fin.snoc] using h
  have hB1 : B (EuclideanSpace.single 1 1) = J Complex.I := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv_apply (b' := b) 1 (Equiv.refl _)
    simpa [b, B, Fin.snoc] using h
  exact ⟨B, hB0, hB1⟩

/-- An injective real linear map from `ℂ` to `ℝ³` extends to an affine homeomorphism of `ℝ³`:
there is a homeomorphism of `ℝ³` that maps the point `(cos t, sin t, 0)` of the unit circle of
the plane to `c + J e^{it}`. -/
theorem exists_homeomorph_unknotCurve (c : EuclideanSpace ℝ (Fin 3))
    (J : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hJ : Function.Injective J) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ∀ t : ℝ, A (unknotCurve t) = c + J (Complex.exp (t * Complex.I)) := by
  obtain ⟨B, hB0, hB1⟩ := exists_linearEquiv_single J hJ
  refine ⟨B.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft c), fun t => ?_⟩
  have hu : unknotCurve t = Real.cos t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.sin t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [unknotCurve]
  have he : Complex.exp (t * Complex.I) = Real.cos t • (1 : ℂ) + Real.sin t • Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Complex.real_smul]
  show c + B (unknotCurve t) = _
  rw [hu, he, map_add, map_smul, map_smul, hB0, hB1, map_add, map_smul, map_smul]

/-- **A knot that bounds an embedded disc is unknotted.**  If a component of a link in `ℝ³` is
the boundary circle `t ↦ d (e^{it})` of a disc `d : ℂ → ℝ³` that is smooth and, on the closed
unit disc, injective with injective differential, then a homeomorphism of `ℝ³` maps the image of
the component onto the standard unknot.  The concentric circles of the disc, blown up about its
centre, are an isotopy from the component to an ellipse. -/
theorem coarseEquivalent_range_unknot {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (hinj : Set.InjOn d (Metric.closedBall 0 1))
    (himm : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ d w))
    (hL : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = L k t) :
    CoarseEquivalent (Set.range (L k)) unknot.carrier := by
  have h0 : Function.Injective (fderiv ℝ d 0) := himm 0 (by simp)
  have hI : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 - u ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcurve : ContDiff ℝ ∞ (circles d 0) := by
    have h : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t) := contDiff_const.prodMk contDiff_id
    have h2 := (contDiff_circles hd).comp h
    exact h2
  let E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ => circles d 0) (fun _ => hcurve) (fun _ => periodic_circles d 0)
      (fun _ t => deriv_circles_ne_zero hd himm ⟨le_rfl, zero_le_one⟩ t)
      (fun i j _ _ h => ⟨Subsingleton.elim i j,
        circles_injective hd hinj h0 ⟨le_rfl, zero_le_one⟩ h⟩)
  have hiso : (L.component k).IsotopicB E := by
    refine Link.isotopic_of_curveFamily _ _ (fun u _ t => circles d (1 - u) t) (fun _ => ?_)
      (fun u _ _ => periodic_circles d _)
      (fun u hu _ t => deriv_circles_ne_zero hd himm (hI u hu) t)
      (fun u hu i j _ _ h => ⟨Subsingleton.elim i j,
        circles_injective hd hinj h0 (hI u hu) h⟩) (fun i t => ?_) (fun i t => ?_)
    · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1, p.2) :=
        (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
      have h2 := (contDiff_circles hd).comp h
      exact h2
    · rw [sub_zero, circles_one hd, hL, Link.component_apply]
    · rw [sub_self]
      rfl
  obtain ⟨φ, hφ⟩ := hiso.coarseEquivalent_carrier
  obtain ⟨A, hA⟩ := exists_homeomorph_unknotCurve (d 0) (fderiv ℝ d 0) h0
  have hE : E.carrier = Set.range (circles d 0) := by
    ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hAu : A '' unknot.carrier = Set.range (circles d 0) := by
    rw [carrier_unknot_eq_range, ← Set.range_comp]
    refine congrArg Set.range (funext fun t => ?_)
    rw [Function.comp_apply, hA, circles_zero]
  refine ⟨φ.trans A.symm, ?_⟩
  rw [Link.carrier_component] at hφ
  have h1 : (φ.trans A.symm) '' Set.range (L k) = A.symm '' (φ '' Set.range (L k)) := by
    rw [Set.image_image]
    rfl
  rw [h1, hφ, hE, ← hAu, Set.image_image]
  simp

/-- The blown-up circles of a smooth disc stay within a bounded distance of its centre. -/
theorem exists_norm_circles_sub_le (hd : ContDiff ℝ ∞ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ‖circles d s t - d 0‖ ≤ C := by
  have hcont : Continuous fun p : ℝ × ℝ => ‖circles d p.1 p.2 - d 0‖ :=
    ((contDiff_circles hd).continuous.sub continuous_const).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs t => ?_⟩
  obtain ⟨t', ht', htt'⟩ := (periodic_circles d s).exists_mem_Ico₀ Real.two_pi_pos t
  rw [htt']
  have h := hC (s, t') ⟨hs, ⟨ht'.1, ht'.2.le⟩⟩
  rw [Real.norm_eq_abs, abs_norm] at h
  exact h.trans (le_max_left _ _)

/-- The circle of radius `σ` of a disc `d`, blown up about the centre of the disc by the factor
`ρ / σ`: the curve `t ↦ d 0 + ρ (c_σ(t) - d 0)`, where `c_σ` is the blown-up circle
`Knot.SpanningDisc.circles d σ`.  For `ρ = σ ≠ 0` it is the circle `t ↦ d (σ e^{it})` itself, and
for `σ = 0` it is the ellipse `t ↦ d 0 + ρ d'(0) e^{it}`. -/
noncomputable def scaledCircle (d : ℂ → F) (ρ σ t : ℝ) : F := d 0 + ρ • (circles d σ t - d 0)

/-- The scaled circles depend smoothly on the parameters and the angle. -/
theorem contDiff_scaledCircle (hd : ContDiff ℝ ∞ d) {ρ σ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => scaledCircle d (ρ p.1) (σ p.1) p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    (hσ.comp contDiff_fst).prodMk contDiff_snd
  have h2 := (contDiff_circles hd).comp h
  have h3 := (contDiff_const (𝕜 := ℝ) (n := ∞) (c := d 0)).add
    ((hρ.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).smul
      (h2.sub (contDiff_const (c := d 0))))
  exact h3

/-- For `ρ = σ ≠ 0` the scaled circle is the circle of radius `σ` of the disc. -/
theorem scaledCircle_self (hd : ContDiff ℝ ∞ d) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    scaledCircle d σ σ t = d (σ • Complex.exp (t * Complex.I)) := by
  unfold scaledCircle
  rw [circles_of_ne hd hσ, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hσ, one_smul,
    add_sub_cancel]

/-- For `σ = 0` the scaled circle is the ellipse `t ↦ d 0 + ρ d'(0) e^{it}`. -/
theorem scaledCircle_zero (d : ℂ → F) (ρ t : ℝ) :
    scaledCircle d ρ 0 t = d 0 + ρ • fderiv ℝ d 0 (Complex.exp (t * Complex.I)) := by
  unfold scaledCircle
  rw [circles_zero, add_sub_cancel_left]

omit [CompleteSpace F] in
/-- The scaled circles are closed curves of period `2π`. -/
theorem periodic_scaledCircle (d : ℂ → F) (ρ σ : ℝ) :
    Function.Periodic (scaledCircle d ρ σ) (2 * Real.pi) := by
  intro t
  unfold scaledCircle
  rw [periodic_circles d σ t]

/-- The scaled circles of an embedded disc are simple closed curves. -/
theorem scaledCircle_injective (hd : ContDiff ℝ ∞ d) (hinj : Set.InjOn d (Metric.closedBall 0 1))
    (h0 : Function.Injective (fderiv ℝ d 0)) {ρ σ : ℝ} (hρ : ρ ≠ 0)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) {t t' : ℝ} (h : scaledCircle d ρ σ t = scaledCircle d ρ σ t') :
    ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  apply circles_injective hd hinj h0 hσ
  exact sub_left_injective (smul_right_injective F hρ (add_left_cancel h))

/-- The scaled circles of an immersed disc have nowhere vanishing velocity. -/
theorem deriv_scaledCircle_ne_zero (hd : ContDiff ℝ ∞ d)
    (himm : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ d w)) {ρ σ : ℝ}
    (hρ : ρ ≠ 0) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : deriv (scaledCircle d ρ σ) t ≠ 0 := by
  have hc : DifferentiableAt ℝ (circles d σ) t := by
    have h : ContDiff ℝ ∞ fun t : ℝ => (σ, t) := contDiff_const.prodMk contDiff_id
    have h2 := (contDiff_circles hd).comp h
    exact h2.differentiable (by simp) t
  have h1 : HasDerivAt (fun t => d 0 + ρ • (circles d σ t - d 0))
      (ρ • deriv (circles d σ) t) t :=
    ((hc.hasDerivAt.sub_const (d 0)).const_smul ρ).const_add (d 0)
  have h2 : deriv (scaledCircle d ρ σ) t = ρ • deriv (circles d σ) t := h1.deriv
  rw [h2]
  exact smul_ne_zero hρ (deriv_circles_ne_zero hd himm hσ t)

omit [CompleteSpace F] in
/-- The scaled circle with factor `ρ` stays within `|ρ| C` of the centre of the disc, if the
blown-up circles stay within `C`. -/
theorem norm_scaledCircle_sub_le {C : ℝ}
    (hC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ‖circles d s t - d 0‖ ≤ C) (ρ : ℝ) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : ‖scaledCircle d ρ σ t - d 0‖ ≤ |ρ| * C := by
  unfold scaledCircle
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC σ hσ t) (abs_nonneg _)

/-- **Moving a component along a disc that it bounds.**  Let the component `k` of a link be a
scaled circle of an embedded disc `d` that the other components do not meet, and let the two
parameters `(ρ, σ)` of the scaled circle move smoothly in such a way that the scaled circle
either stays a circle of the disc (`ρ = σ`) or stays in a ball about the centre of the disc that
the other components do not meet.  Then the link is isotopic to the link in which the component
`k` is the scaled circle at the end of the move and the other components are unchanged. -/
theorem exists_isotopic_scaledCircle {n : ℕ} (L : Link 𝓘(ℝ, F) F n) (k : Fin n)
    (hd : ContDiff ℝ ∞ d) (hinj : Set.InjOn d (Metric.closedBall 0 1))
    (himm : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ d w))
    (hmiss : ∀ j, j ≠ k → ∀ t, L j t ∉ d '' Metric.closedBall 0 1) {C r : ℝ}
    (hC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ‖circles d s t - d 0‖ ≤ C)
    (hr : ∀ j, j ≠ k → ∀ t, r ≤ dist (L j t) (d 0)) {ρ σ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hσ : ContDiff ℝ ∞ σ) (hρ0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ρ u ≠ 0)
    (hσ01 : ∀ u ∈ Set.Icc (0 : ℝ) 1, σ u ∈ Set.Icc (0 : ℝ) 1)
    (hor : ∀ u ∈ Set.Icc (0 : ℝ) 1, ρ u = σ u ∨ |ρ u| * C < r)
    (hL : ∀ t, L k t = scaledCircle d (ρ 0) (σ 0) t) :
    ∃ L' : Link 𝓘(ℝ, F) F n, L.IsotopicB L' ∧ (∀ t, L' k t = scaledCircle d (ρ 1) (σ 1) t) ∧
      ∀ j, j ≠ k → ∀ t, L' j t = L j t := by
  have h0 : Function.Injective (fderiv ℝ d 0) := himm 0 (by simp)
  let Γ : ℝ → Fin n → ℝ → F := fun u i t =>
    if i = k then scaledCircle d (ρ u) (σ u) t else L i t
  have hΓk : ∀ u t, Γ u k t = scaledCircle d (ρ u) (σ u) t := fun u t => if_pos rfl
  have hΓj : ∀ u j, j ≠ k → ∀ t, Γ u j t = L j t := fun u j hj t => if_neg hj
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := by
    intro i
    by_cases hik : i = k
    · subst hik
      simp only [hΓk]
      exact contDiff_scaledCircle hd hρ hσ
    · simp only [hΓj _ i hik]
      exact (L.contDiff i).comp contDiff_snd
  have hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi) := by
    intro u _ i t
    by_cases hik : i = k
    · subst hik
      rw [hΓk, hΓk, periodic_scaledCircle d _ _ t]
    · rw [hΓj u i hik, hΓj u i hik, L.periodic i t]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := by
    intro u hu i t
    by_cases hik : i = k
    · subst hik
      have hfun : Γ u i = scaledCircle d (ρ u) (σ u) := funext (hΓk u)
      rw [hfun]
      exact deriv_scaledCircle_ne_zero hd himm (hρ0 u hu) (hσ01 u hu) t
    · have hfun : Γ u i = L i := funext (hΓj u i hik)
      rw [hfun]
      exact L.deriv_ne_zero i t
  -- a scaled circle of the family does not meet the other components
  have hoff : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j, j ≠ k → ∀ s t,
      scaledCircle d (ρ u) (σ u) s ≠ L j t := by
    intro u hu j hj s t h
    rcases hor u hu with hρσ | hlt
    · have hσ0 : σ u ≠ 0 := hρσ ▸ hρ0 u hu
      rw [hρσ, scaledCircle_self hd hσ0] at h
      refine hmiss j hj t ⟨_, ?_, h⟩
      rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (hσ01 u hu).1]
      exact (hσ01 u hu).2
    · have h1 := norm_scaledCircle_sub_le hC (ρ u) (hσ01 u hu) s
      rw [h, ← dist_eq_norm] at h1
      linarith [hr j hj t]
  have hinjΓ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ z : ℤ, s - t = z * (2 * Real.pi) := by
    intro u hu i j s t h
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik
      subst hjk
      rw [hΓk, hΓk] at h
      exact ⟨rfl, scaledCircle_injective hd hinj h0 (hρ0 u hu) (hσ01 u hu) h⟩
    · subst hik
      rw [hΓk, hΓj u j hjk] at h
      exact absurd h (hoff u hu j hjk s t)
    · subst hjk
      rw [hΓj u i hik, hΓk] at h
      exact absurd h.symm (hoff u hu i hik t s)
    · rw [hΓj u i hik, hΓj u j hjk] at h
      exact L.injective h
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcurve : ∀ i, ContDiff ℝ ∞ (Γ 1 i) := by
    intro i
    have h : ContDiff ℝ ∞ fun t : ℝ => ((1 : ℝ), t) := contDiff_const.prodMk contDiff_id
    exact (hΓ i).comp h
  refine ⟨Link.ofContDiff (Γ 1) hcurve (hper 1 hone) (hderiv 1 hone) (hinjΓ 1 hone), ?_,
    fun t => hΓk 1 t, fun j hj t => hΓj 1 j hj t⟩
  refine Link.isotopic_of_curveFamily _ _ Γ hΓ hper hderiv hinjΓ (fun i t => ?_) (fun i t => rfl)
  by_cases hik : i = k
  · subst hik
    rw [hΓk, hL]
  · rw [hΓj 0 i hik]

/-- An injective real linear map `J` from `ℂ` to `ℝ³` is undone by a linear automorphism of
`ℝ³` of positive determinant: it carries `J w` to the point `(re w, im w, 0)` of the plane of the
first two coordinates. -/
theorem exists_equiv_det_pos (J : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hJ : Function.Injective J) :
    ∃ B : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det ∧
        ∀ w : ℂ, B (J w) = !₂[w.re, w.im, 0] := by
  obtain ⟨B₀, hB0, hB1⟩ := exists_linearEquiv_single J hJ
  have hflat : ∀ w : ℂ, B₀.symm (J w) = !₂[w.re, w.im, 0] := by
    intro w
    rw [LinearEquiv.symm_apply_eq]
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    have hv : (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) =
        w.re • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          w.im • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, map_smul, map_smul, hB0, hB1, ← map_smul, ← map_smul, ← map_add, ← hw]
  let B₁ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    B₀.symm.toContinuousLinearEquiv
  have hB₁ : ∀ x, B₁ x = B₀.symm x := fun x => rfl
  have hdet : LinearMap.det (B₀.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      ≠ 0 := (LinearEquiv.isUnit_det' B₀.symm).ne_zero
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · -- the reflection in the plane of the first two coordinates
    let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection
    let S : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := R.toContinuousLinearEquiv
    have hR : LinearMap.det R.toLinearMap = -1 := by
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (by simp), pow_one]
    refine ⟨B₁.trans S, ?_, fun w => ?_⟩
    · have hcomp : ((B₁.trans S : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det =
          LinearMap.det (R.toLinearMap ∘ₗ
            (B₀.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) := rfl
      rw [hcomp, LinearMap.det_comp, hR]
      linarith
    · show R (B₁ (J w)) = _
      rw [hB₁, hflat]
      show (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection _ = _
      rw [InnerProductGeometry.reflection_orthogonal_single_two]
      simp
  · exact ⟨B₁, hpos, fun w => (hB₁ _).trans (hflat w)⟩

/-- **Standard position of a component that bounds a disc.**  Let the component `k` of a link
in `ℝ³` be the boundary circle `t ↦ d (e^{it})` of a disc `d : ℂ → ℝ³` that is smooth and, on the
closed unit disc, injective with injective differential, and let the other components not meet
the disc.  Then the link is isotopic to a link whose component `k` is the unit circle
`t ↦ (cos t, sin t, 0)` of the plane of the first two coordinates, and whose other components do
not meet the flat unit disc that this circle bounds.

The component is first shrunk along the disc to a small circle about the centre of the disc,
then made an ellipse inside a small ball that the other components do not meet; a linear
automorphism of positive determinant and a translation carry the ellipse to the unit circle. -/
theorem exists_isotopic_flat {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (hinj : Set.InjOn d (Metric.closedBall 0 1))
    (himm : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ d w))
    (hL : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = L k t)
    (hmiss : ∀ j, j ≠ k → ∀ t, L j t ∉ d '' Metric.closedBall 0 1) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ (∀ t : ℝ, L' k t = !₂[Real.cos t, Real.sin t, 0]) ∧
        ∀ j, j ≠ k → ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L' j t ≠ !₂[w.re, w.im, 0] := by
  have h0 : Function.Injective (fderiv ℝ d 0) := himm 0 (by simp)
  obtain ⟨C, hC0, hC⟩ := exists_norm_circles_sub_le hd
  -- the centre of the disc is off the link, hence at a positive distance from it
  have hcentre : d 0 ∉ ⋃ i, Set.range (L i) := by
    simp only [Set.mem_iUnion, Set.mem_range, not_exists]
    intro i t h
    by_cases hik : i = k
    · subst hik
      rw [← hL] at h
      have h1 := hinj (by simp [Complex.norm_exp_ofReal_mul_I]) (by simp) h
      exact Complex.exp_ne_zero _ h1
    · exact hmiss i hik t ⟨0, by simp, h.symm⟩
  have hclosed : IsClosed (⋃ i, Set.range (L i)) :=
    (isCompact_iUnion fun i => L.isCompact_range_component i).isClosed
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl (d 0) hcentre
  have hr : ∀ j t, r ≤ dist (L j t) (d 0) := by
    intro j t
    by_contra hlt
    exact hball (Metric.mem_ball.2 (not_le.1 hlt)) (Set.mem_iUnion.2 ⟨j, Set.mem_range_self t⟩)
  -- the radius of the small circle
  obtain ⟨δ, hδ0, hδ1, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * C < r := by
    refine ⟨min 1 (r / (2 * (C + 1))), lt_min one_pos (div_pos hr0 (by positivity)),
      min_le_left _ _, ?_⟩
    have h1 : min 1 (r / (2 * (C + 1))) * C ≤ r / (2 * (C + 1)) * C :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
    have h2 : r / (2 * (C + 1)) * C < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  -- the component shrinks along the disc to the circle of radius `δ`
  obtain ⟨K₁, hLK₁, hK₁k, hK₁⟩ := exists_isotopic_scaledCircle L k hd hinj himm hmiss hC
    (fun j _ t => hr j t) (ρ := fun u => 1 - u * (1 - δ)) (σ := fun u => 1 - u * (1 - δ))
    (contDiff_const.sub (contDiff_id.mul contDiff_const))
    (contDiff_const.sub (contDiff_id.mul contDiff_const))
    (fun u hu => by nlinarith [hu.1, hu.2])
    (fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩)
    (fun u hu => Or.inl rfl)
    (fun t => by
      rw [← hL]
      have h1 : (1 : ℝ) - 0 * (1 - δ) = 1 := by ring
      rw [h1, scaledCircle_self hd one_ne_zero, one_smul])
  -- the small circle becomes an ellipse, inside a ball that the other components do not meet
  obtain ⟨K₂, hK₁K₂, hK₂k, hK₂⟩ := exists_isotopic_scaledCircle K₁ k hd hinj himm
    (fun j hj t => by rw [hK₁ j hj]; exact hmiss j hj t) hC
    (fun j hj t => by rw [hK₁ j hj]; exact hr j t) (ρ := fun _ => δ) (σ := fun u => (1 - u) * δ)
    contDiff_const ((contDiff_const.sub contDiff_id).mul contDiff_const)
    (fun u hu => hδ0.ne')
    (fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩)
    (fun u hu => Or.inr (by rw [abs_of_pos hδ0]; exact hδC))
    (fun t => by
      rw [hK₁k]
      have h1 : (1 : ℝ) - 1 * (1 - δ) = δ := by ring
      have h2 : ((1 : ℝ) - 0) * δ = δ := by ring
      rw [h1, h2])
  have hK₂k' : ∀ t, K₂ k t = d 0 + δ • fderiv ℝ d 0 (Complex.exp (t * Complex.I)) := by
    intro t
    rw [hK₂k]
    have h1 : ((1 : ℝ) - 1) * δ = 0 := by ring
    rw [h1, scaledCircle_zero]
  have hK₂' : ∀ j, j ≠ k → ∀ t, K₂ j t = L j t := fun j hj t => by rw [hK₂ j hj, hK₁ j hj]
  -- the linear automorphism that flattens the ellipse
  have hJ : Function.Injective (δ • fderiv ℝ d 0) := by
    intro v w hvw
    have h1 : δ • fderiv ℝ d 0 v = δ • fderiv ℝ d 0 w := hvw
    exact h0 (smul_right_injective _ hδ0.ne' h1)
  obtain ⟨B, hBdet, hB⟩ := exists_equiv_det_pos (δ • fderiv ℝ d 0) hJ
  have hB' : ∀ w : ℂ, B (δ • fderiv ℝ d 0 w) = !₂[w.re, w.im, 0] := hB
  let K₃ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    K₂.mapAffine (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) B.injective
      (-B (d 0))
  have hK₃ : ∀ i t, K₃ i t = B (K₂ i t) + -B (d 0) := fun i t => rfl
  have hK₂K₃ : K₂.IsotopicB K₃ :=
    (Link.isotopic_mapEquiv_of_det_pos K₂ B hBdet).symm.trans
      (Link.isotopic_of_translation (-B (d 0)) fun i t => rfl)
  refine ⟨K₃, (hLK₁.trans hK₁K₂).trans hK₂K₃, fun t => ?_, fun j hj t w hw h => ?_⟩
  · rw [hK₃, hK₂k', map_add, add_neg_cancel_comm, hB', Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · rw [hK₃, hK₂' j hj, ← hB', ← sub_eq_add_neg, ← map_sub] at h
    have h1 : L j t - d 0 = δ • fderiv ℝ d 0 w := B.injective h
    -- the point `w` of the unit disc in polar form
    have hw' : w = ‖w‖ • Complex.exp ((Complex.arg w : ℝ) * Complex.I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    have h2 : fderiv ℝ d 0 w = ‖w‖ • (circles d 0 (Complex.arg w) - d 0) := by
      rw [circles_zero, add_sub_cancel_left, ← map_smul, ← hw']
    have h3 : ‖L j t - d 0‖ ≤ δ * C := by
      rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hδ0.le, norm_norm]
      have h4 := hC 0 ⟨le_rfl, zero_le_one⟩ (Complex.arg w)
      have h5 : ‖w‖ * ‖circles d 0 (Complex.arg w) - d 0‖ ≤ 1 * C :=
        mul_le_mul hw h4 (norm_nonneg _) zero_le_one
      nlinarith
    rw [← dist_eq_norm] at h3
    linarith [hr j t]

end SpanningDisc

end Knot
