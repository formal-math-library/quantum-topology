/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.BorromeanSplitUnion
import Canon.Lemmas.Knot.RotationIsotopy
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Topology.CircleWindingComp

/-!
# The linking number with the axis is a linking number of the 3-sphere

The linking number of a link of `ℝ³` with the vertical axis counts turns about the axis.  The axis
with the point at infinity is a great circle of the 3-sphere, and the number is the sum of the
linking numbers, in the 3-sphere, of this circle with the components of the link.

## Main results

* `Knot.Link.sphereLinkingNumber_axis`: the linking number of the great circle `x₀ = x₁ = 0` with
  another component of a link is the number of turns of the component about the circle.
* `Knot.Link.exists_axisLinkingNumber_eq_sum`: the comparison.
-/

open Metric Set FundamentalGroup
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Knot

namespace Link

/-- The first two coordinates of a point of `ℝ⁴`, as a complex number. -/
private def planePart : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)))

private theorem planePart_apply (x : EuclideanSpace ℝ (Fin 4)) : planePart x = ⟨x 0, x 1⟩ := rfl

variable {m : ℕ} {M : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {a i : Fin m}

/-- Off the great circle `x₀ = x₁ = 0` the first two coordinates are not both zero. -/
private theorem planePart_ne_zero
    (ha : ∀ t, (M a t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.sin t, -Real.cos t])
    (x : ↥(range (M a))ᶜ) : planePart (x.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  intro h
  have h0 : (x.1 : EuclideanSpace ℝ (Fin 4)) 0 = 0 := congrArg Complex.re h
  have h1 : (x.1 : EuclideanSpace ℝ (Fin 4)) 1 = 0 := congrArg Complex.im h
  have hn : (x.1 : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (x.1 : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
    have h2 := EuclideanSpace.norm_sq_eq (x.1 : EuclideanSpace ℝ (Fin 4))
    rw [mem_sphere_zero_iff_norm.1 x.1.2, Fin.sum_univ_four, h0, h1] at h2
    simpa using h2.symm
  set z : ℂ := ⟨-(x.1 : EuclideanSpace ℝ (Fin 4)) 3, (x.1 : EuclideanSpace ℝ (Fin 4)) 2⟩ with hz
  have hz1 : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    simp only [hz]
    linarith
  refine x.2 ⟨Complex.arg z, Subtype.ext ?_⟩
  rw [ha]
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hz1, one_mul] at hc hs
  rw [hc, hs]
  ext j
  fin_cases j <;> simp [h0, h1, hz]

/-- The meridian of a positively oriented tube about the great circle `x₀ = x₁ = 0` turns once
about the circle. -/
private theorem winding_meridian (T : Tube M)
    (ha : ∀ t, (M a t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.sin t, -Real.cos t])
    (hT : 0 < Tube.frameDet (fun p => (T a p : EuclideanSpace ℝ (Fin 4))) (0, 0)) :
    Circle.winding (fun w => Jordan.dir (planePart (T a (0, w)))) 0 1 = 1 := by
  set F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => T a p with hF
  have hFd : ContDiff ℝ ∞ F := T.contDiff_coe a
  set G : ℂ → ℂ := fun w => planePart (F (0, w)) with hG
  have hF0 : ∀ t, F (t, 0) = !₂[0, 0, Real.sin t, -Real.cos t] := fun t => by
    rw [← ha, ← T.core a t]
  have hG0 : G 0 = 0 := by
    show planePart (F (0, 0)) = 0
    rw [hF0, planePart_apply]
    exact Complex.ext rfl rfl
  have hGc : Continuous G :=
    planePart.continuous.comp (hFd.continuous.comp (continuous_const.prodMk continuous_id))
  have hne : ∀ w, w ≠ 0 → G w ≠ 0 := fun w hw =>
    planePart_ne_zero ha ⟨T a (0, w), T.apply_notMem_range a 0 hw⟩
  have hFa : HasFDerivAt F (fderiv ℝ F (0, 0)) (0, 0) :=
    (hFd.differentiable (by simp) _).hasFDerivAt
  have hGd : HasFDerivAt G (planePart.comp ((fderiv ℝ F (0, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ))) 0 :=
    planePart.hasFDerivAt.comp (0 : ℂ) (hFa.comp (0 : ℂ) (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℂ)))
  set v : EuclideanSpace ℝ (Fin 4) := fderiv ℝ F (0, 0) (1, 0) with hv
  have h0 : HasDerivAt (fun t : ℝ => (t, (0 : ℂ))) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have h1 : HasDerivAt (fun t : ℝ => F (t, 0)) v 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℂ))) (0 : ℝ) hFa h0
  have hvj : ∀ j, HasDerivAt (fun t : ℝ => F (t, 0) j) (v j) 0 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hv0 : v 0 = 0 := (hvj 0).unique (by simpa [hF0] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hv1 : v 1 = 0 := (hvj 1).unique (by simpa [hF0] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hv2 : v 2 = 1 := (hvj 2).unique (by simpa [hF0] using Real.hasDerivAt_sin 0)
  have hdet : 0 < (planePart.comp ((fderiv ℝ F (0, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ))).det := by
    rw [Tube.frameDet, hF0, ← hv, Tube.det_rows, hv0, hv1, hv2] at hT
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply, planePart_apply, mul_comm] using hT
  obtain ⟨ρ, hρ, hw⟩ := Circle.exists_winding_comp_eq (g := Jordan.dir) (G := G) (x := 0) (d := 1)
    one_pos (Jordan.continuousOn_dir.mono fun z hz => by simpa [hG0] using hz.2)
    (Filter.Eventually.of_forall fun _ => hGc.continuousAt)
    (Or.inl ⟨rfl, isOrientationPreservingAt_of_hasFDerivAt hGd
      (Filter.Eventually.of_forall fun _ => hGc.continuousAt) hdet⟩)
  have h1 := (hw (min ρ 1) ⟨lt_min hρ one_pos, min_le_left _ _⟩).2
  rw [hG0, one_mul] at h1
  have h2 := Circle.winding_dir_sub_of_mem_ball (mem_ball_self (x := (0 : ℂ)) one_pos)
  simp only [sub_zero] at h2
  rw [h2] at h1
  rw [← h1]
  refine (Circle.winding_eq_of_continuousOn_annulus (lt_min hρ one_pos).le (min_le_right _ _)
    (Jordan.continuousOn_dir.comp hGc.continuousOn fun w hw => hne w fun h => ?_)).symm
  exact hw.2 (by simpa [h] using hρ)

/-- **The linking number with the great circle `x₀ = x₁ = 0` counts turns.** Let the component
`a` of a link of the 3-sphere run along this great circle, with the direction that the inverse
stereographic projection gives to the upward vertical axis.  The linking number of another
component with it is the number of turns about it: the increase of a continuous angle of the first
two coordinates, divided by `2π`. -/
theorem sphereLinkingNumber_axis (hai : a ≠ i)
    (ha : ∀ t, (M a t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.sin t, -Real.cos t])
    {θ r : ℝ → ℝ} (hθ : Continuous θ) (hr : ∀ t, 0 < r t)
    (h0 : ∀ t, (M i t : EuclideanSpace ℝ (Fin 4)) 0 = r t * Real.cos (θ t))
    (h1 : ∀ t, (M i t : EuclideanSpace ℝ (Fin 4)) 1 = r t * Real.sin (θ t)) {k : ℤ}
    (hk : θ (2 * Real.pi) = θ 0 + k * (2 * Real.pi)) : M.sphereLinkingNumber a i = k := by
  obtain ⟨T, -, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere M isOpen_univ (subset_univ _)
  have hpos := (Tube.preservesOrientation_sphere_iff T).1 hT a (0, 0)
  have : PathConnectedSpace ↥(range (M a))ᶜ := M.pathConnectedSpace_compl_range_sphere a
  -- the angle of the first two coordinates
  let g : C(↥(range (M a))ᶜ, Circle) :=
    ⟨fun x => Jordan.dir (planePart (x.1 : EuclideanSpace ℝ (Fin 4))),
      Jordan.continuousOn_dir.comp_continuous (planePart.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) fun x => planePart_ne_zero ha x⟩
  have hmem : ∀ t, M i t ∈ (range (M a))ᶜ := by
    rintro t ⟨s, hs⟩
    exact hai (M.injective hs).1
  let l : Path (⟨M i 0, hmem 0⟩ : ↥(range (M a))ᶜ) ⟨M i 0, hmem 0⟩ :=
    { toFun := fun s => ⟨M i (2 * Real.pi * s), hmem _⟩
      continuous_toFun := Continuous.subtype_mk
        ((M.contMDiff i).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp
      target' := by
        apply Subtype.ext
        have h := M.periodic i 0
        simpa using h }
  let δ := PathConnectedSpace.somePath (⟨M i 0, hmem 0⟩ : ↥(range (M a))ᶜ) (T.framingBase a)
  let φ : FundamentalGroup ↥(range (M a))ᶜ (T.framingBase a) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (g (T.framingBase a))).toMonoidHom.comp
      (FundamentalGroup.map g (T.framingBase a))
  have hφ : φ (fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop a))) =
      Multiplicative.ofAdd 1 := by
    have hw := winding_meridian T ha hpos
    have hc : ContinuousOn (fun w => Jordan.dir (planePart (T a (0, w)))) (sphere 0 1) :=
      Jordan.continuousOn_dir.comp (planePart.continuous.comp ((T.contDiff_coe a).continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn fun w hw => planePart_ne_zero ha
          ⟨T a (0, w), T.apply_notMem_range a 0 (ne_of_mem_sphere hw one_ne_zero)⟩
    rw [Circle.winding_eq_degree zero_le_one hc] at hw
    obtain ⟨Φ, hΦ⟩ := Circle.exists_lift ⟨_, Circle.continuous_loop zero_le_one hc⟩
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff ((T.meridianLoop a).map g.continuous)
      ⟨fun s => Φ (2 * Real.pi * s), by fun_prop⟩ (fun s => ?_) 1).2 ?_
    · refine (hΦ (2 * Real.pi * s)).trans ?_
      show Jordan.dir (planePart (T a (0, 0 + (1 : ℝ) * Circle.exp (2 * Real.pi * s)))) =
        Jordan.dir (planePart (T a (0, Complex.exp (2 * Real.pi * s * Complex.I))))
      rw [Circle.coe_exp]
      push_cast
      rw [zero_add, one_mul]
    · have h := Circle.lift_add_two_pi Φ.continuous hΦ 0
      rw [hw] at h
      simpa using h
  have key := T.monoidHom_component_eq_sphereLinkingNumber hai hpos l (T.meridianLoop a) δ
    (fun _ => rfl) (fun _ => rfl) φ hφ
  refine Multiplicative.ofAdd.injective (key.symm.trans ?_)
  show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map g _ _) = _
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    Circle.fundamentalGroupEquiv_mulEquivOfPath]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map g.continuous)
    ⟨fun s => θ (2 * Real.pi * s), by fun_prop⟩ (fun s => ?_) k).2 (by simpa using hk)
  show Circle.exp (θ (2 * Real.pi * s)) =
    Jordan.dir (planePart (M i (2 * Real.pi * s) : EuclideanSpace ℝ (Fin 4)))
  rw [planePart_apply, h0, h1, ← Jordan.dir_ofReal_mul (hr (2 * Real.pi * s))
    (Circle.exp (θ (2 * Real.pi * s)))]
  congr 1
  rw [Circle.coe_exp, Complex.exp_mul_I]
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- A curve of `ℝ³` off the vertical axis in polar coordinates about the axis, with the winding
integral as the angle. -/
private theorem exists_polar {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (h0 : ∀ t, ¬ IsOnAxis (c t)) :
    ∃ r θ : ℝ → ℝ, Continuous θ ∧ (∀ t, 0 < r t) ∧ (∀ t, c t 0 = r t * Real.cos (θ t)) ∧
      (∀ t, c t 1 = r t * Real.sin (θ t)) ∧
      ∀ t, θ t = θ 0 + ∫ s in (0 : ℝ)..t,
        (c s 0 * deriv c s 1 - c s 1 * deriv c s 0) / (c s 0 ^ 2 + c s 1 ^ 2) := by
  set z : ℝ → ℂ := fun t => horiz (c t) with hz
  have hzc : ContDiff ℝ 1 z := horiz.contDiff.comp hc
  have hz0 : ∀ t, z t ≠ 0 := fun t => (horiz_ne_zero_iff _).2 (h0 t)
  have hzd : ∀ t, HasDerivAt z (deriv z t) t := fun t =>
    (hzc.differentiable one_ne_zero t).hasDerivAt
  have hq : Continuous fun t => deriv z t / z t :=
    (hzc.continuous_deriv le_rfl).div hzc.continuous hz0
  set J : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, deriv z s / z s with hJ
  have hJd : ∀ t, HasDerivAt J (deriv z t / z t) t := fun t =>
    (hq.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hconst : ∀ t, z t * Complex.exp (-J t) = z 0 := by
    intro t
    have hd : ∀ t, HasDerivAt (fun u => z u * Complex.exp (-J u)) 0 t := fun t => by
      refine ((hzd t).mul (hJd t).neg.cexp).congr_deriv ?_
      field_simp [hz0 t]
      ring
    have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
    simpa [hJ] using h
  have hzJ : ∀ t, z t = ((‖z 0‖ * Real.exp (J t).re : ℝ) : ℂ) *
      Complex.exp ((Complex.arg (z 0) + (J t).im : ℝ) * Complex.I) := by
    intro t
    have h1 : z t = z 0 * Complex.exp (J t) := by
      rw [← hconst t, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [h1]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (z 0), ← Complex.re_add_im (J t),
      Complex.exp_add]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  refine ⟨fun t => ‖z 0‖ * Real.exp (J t).re, fun t => Complex.arg (z 0) + (J t).im, ?_,
    fun t => mul_pos (norm_pos_iff.2 (hz0 0)) (Real.exp_pos _), fun t => ?_, fun t => ?_,
    fun t => ?_⟩
  · exact continuous_const.add (Complex.continuous_im.comp
      (continuous_iff_continuousAt.2 fun t => (hJd t).continuousAt))
  · have h := congrArg Complex.re (hzJ t)
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
    exact (horiz_re _).symm.trans h
  · have h := congrArg Complex.im (hzJ t)
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
    exact (horiz_im _).symm.trans h
  · have h := Complex.imCLM.intervalIntegral_comp_comm
      (hq.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    have h2 : J 0 = 0 := intervalIntegral.integral_same
    simp only [Complex.imCLM_apply] at h
    show Complex.arg (z 0) + (J t).im = Complex.arg (z 0) + (J 0).im + _
    rw [h2, Complex.zero_im, add_zero, show (J t).im = _ from h.symm]
    congr 1
    exact intervalIntegral.integral_congr fun s _ =>
      (winding_density_eq (hc.differentiable one_ne_zero s)).symm

/-- **The linking number with the axis is a sum of linking numbers of the 3-sphere.** Let `L` be a
link of `ℝ³` off the vertical axis.  Its image in the 3-sphere and the upward axis, closed by the
point at infinity, form a link `M`, and the linking number of `L` with the axis is the sum of the
linking numbers in the 3-sphere of the components of `L` with the last component of `M`. -/
theorem exists_axisLinkingNumber_eq_sum {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, ¬ IsOnAxis (L i t)) :
    ∃ M : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1),
      (∀ i t, M i.castSucc t = stereoInv (L i t)) ∧
      (∀ z, M (Fin.last n) (2 * Real.arctan z) = stereoInv !₂[0, 0, z]) ∧
      L.axisLinkingNumber = ∑ i : Fin n, M.sphereLinkingNumber i.castSucc (Fin.last n) := by
  let R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).trans
      (LinearIsometryEquiv.piLpCongrRight 2 fun j : Fin 4 =>
        if j = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let A : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 := SphereTube.greatCircle.rotate R
  have hA : ∀ t, (A 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.sin t, -Real.cos t] := by
    intro t
    rw [coe_rotate_apply, SphereTube.coe_greatCircle]
    ext j
    fin_cases j <;> simp [R, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hdisj : ∀ (i : Fin n) (j : Fin 1) (s t : ℝ), L.toSphere i s ≠ A j t := by
    intro i j s t h
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h1 := congrArg Subtype.val h
    rw [hA, toSphere_apply, stereoInv_apply] at h1
    have hpos : (‖L i s‖ ^ 2 + 1) ≠ 0 := by positivity
    refine hL i s ⟨?_, ?_⟩
    · simpa [hpos] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h1
    · simpa [hpos] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h1
  have hMi : ∀ i t, L.toSphere.union A hdisj i.castSucc t = stereoInv (L i t) := fun i t =>
    union_castAdd _ _ _ i t
  have hMa : ∀ t, (L.toSphere.union A hdisj (Fin.last n) t : EuclideanSpace ℝ (Fin 4)) =
      !₂[0, 0, Real.sin t, -Real.cos t] := fun t =>
    (congrArg Subtype.val (union_natAdd L.toSphere A hdisj 0 t)).trans (hA t)
  refine ⟨L.toSphere.union A hdisj, hMi, fun z => Subtype.ext ?_, ?_⟩
  · have hn : ‖(!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = z ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc := Real.cos_sq_arctan z
    have hs : Real.sin (Real.arctan z) = z * Real.cos (Real.arctan z) := by
      rw [Real.sin_arctan, Real.cos_arctan]
      ring
    rw [hMa, stereoInv_apply, hn, Real.sin_two_mul, Real.cos_two_mul, hs]
    ext j
    fin_cases j
    · simp
    · simp
    · show 2 * (z * Real.cos (Real.arctan z)) * Real.cos (Real.arctan z) = 2 * z / (z ^ 2 + 1)
      rw [show 2 * (z * Real.cos (Real.arctan z)) * Real.cos (Real.arctan z) =
        2 * z * Real.cos (Real.arctan z) ^ 2 by ring, hc]
      ring
    · show -(2 * Real.cos (Real.arctan z) ^ 2 - 1) = (z ^ 2 - 1) / (z ^ 2 + 1)
      rw [hc]
      field_simp
      ring
  · rw [axisLinkingNumber, if_pos hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, θ, hθ, hr, h0, h1, hint⟩ := exists_polar ((L.contDiff i).of_le (by simp)) (hL i)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ (2 * Real.pi) = θ 0 + k * (2 * Real.pi) := by
      have hz : ∀ t, ((r t : ℂ) * Circle.exp (θ t)) = ⟨L i t 0, L i t 1⟩ := fun t => by
        rw [Circle.coe_exp, h0, h1]
        apply Complex.ext
        · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have hper : L i (2 * Real.pi) = L i 0 := by simpa using L.periodic i 0
      refine Circle.exp_eq_exp.1 ?_
      rw [← Jordan.dir_ofReal_mul (hr (2 * Real.pi)) (Circle.exp (θ (2 * Real.pi))),
        ← Jordan.dir_ofReal_mul (hr 0) (Circle.exp (θ 0)), hz, hz, hper]
    have hpos : ∀ t, 0 < ‖L i t‖ ^ 2 + 1 := fun t => by positivity
    rw [sphereLinkingNumber_symm, sphereLinkingNumber_axis (Fin.castSucc_lt_last i).ne' hMa hθ
      (r := fun t => 2 * r t / (‖L i t‖ ^ 2 + 1))
      (fun t => div_pos (mul_pos two_pos (hr t)) (hpos t)) (fun t => ?_) (fun t => ?_) hk]
    · rw [← sub_eq_iff_eq_add'.2 (hint (2 * Real.pi)), hk, add_sub_cancel_left,
        mul_div_cancel_right₀ _ (by positivity), round_intCast]
    · rw [hMi, stereoInv_apply]
      show 2 * L i t 0 / (‖L i t‖ ^ 2 + 1) = _
      rw [h0]
      ring
    · rw [hMi, stereoInv_apply]
      show 2 * L i t 1 / (‖L i t‖ ^ 2 + 1) = _
      rw [h1]
      ring

end Link

end Knot
