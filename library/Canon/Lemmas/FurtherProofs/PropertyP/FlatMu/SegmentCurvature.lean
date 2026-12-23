/-
Transports along segments and the curvature.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.Segment
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Square

/-!
# Triangles

The transport of a connection along a path, after that along the segment from a point to its
beginning, differs from the transport along the segment to its end by the curvature of the cone.  So
transports along segments depend on the curvature alone when the segments are composed, translated
or written in other coordinates.

## Main results

* `FurtherProofs.PropertyP.formCurvature_comp`: the curvature in other coordinates.
* `FurtherProofs.PropertyP.norm_transport_mul_segmentTransport_sub_le`: a path and a point.
* `FurtherProofs.PropertyP.norm_segmentTransport_mul_sub_le`: a triangle.
* `FurtherProofs.PropertyP.norm_segmentTransport_add_sub_le`: translations.
* `FurtherProofs.PropertyP.norm_segmentTransport_sub_le_of_comp`: changes of coordinates.
-/

open scoped ContDiff Quaternion Topology
open Set MeasureTheory FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {F' : Type*} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {α : F → F →L[ℝ] ℍ[ℝ]} {α' : F' → F' →L[ℝ] ℍ[ℝ]} {φ : F' → F} {W : Set F}
  {W' : Set F'} {p r : F} {δ R L : ℝ}

/-- **The curvature in other coordinates.** -/
theorem formCurvature_comp {x : F'} (hα : DifferentiableAt ℝ α (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (h : ∀ᶠ y in 𝓝 x, α' y = (α (φ y)).comp (fderiv ℝ φ y)) (v w : F') :
    formCurvature α' x v w = formCurvature α (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) := by
  have h1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((hα.hasFDerivAt.comp x (hφ.differentiableAt two_ne_zero).hasFDerivAt).clm_comp
    h1).congr_of_eventuallyEq h
  have h3 : fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v :=
    (hφ.isSymmSndFDerivAt (by simp)).eq v w
  rw [formCurvature, h2.fderiv, h.self_of_nhds]
  simp [formCurvature, h3]

/-- The step of a segment grows from zero to one. -/
theorem integral_deriv_smoothTransition :
    ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t = 1 := by
  have hχ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hχ.differentiable one_ne_zero t)
    ((hχ.continuous_deriv le_rfl).intervalIntegrable _ _)]
  simp

/-- **A path and the segments from a point to its ends.** -/
theorem norm_transport_mul_segmentTransport_sub_le (hα : IsConnectionOn α W) (hW : IsOpen W)
    (hp : StarConvex ℝ p W) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ W, ∀ v w, ‖formCurvature α x v w‖ ≤ δ * ‖v‖ * ‖w‖)
    {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) (hγW : ∀ s, γ s ∈ W) (hR : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s - p‖ ≤ R)
    (hL : ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ ≤ L) :
    ‖transport (fun s => α (γ s) (deriv γ s)) 1 * segmentTransport α p (γ 0) -
      segmentTransport α p (γ 1)‖ ≤ δ * R * L := by
  set χ := Real.smoothTransition
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  let σ : ℝ × ℝ → F := fun x => p + χ x.2 • (γ x.1 - p)
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.add ((hχ.comp contDiff_snd).smul ((hγ.comp contDiff_fst).sub contDiff_const))
  have hσW : ∀ x, σ x ∈ W := fun x =>
    hp.add_smul_sub_mem (hγW _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  let β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ] := fun x => (α (σ x)).comp (fderiv ℝ σ x)
  have hβ : IsConnectionOn β univ :=
    ⟨contDiffOn_univ.2 ((contDiffOn_univ.1 (hα.contDiffOn.comp hσ.contDiffOn
      fun x _ => hσW x)).clm_comp (hσ.fderiv_right (by simp))), fun x v _ => hα.re _ _ (hσW x)⟩
  have hd : ∀ {c : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}, HasDerivAt c v t →
      HasDerivAt (σ ∘ c) (fderiv ℝ σ (c t) v) t := fun {c v t} hc =>
    (hσ.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t hc
  have h1 : ∀ s t, fderiv ℝ σ (s, t) (1, 0) = χ t • deriv γ s := fun s t =>
    (hd (c := fun s => (s, t)) ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).unique
      ((((hγ.differentiable (by simp) s).hasDerivAt.sub_const p).const_smul (χ t)).const_add p)
  have h2 : ∀ s t, fderiv ℝ σ (s, t) (0, 1) = deriv χ t • (γ s - p) := fun s t =>
    (hd (c := fun t => (s, t)) ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique
      (((hχ.differentiable (by simp) t).hasDerivAt.smul_const (γ s - p)).const_add p)
  have hχ0 : χ 0 = 0 := Real.smoothTransition.zero
  have hχ1 : χ 1 = 1 := Real.smoothTransition.one
  have h3 : (fun s => β (s, 0) (1, 0)) = 0 := funext fun s => by
    show α (σ (s, 0)) (fderiv ℝ σ (s, 0) (1, 0)) = 0
    rw [h1, hχ0, zero_smul, map_zero]
  have h4 : (fun s => β (s, 1) (1, 0)) = fun s => α (γ s) (deriv γ s) := funext fun s => by
    show α (p + χ 1 • (γ s - p)) (fderiv ℝ σ (s, 1) (1, 0)) = _
    rw [h1, hχ1, one_smul, one_smul, add_sub_cancel]
  have h5 : ∀ s, transport (fun t => β (s, t) (0, 1)) 1 = segmentTransport α p (γ s) := fun s =>
    congrArg (transport · 1) (funext fun t => congrArg (α (σ (s, t))) (h2 s t))
  have h6 := norm_transport_mul_sub_le hβ
  rw [h3, h4, h5, h5, transport_const_zero, mul_one, norm_sub_rev] at h6
  refine h6.trans ?_
  have hβc := continuous_formCurvature (contDiffOn_univ.1 hβ.contDiffOn) (1, 0) (0, 1)
  have h7 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, ‖formCurvature β (s, t) (1, 0) (0, 1)‖ ≤
      δ * R * ‖deriv γ s‖ := fun s hs => by
    have h8 : ∫ t in (0 : ℝ)..1, δ * R * ‖deriv γ s‖ * deriv χ t = δ * R * ‖deriv γ s‖ := by
      rw [intervalIntegral.integral_const_mul, integral_deriv_smoothTransition, mul_one]
    rw [← h8]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hβc.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).norm.intervalIntegrable _ _)
      ((continuous_const.mul (hχ.continuous_deriv (by simp))).intervalIntegrable _ _) fun t _ => ?_
    have h9 : 0 ≤ deriv χ t := Real.smoothTransition.monotone.deriv_nonneg
    rw [formCurvature_comp ((hα.contDiffOn.contDiffAt (hW.mem_nhds (hσW _))).differentiableAt
      (by simp)) (hσ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (.of_forall fun _ => rfl), h1,
      h2]
    refine (hδ _ (hσW _) _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t),
      Real.norm_of_nonneg h9]
    have h10 := mul_le_mul (mul_le_of_le_one_left (norm_nonneg (deriv γ s))
      (Real.smoothTransition.le_one t)) (mul_le_mul_of_nonneg_left (hR s hs) h9)
      (mul_nonneg h9 (norm_nonneg _)) (norm_nonneg _)
    calc _ ≤ δ * (‖deriv γ s‖ * (deriv χ t * R)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h10 hδ0
      _ = _ := by ring
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 ⟨le_rfl, zero_le_one⟩)
  calc _ ≤ ∫ s in (0 : ℝ)..1, δ * R * ‖deriv γ s‖ :=
        intervalIntegral.integral_mono_on zero_le_one
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by exact hβc.norm) _ _).intervalIntegrable _ _)
          ((continuous_const.mul (hγ.continuous_deriv (by simp)).norm).intervalIntegrable _ _) h7
    _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hL (mul_nonneg hδ0 hR0)

/-- **A triangle.** -/
theorem norm_segmentTransport_mul_sub_le (hα : IsConnectionOn α W) (hW : IsOpen W)
    (hc : Convex ℝ W) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ W, ∀ v w, ‖formCurvature α x v w‖ ≤ δ * ‖v‖ * ‖w‖)
    {x y z : F} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (hR : ‖y - x‖ ≤ R) (hR' : ‖z - x‖ ≤ R) :
    ‖segmentTransport α y z * segmentTransport α x y - segmentTransport α x z‖ ≤
      δ * R * ‖z - y‖ := by
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let γ : ℝ → F := fun s => y + Real.smoothTransition s • (z - y)
  have hγ : ∀ s, deriv γ s = deriv Real.smoothTransition s • (z - y) := fun s =>
    (((hχ.differentiable (by simp) s).hasDerivAt.smul_const (z - y)).const_add y).deriv
  have h := norm_transport_mul_segmentTransport_sub_le hα hW (hc.starConvex hx) hδ0 hδ (γ := γ)
    (contDiff_const.add (hχ.smul contDiff_const))
    (fun s => hc.segment_subset hy hz (add_smoothTransition_smul_mem_segment y z s)) (R := R)
    (fun s _ => by
      simpa [dist_eq_norm] using (convex_closedBall x R).segment_subset
        (by simpa [dist_eq_norm] using hR) (by simpa [dist_eq_norm] using hR')
        (add_smoothTransition_smul_mem_segment y z s))
    (L := ‖z - y‖) (by
      simp_rw [hγ, norm_smul, Real.norm_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      rw [intervalIntegral.integral_mul_const, integral_deriv_smoothTransition, one_mul])
  rwa [show γ 0 = y by simp [γ], show γ 1 = z by simp [γ], funext hγ] at h

/-- Translation of a segment. -/
theorem segmentTransport_add {τ : F} {q : ℍ[ℝ]} (hq : q ≠ 0) (hα : IsConnectionOn α W)
    (h : segment ℝ p r ⊆ W) (hτ : ∀ x ∈ segment ℝ p r, ∀ v, α (x + τ) v = q * α x v * q⁻¹) :
    segmentTransport α (p + τ) (r + τ) = q * segmentTransport α p r * q⁻¹ := by
  rw [segmentTransport, segmentTransport, ← (hα.isImaginaryPath_segment h).transport_conj hq,
    add_sub_add_right_eq_sub]
  refine congrArg (transport · 1) (funext fun s => ?_)
  rw [add_right_comm, hτ _ (add_smoothTransition_smul_mem_segment p r s)]

/-- **Translations** change the transports from a point by a constant. -/
theorem norm_segmentTransport_add_sub_le (hα : IsConnectionOn α W) (hW : IsOpen W)
    (hc : Convex ℝ W) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ W, ∀ v w, ‖formCurvature α x v w‖ ≤ δ * ‖v‖ * ‖w‖)
    {τ x y : F} {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (hx : x ∈ W) (hy : y ∈ W) (hx' : x + τ ∈ W)
    (hy' : y + τ ∈ W) (hτ : ∀ z ∈ W, ∀ v, α (z + τ) v = q * α z v * q⁻¹)
    (hR : ‖τ‖ + ‖y - x‖ ≤ R) : ‖segmentTransport α x (y + τ) -
      q * segmentTransport α x y * (q⁻¹ * segmentTransport α x (x + τ))‖ ≤ δ * R ^ 2 := by
  have hxy := hc.segment_subset hx hy
  have h := norm_segmentTransport_mul_sub_le hα hW hc hδ0 hδ hx hx' hy' (R := R)
    (by rw [add_sub_cancel_left]; linarith [norm_nonneg (y - x)])
    (by rw [add_sub_right_comm, add_comm]; exact (norm_add_le _ _).trans hR)
  rw [segmentTransport_add (norm_ne_zero_iff.1 (by simp [hq])) hα hxy fun z hz => hτ z (hxy hz),
    norm_sub_rev, mul_assoc _ q⁻¹, add_sub_add_right_eq_sub] at h
  refine h.trans ?_
  rw [sq, ← mul_assoc]
  have h0 : 0 ≤ R := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hR
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg τ]) (mul_nonneg hδ0 h0)

/-- **Changes of coordinates** of segments. -/
theorem norm_segmentTransport_sub_le_of_comp (hα : IsConnectionOn α W)
    (hW : IsOpen W) (hc : Convex ℝ W) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ W, ∀ v w, ‖formCurvature α x v w‖ ≤ δ * ‖v‖ * ‖w‖) (hW' : IsOpen W')
    (hc' : Convex ℝ W') (hφ : ContDiffOn ℝ ∞ φ W') (hφW : MapsTo φ W' W)
    (hα' : ∀ x ∈ W', α' x = (α (φ x)).comp (fderiv ℝ φ x)) {K : ℝ}
    (hK : ∀ x ∈ W', ‖fderiv ℝ φ x‖ ≤ K) {x y : F'} (hx : x ∈ W') (hy : y ∈ W') :
    ‖segmentTransport α' x y - segmentTransport α (φ x) (φ y)‖ ≤ δ * (K * ‖y - x‖) ^ 2 := by
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let c : ℝ → F' := fun s => x + Real.smoothTransition s • (y - x)
  have hcW : ∀ s, c s ∈ W' := fun s =>
    hc'.segment_subset hx hy (add_smoothTransition_smul_mem_segment x y s)
  have hd : ∀ z ∈ W', DifferentiableAt ℝ φ z := fun z hz =>
    (hφ.contDiffAt (hW'.mem_nhds hz)).differentiableAt (by simp)
  have hγ : ∀ s, deriv (φ ∘ c) s = fderiv ℝ φ (c s) (deriv Real.smoothTransition s • (y - x)) :=
    fun s => ((hd _ (hcW s)).hasFDerivAt.comp_hasDerivAt s
      (((hχ.differentiable (by simp) s).hasDerivAt.smul_const (y - x)).const_add x)).deriv
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx)
  have hc0 : c 0 = x := by simp [c]
  have hc1 : c 1 = y := by simp [c]
  have hcφ : ContDiff ℝ ∞ (φ ∘ c) := contDiffOn_univ.1 (hφ.comp
    (contDiff_const.add (hχ.smul contDiff_const)).contDiffOn fun s _ => hcW s)
  have h := norm_transport_mul_segmentTransport_sub_le hα hW (hc.starConvex (hφW hx)) hδ0 hδ hcφ
    (fun s => hφW (hcW s)) (R := K * ‖y - x‖) (L := K * ‖y - x‖) (fun s _ => ?_) ?_
  · rw [Function.comp_apply, Function.comp_apply, hc0, hc1, segmentTransport_self, mul_one,
      mul_assoc, ← sq] at h
    refine le_trans (le_of_eq (congrArg (fun z => ‖transport z 1 - _‖) (funext fun s => ?_))) h
    rw [hγ, ← ContinuousLinearMap.comp_apply, Function.comp_apply, ← hα' _ (hcW s)]
  · refine (hc'.norm_image_sub_le_of_norm_fderiv_le hd hK hx (hcW s)).trans
      (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)
  · have h1 : ∀ s, ‖deriv (φ ∘ c) s‖ ≤ K * ‖y - x‖ * deriv Real.smoothTransition s := fun s => by
      rw [hγ]
      refine ((fderiv ℝ φ (c s)).le_of_opNorm_le (hK _ (hcW s)) _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      ring
    refine (intervalIntegral.integral_mono_on zero_le_one ?_
      ((continuous_const.mul (hχ.continuous_deriv (by simp))).intervalIntegrable _ _)
      fun s _ => h1 s).trans_eq ?_
    · exact (hcφ.continuous_deriv (by simp)).norm.intervalIntegrable _ _
    · exact (intervalIntegral.integral_const_mul _ _).trans
        (by rw [integral_deriv_smoothTransition, mul_one])

/-- The transport along a loop is that along a segment. -/
theorem loopTransport_eq_segmentTransport {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {W : Set (ℝ × ℂ)}
    (hα : IsConnectionOn α W) {v x : ℝ × ℂ} (hx : ∀ s : ℝ, x + s • v ∈ W) :
    loopTransport α v x = segmentTransport α x (x + v) := by
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hseg : segment ℝ x (x + v) ⊆ W := by
    rw [segment_eq_image']
    rintro _ ⟨s, -, rfl⟩
    simpa using hx s
  have hb : IsImaginaryPath fun s => α (x + s • v) v :=
    ⟨(hα.contDiffOn.continuousOn.comp_continuous (by fun_prop) hx).clm_apply continuous_const,
      fun s => hα.re _ _ (hx s)⟩
  have h := (hα.isImaginaryPath_segment hseg).eq_transport_mul
    (u := fun s => transport (fun s => α (x + s • v) v) (Real.smoothTransition s)) (fun s => by
      refine ((hasDerivAt_transport hb.continuous _).scomp s
        (hχ.differentiable (by simp) s).hasDerivAt).congr_deriv ?_
      rw [add_sub_cancel_left, map_smul, smul_neg, smul_mul_assoc]) 1
  rwa [Real.smoothTransition.one, Real.smoothTransition.zero, transport_zero hb.continuous,
    mul_one] at h

end FurtherProofs.PropertyP
