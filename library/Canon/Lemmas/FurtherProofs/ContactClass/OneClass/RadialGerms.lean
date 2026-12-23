/-
Germs that keep the contact structure of a line times a plane.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# Germs of contact maps at the origin

A germ of the product of the line and the plane that keeps the contact structure `C dt + r² dθ` is
joined to a rotation by such germs.  Conjugation with the dilations `(s² t, s z)`, which keep the
contact structure, joins the germ to its weighted differential, by Hadamard's lemma; this is a
linear map of the plane, extended to the line by its determinant.

## Main definitions

* `FurtherProofs.ContactClass.radialForm`: the one-form `C dt + r² dθ`.
* `FurtherProofs.ContactClass.rescaled`: the conjugates of a map by the dilations.

## Main results

* `FurtherProofs.ContactClass.exists_radial_path`: the path to a rotation.
-/

open Set Function Filter Topology Complex
open scoped ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The value of the one-form `C dt + r² dθ` at the point `p` on the vector `v`. -/
def radialForm (C : ℝ) (p v : ℝ × ℂ) : ℝ := C * v.1 + (p.2.re * v.2.im - p.2.im * v.2.re)

/-- The determinant of a real linear map of the plane. -/
def planeDet (B : ℂ →L[ℝ] ℂ) : ℝ := (B 1).re * (B I).im - (B 1).im * (B I).re

/-- A linear map of the plane in terms of its columns. -/
theorem apply_eq_re_smul_add (B : ℂ →L[ℝ] ℂ) (z : ℂ) : B z = z.re • B 1 + z.im • B I := by
  conv_lhs => rw [← re_add_im z]
  rw [map_add, ← map_smul, ← map_smul]
  simp

/-- A linear map multiplies areas by its determinant. -/
theorem planeDet_mul (B : ℂ →L[ℝ] ℂ) (z w : ℂ) : (B z).re * (B w).im - (B z).im * (B w).re =
    planeDet B * (z.re * w.im - z.im * w.re) := by
  rw [apply_eq_re_smul_add B z, apply_eq_re_smul_add B w, planeDet]
  simp
  ring

/-- The determinant is that of Mathlib. -/
theorem planeDet_eq (B : ℂ →L[ℝ] ℂ) : planeDet B = LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeDet]
  ring

/-- The dilations that keep the kernel of `C dt + r² dθ`. -/
def dilate (s : ℝ) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  ((s ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (s • ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The value of a dilation. -/
theorem dilate_apply (s : ℝ) (p : ℝ × ℂ) : dilate s p = (s ^ 2 * p.1, s • p.2) := rfl

/-- A dilation multiplies the form by a square. -/
theorem radialForm_dilate (C s : ℝ) (p v : ℝ × ℂ) :
    radialForm C (dilate s p) (dilate s v) = s ^ 2 * radialForm C p v := by
  simp [radialForm, dilate_apply]
  ring

section

variable {h : ℝ × ℂ → ℝ × ℂ}

/-- The conjugates of a map by the dilations, divided by the parameter. -/
def rescaled (h : ℝ × ℂ → ℝ × ℂ) (x : ℝ × (ℝ × ℂ)) : ℝ × ℂ :=
  (Hadamard.meanFDeriv (fun p => (h p).1) (dilate x.1 x.2) (x.2.1, 0) +
    Hadamard.meanFDeriv (Hadamard.meanFDeriv fun p => (h p).1) (dilate x.1 x.2)
      (x.1 * x.2.1, x.2.2) (0, x.2.2),
    Hadamard.meanFDeriv (fun p => (h p).2) (dilate x.1 x.2) (x.1 * x.2.1, x.2.2))

/-- The dilations depend smoothly on the parameter. -/
theorem contDiff_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {g : E → ℝ × ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => dilate (f x) (g x) := by
  simp only [dilate_apply]
  fun_prop

/-- The conjugates are smooth also at the parameter zero. -/
theorem contDiff_rescaled (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (rescaled h) := by
  have h1 := Hadamard.contDiff_meanFDeriv (contDiff_fst.comp hh)
  have h2 := Hadamard.contDiff_meanFDeriv h1
  have h3 := Hadamard.contDiff_meanFDeriv (contDiff_snd.comp hh)
  have hd : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℂ) => dilate x.1 x.2 :=
    contDiff_dilate contDiff_fst contDiff_snd
  refine (ContDiff.add ?_ ?_).prodMk ?_
  · exact (h1.comp hd).clm_apply (by fun_prop)
  · exact ((h2.comp hd).clm_apply (by fun_prop)).clm_apply (by fun_prop)
  · exact (h3.comp hd).clm_apply (by fun_prop)

/-- The map is conjugate to the given one. -/
theorem dilate_rescaled (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (hd : ∀ z, (fderiv ℝ h 0 (0, z)).1 = 0) (s : ℝ) (p : ℝ × ℂ) :
    dilate s (rescaled h (s, p)) = h (dilate s p) := by
  have hT : ContDiff ℝ ∞ fun p => (h p).1 := contDiff_fst.comp hh
  have hZ : ContDiff ℝ ∞ fun p => (h p).2 := contDiff_snd.comp hh
  have hM := Hadamard.contDiff_meanFDeriv hT
  obtain ⟨t, z⟩ := p
  set q := dilate s (t, z)
  have hq : q = s • (s * t, z) := by
    simp only [q, dilate_apply, Prod.smul_mk, smul_eq_mul]
    ring_nf
  have hq' : q = s ^ 2 • (t, (0 : ℂ)) + s • ((0 : ℝ), z) := by simp [q, dilate_apply]
  have e1 := Hadamard.meanFDeriv_apply hT q
  have e2 := Hadamard.meanFDeriv_apply hM q
  have e3 := Hadamard.meanFDeriv_apply hZ q
  have e4 : fderiv ℝ (fun p => (h p).1) 0 (0, z) = 0 := by
    rw [fderiv.fst (hh.differentiable (by simp) 0)]
    exact hd z
  rw [h0] at e1 e3
  refine Prod.ext ?_ ?_
  · show s ^ 2 * (Hadamard.meanFDeriv (fun p => (h p).1) q (t, 0) +
      Hadamard.meanFDeriv (Hadamard.meanFDeriv fun p => (h p).1) q (s * t, z) (0, z)) = (h q).1
    have e5 := congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L (0, z)) e2
    simp only [sub_apply, Hadamard.meanFDeriv_zero, e4, sub_zero] at e5
    nth_rw 2 [hq] at e5
    rw [map_smul, smul_apply, smul_eq_mul] at e5
    nth_rw 2 [hq'] at e1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← e5] at e1
    simp only [Prod.fst_zero, sub_zero] at e1
    rw [← e1]
    ring
  · show s • Hadamard.meanFDeriv (fun p => (h p).2) q (s * t, z) = (h q).2
    rw [← map_smul, ← hq, e3]
    simp

/-- The differential of a conjugate. -/
theorem fderiv_rescaled (hh : ContDiff ℝ ∞ h) (s : ℝ) (p v : ℝ × ℂ) :
    fderiv ℝ (fun p => rescaled h (s, p)) p v = fderiv ℝ (rescaled h) (s, p) (0, v) := by
  have h1 := (((contDiff_rescaled hh).differentiable (by simp)
    (s, p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right s p)).fderiv
  exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ => L v) h1

/-- The conjugates keep the contact structure. -/
theorem radialForm_rescaled (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (hd : ∀ z, (fderiv ℝ h 0 (0, z)).1 = 0) {C C' s R : ℝ} (hs : s ≠ 0) {p : ℝ × ℂ}
    (hR : ∀ v, radialForm C (h (dilate s p)) (fderiv ℝ h (dilate s p) v) =
      R * radialForm C' (dilate s p) v) (v : ℝ × ℂ) :
    radialForm C (rescaled h (s, p)) (fderiv ℝ (fun p => rescaled h (s, p)) p v) =
      R * radialForm C' p v := by
  have h1 : HasFDerivAt (fun p => rescaled h (s, p)) (fderiv ℝ (fun p => rescaled h (s, p)) p) p :=
    (((contDiff_rescaled hh).comp (contDiff_prodMk_right s)).differentiable (by simp) p).hasFDerivAt
  have h2 := (dilate s).hasFDerivAt.comp p h1
  have h3 := (hh.differentiable (by simp) (dilate s p)).hasFDerivAt.comp p (dilate s).hasFDerivAt
  have h4 : dilate s ∘ (fun p => rescaled h (s, p)) = h ∘ dilate s :=
    funext fun p => dilate_rescaled hh h0 hd s p
  rw [h4] at h2
  have h5 := congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ => L v) (h2.unique h3)
  refine mul_left_cancel₀ (pow_ne_zero 2 hs) ?_
  rw [← radialForm_dilate, dilate_rescaled hh h0 hd]
  refine (congrArg (radialForm C _) h5).trans ((hR (dilate s v)).trans ?_)
  rw [radialForm_dilate]
  ring

/-- The form is continuous. -/
theorem continuous_radialForm (C : ℝ) : Continuous fun q : (ℝ × ℂ) × (ℝ × ℂ) =>
    radialForm C q.1 q.2 := by
  unfold radialForm
  fun_prop

/-- The map at the parameter zero keeps the contact structure. -/
theorem radialForm_rescaled_zero (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (hd : ∀ z, (fderiv ℝ h 0 (0, z)).1 = 0) {C C' : ℝ} {R : ℝ × ℂ → ℝ} (hRc : ContinuousAt R 0)
    (hR : ∀ᶠ x in 𝓝 0, ∀ v, radialForm C (h x) (fderiv ℝ h x v) = R x * radialForm C' x v)
    (p v : ℝ × ℂ) :
    radialForm C (rescaled h (0, p)) (fderiv ℝ (fun p => rescaled h (0, p)) p v) =
      R 0 * radialForm C' p v := by
  have hdc : Continuous fun s : ℝ => dilate s p :=
    (contDiff_dilate contDiff_id contDiff_const).continuous
  have hd0 : dilate 0 p = 0 := by simp [dilate_apply]
  have hK := contDiff_rescaled hh
  have hK' : Continuous fun s : ℝ => fderiv ℝ (rescaled h) (s, p) (0, v) :=
    ((hK.continuous_fderiv (by simp)).comp (Continuous.prodMk_left p)).clm_apply continuous_const
  have h1 : Tendsto (fun s : ℝ => radialForm C (rescaled h (s, p))
      (fderiv ℝ (fun p => rescaled h (s, p)) p v)) (𝓝[≠] 0)
      (𝓝 (radialForm C (rescaled h (0, p)) (fderiv ℝ (fun p => rescaled h (0, p)) p v))) := by
    simp only [fderiv_rescaled hh]
    exact (((continuous_radialForm C).comp ((hK.continuous.comp
      (Continuous.prodMk_left p)).prodMk hK')).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => R (dilate s p) * radialForm C' p v) (𝓝[≠] 0)
      (𝓝 (R 0 * radialForm C' p v)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Tendsto.mul_const _ ?_
    have h3 := hdc.tendsto 0
    rw [hd0] at h3
    exact hRc.tendsto.comp h3
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  have h3 := hdc.tendsto 0
  rw [hd0] at h3
  filter_upwards [(h3.eventually hR).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with s hs hs0
  exact radialForm_rescaled hh h0 hd hs0 hs v

/-- At the parameter zero the map is linear in the plane and a multiple in the line. -/
theorem rescaled_zero (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (hd : ∀ z, (fderiv ℝ h 0 (0, z)).1 = 0) {C C' : ℝ} (hC : 0 < C) {R : ℝ × ℂ → ℝ}
    (hRc : ContinuousAt R 0)
    (hR : ∀ᶠ x in 𝓝 0, ∀ v, radialForm C (h x) (fderiv ℝ h x v) = R x * radialForm C' x v) :
    ∃ A : ℂ →L[ℝ] ℂ, planeDet A = R 0 ∧ ∀ p : ℝ × ℂ,
      rescaled h (0, p) = (R 0 * C' / C * p.1, A p.2) := by
  let J := ContinuousLinearMap.inr ℝ ℝ ℂ
  let a : ℝ := fderiv ℝ (fun p => (h p).1) 0 (1, 0)
  let D := fderiv ℝ (Hadamard.meanFDeriv fun p => (h p).1) 0
  let Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (ContinuousLinearMap.precomp ℝ J).comp (D.comp J)
  let A : ℂ →L[ℝ] ℂ := (fderiv ℝ (fun p => (h p).2) 0).comp J
  have hK : ∀ p : ℝ × ℂ, rescaled h (0, p) = (a * p.1 + Q p.2 p.2, A p.2) := fun p => by
    have h1 : dilate 0 p = 0 := by simp [dilate_apply]
    have h2 : (p.1, (0 : ℂ)) = p.1 • ((1 : ℝ), (0 : ℂ)) := by simp
    simp only [rescaled, h1, Hadamard.meanFDeriv_zero, zero_mul, h2, map_smul, smul_eq_mul]
    rw [mul_comm]
    rfl
  have hKd : ∀ p v : ℝ × ℂ, fderiv ℝ (fun p => rescaled h (0, p)) p v =
      (a * v.1 + (Q p.2 v.2 + Q v.2 p.2), A v.2) := fun p v => by
    simp only [hK]
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => Q p.2 p.2)
        ((Q p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
          (Q.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).flip p.2) p :=
      (Q.hasFDerivAt.comp p hasFDerivAt_snd).clm_apply hasFDerivAt_snd
    exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ => L v)
      (((hasFDerivAt_fst.const_mul a).add h1).prodMk (A.hasFDerivAt.comp p hasFDerivAt_snd)).fderiv
  have key : ∀ p v : ℝ × ℂ, C * (a * v.1 + (Q p.2 v.2 + Q v.2 p.2)) +
      planeDet A * (p.2.re * v.2.im - p.2.im * v.2.re) =
        R 0 * (C' * v.1 + (p.2.re * v.2.im - p.2.im * v.2.re)) := fun p v => by
    have h1 := radialForm_rescaled_zero hh h0 hd hRc hR p v
    rw [hKd, hK] at h1
    rw [← planeDet_mul]
    exact h1
  have k1 : C * a = R 0 * C' := by simpa using key 0 (1, 0)
  have k2 := key (0, 1) (0, I)
  have k3 := key (0, I) (0, 1)
  simp at k2 k3
  have hA : planeDet A = R 0 := by linarith
  refine ⟨A, hA, fun p => ?_⟩
  rw [hK]
  refine Prod.ext ?_ rfl
  have k4 := key (0, p.2) (0, p.2)
  simp only [mul_zero, zero_add, hA] at k4
  have k5 : Q p.2 p.2 = 0 := by
    have : C * (Q p.2 p.2 + Q p.2 p.2) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hC.ne'
    linarith
  show a * p.1 + Q p.2 p.2 = R 0 * C' / C * p.1
  rw [k5, ← k1]
  field_simp
  ring

/-- A linear map of the plane, extended to the line by its determinant. -/
def extend (B : ℂ →L[ℝ] ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (planeDet B • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (B.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

/-- An extended linear map multiplies the form by the determinant. -/
theorem radialForm_extend (C : ℝ) (B : ℂ →L[ℝ] ℂ) (p v : ℝ × ℂ) :
    radialForm C (extend B p) (extend B v) = planeDet B * radialForm C p v := by
  have h1 : extend B p = (planeDet B * p.1, B p.2) := rfl
  have h2 : extend B v = (planeDet B * v.1, B v.2) := rfl
  rw [h1, h2, radialForm, planeDet_mul, radialForm]
  ring

/-- **A germ that keeps the contact structure `C dt + r² dθ` is joined to a rotation** by germs that
keep it. -/
theorem exists_radial_path (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0) {C C' : ℝ} (hC : 0 < C)
    (hC' : 0 < C') (hr : ∀ᶠ x in 𝓝 0, ∃ r : ℝ, 0 < r ∧ ∀ v,
      radialForm C (h x) (fderiv ℝ h x v) = r * radialForm C' x v) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ P : ℝ × (ℝ × ℂ) → ℝ × ℂ, ContDiff ℝ ∞ P ∧ (∀ s, P (s, 0) = 0) ∧ (∀ p, P (0, p) = h p) ∧
      (∀ p, P (1, p) = (C' / C * p.1, ζ * p.2)) ∧
      ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}), ∃ r : ℝ, 0 < r ∧ ∀ v,
        radialForm C (P q) (fderiv ℝ (fun p => P (q.1, p)) q.2 v) = r * radialForm C' q.2 v := by
  let R : ℝ × ℂ → ℝ := fun x => radialForm C (h x) (fderiv ℝ h x (1, 0)) / C'
  have hRc : Continuous R := ((continuous_radialForm C).comp (hh.continuous.prodMk
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const))).div_const C'
  have hR : ∀ᶠ x in 𝓝 0, 0 < R x ∧ ∀ v,
      radialForm C (h x) (fderiv ℝ h x v) = R x * radialForm C' x v := by
    filter_upwards [hr] with x ⟨r, hr0, hr⟩
    have h1 : R x = r := by
      simp only [R, hr]
      simp [radialForm, hC'.ne']
    rw [h1]
    exact ⟨hr0, hr⟩
  have hR0 := hR.self_of_nhds
  have hd : ∀ z, (fderiv ℝ h 0 (0, z)).1 = 0 := fun z => by
    have h1 := hR0.2 (0, z)
    rw [h0] at h1
    simp [radialForm] at h1
    exact h1.resolve_left hC.ne'
  obtain ⟨A, hA, hK⟩ := rescaled_zero (C' := C') hh h0 hd hC hRc.continuousAt
    (hR.mono fun x hx => hx.2)
  have hK0 : ∀ s, rescaled h (s, 0) = 0 := fun s => by
    simp [rescaled, Prod.mk_zero_zero]
  have hK1 : ∀ p, rescaled h (1, p) = h p := fun p => by
    have h1 : ∀ q, dilate 1 q = q := fun q => by simp [dilate_apply]
    have h2 := dilate_rescaled hh h0 hd 1 p
    rwa [h1, h1] at h2
  -- a path of linear maps from the map that turns the linear part into the rotation
  let Ae := A.toContinuousLinearEquivOfDetNeZero (by
    show LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≠ 0
    rw [← planeDet_eq, hA]
    exact hR0.1.ne')
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ ζ).comp (Ae.symm : ℂ →L[ℝ] ℂ)
  have hLA : ∀ z, L (A z) = ζ * z := fun z => congrArg (ζ * ·) (Ae.symm_apply_apply z)
  have hL : planeDet L * R 0 = 1 := by
    have h1 : normSq ζ = 1 := by rw [normSq_eq_norm_sq, hζ, one_pow]
    rw [normSq_apply] at h1
    rw [← hA, planeDet.eq_1 A, ← planeDet_mul, hLA, hLA]
    simp
    linarith
  obtain ⟨B, hB, hBs, hB0, hB1⟩ := Surface.Plane.exists_linear_family L (by
    rw [← planeDet_eq]
    exact pos_of_mul_pos_left (hL.symm ▸ one_pos) hR0.1.le)
  have hBd : ∀ s, 0 < planeDet (B s) := fun s => planeDet_eq (B s) ▸ hB s
  refine ⟨fun q => extend (B (1 - q.1)) (rescaled h (1 - q.1, q.2)), ?_, fun s => ?_, fun p => ?_,
    fun p => ?_, ?_⟩
  · have h1 : ∀ z : ℂ, ContDiff ℝ ∞ fun s => B s z := fun z =>
      hBs.comp (contDiff_id.prodMk contDiff_const)
    have h2 : ContDiff ℝ ∞ fun s => planeDet (B s) :=
      ((reCLM.contDiff.comp (h1 1)).mul (imCLM.contDiff.comp (h1 I))).sub
        ((imCLM.contDiff.comp (h1 1)).mul (reCLM.contDiff.comp (h1 I)))
    have h3 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => 1 - q.1 := contDiff_const.sub contDiff_fst
    have h4 := (contDiff_rescaled hh).comp (h3.prodMk contDiff_snd)
    exact ((h2.comp h3).mul (contDiff_fst.comp h4)).prodMk
      (hBs.comp (h3.prodMk (contDiff_snd.comp h4)))
  · simp only [hK0, map_zero]
  · simp only [sub_zero, hK1, hB1]
    simp [extend, planeDet]
  · simp only [sub_self, hK, hB0]
    refine Prod.ext ?_ (hLA _)
    show planeDet L * (R 0 * C' / C * p.1) = C' / C * p.1
    linear_combination C' / C * p.1 * hL
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => dilate (1 - q.1) q.2 :=
      contDiff_dilate (contDiff_const.sub contDiff_fst) contDiff_snd
    have h2 : ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}), 0 < R (dilate (1 - q.1) q.2) ∧
        ∀ v, radialForm C (h (dilate (1 - q.1) q.2)) (fderiv ℝ h (dilate (1 - q.1) q.2) v) =
          R (dilate (1 - q.1) q.2) * radialForm C' (dilate (1 - q.1) q.2) v := by
      refine eventually_nhdsSet_iff_forall.2 ?_
      rintro ⟨s, p⟩ ⟨-, rfl⟩
      have h3 := (h1.continuous.tendsto (s, (0 : ℝ × ℂ)))
      rw [show dilate (1 - s) (0 : ℝ × ℂ) = 0 from map_zero _] at h3
      exact h3.eventually hR
    filter_upwards [h2] with q hq
    refine ⟨planeDet (B (1 - q.1)) * R (dilate (1 - q.1) q.2), mul_pos (hBd _) hq.1, fun v => ?_⟩
    have h3 : radialForm C (rescaled h (1 - q.1, q.2))
        (fderiv ℝ (fun p => rescaled h (1 - q.1, p)) q.2 v) =
          R (dilate (1 - q.1) q.2) * radialForm C' q.2 v := by
      by_cases hs : 1 - q.1 = 0
      · rw [hs, show dilate 0 q.2 = 0 by simp [dilate_apply]]
        exact radialForm_rescaled_zero hh h0 hd hRc.continuousAt (hR.mono fun x hx => hx.2) q.2 v
      · exact radialForm_rescaled hh h0 hd hs hq.2 v
    have h4 := ((extend (B (1 - q.1))).hasFDerivAt.comp q.2 ((((contDiff_rescaled hh).comp
      (contDiff_prodMk_right (1 - q.1))).differentiable (by simp) q.2).hasFDerivAt)).fderiv
    rw [mul_assoc, ← h3, ← radialForm_extend]
    exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ => radialForm C _ (L v)) h4

end

end FurtherProofs.ContactClass
