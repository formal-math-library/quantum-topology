/-
Closed forms on the product of a circle and a surface of genus two which are not exact.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.FlatGauge

/-!
# Closed forms on the product of a circle and a surface of genus two

A connection with parallel frames on the two sheets is flat.  The derivatives of the angles which
grow along one of the two loops of the upper sheet, in the direction of the holonomy of the circle,
are closed forms, and no combination of them is exact.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_closedForm`
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold NormedSpace FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- A connection with a parallel frame is flat. -/
theorem IsFrameAlong.formCurvature_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : F → F →L[ℝ] ℍ[ℝ]} {g : F → ℍ[ℝ]} {W : Set F}
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ F) α W g) (hα : IsConnectionOn α W) (hW : IsOpen W)
    {x : F} (hx : x ∈ W) (v w : F) : formCurvature α x v w = 0 := by
  have hg2 : ContDiffAt ℝ 2 g x :=
    (hg.contDiffOn.contDiffAt (hW.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  have hα1 : ContDiffAt ℝ 1 α x := (hα.contDiffOn.contDiffAt (hW.mem_nhds hx)).of_le (by simp)
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_eq_one x hx])
  have h0 : gaugeForm g α =ᶠ[𝓝 x] fun _ => 0 := (hW.eventually_mem hx).mono fun y hy =>
    ContinuousLinearMap.ext fun s => hg.gaugeForm_eq_zero hy s
  have h1 := formCurvature_gaugeForm hg2 hg0 hα1 v w
  rw [formCurvature, h0.fderiv_eq, h0.eq_of_nhds] at h1
  simpa [hg0, Ring.lie_def] using h1.symm

/-- The square roots of `-1` as rotations. -/
theorem exp_two_pi_smul {T : ℍ[ℝ]} (hT : T * T = -1) : exp ((2 * Real.pi) • T) = 1 := by
  have h0 := Quaternion.re_eq_zero_of_mul_self hT
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [h0]), norm_smul, norm_eq_one_of_mul_eq hT, mul_one,
    Real.norm_of_nonneg Real.two_pi_pos.le, Real.cos_two_pi, Real.sin_two_pi]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low p : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {A B : ι → N → ℍ[ℝ]} {x : ℝ × ℂ}

/-- The covariant derivative of a function in coordinates. -/
theorem formPullback_covDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P → N}
    {y : P} {f : N → ℍ[ℝ]} (hp : MDifferentiableAt 𝓘(ℝ, P) I p y)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f (p y)) (v : P) :
    formPullback he p (covDeriv e A f) y v =
      fderiv ℝ (f ∘ p) y v + ⁅formPullback he p A y v, f (p y)⁆ := by
  have h := mfderiv_comp y hf hp
  rw [mfderiv_eq_fderiv] at h
  have h1 : fderiv ℝ (f ∘ p) y v =
      ∑ i, he.coeff i (p y) (mfderiv 𝓘(ℝ, P) I p y v) • frameDeriv e i f (p y) := by
    refine (DFunLike.congr_fun h v).trans ?_
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (p y)) (eq_sum_coeff he _)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  simp only [formPullback_apply, covDeriv, smul_add, Finset.sum_add_distrib, Ring.lie_def,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
    Finset.sum_sub_distrib]

/-- A connection with parallel frames on the two sheets is flat. -/
theorem IsGenusTwoNeck.curvature_eq_zero [BoundarylessManifold I N]
    (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q) (hB : IsConnection I q B)
    {g g' : ℝ × ℂ → ℍ[ℝ]}
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he up B) sheet g)
    (hg' : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he low B) sheet g')
    (i j : ι) (y : N) : curvature he B i j y = 0 := by
  have key : ∀ {p : ℝ × ℂ → N} {d : Fin 3 → G} {f : ℝ × ℂ → ℍ[ℝ]} {γ : G} {x : ℝ × ℂ},
      IsSheet I d p →
      IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he p B) sheet f → x ∈ sheet →
      curvature he B i j (γ • p x) = 0 := fun {p d f γ x} hp hf hx => by
    rw [hB.isTwisted_curvature ht i j γ, curvature_eq_zero_of_formCurvature isOpen_sheet
      hp.contMDiffOn (fun i => (hB i).1) hx
      ((hp.isLocalDiffeomorphAt x hx).mfderivToContinuousLinearEquiv (by simp)).surjective
      (hf.formCurvature_eq_zero (hp.isSheetConnection ht hB).isConnectionOn isOpen_sheet hx),
      mul_zero, zero_mul]
  obtain ⟨γ, x, hx, rfl | rfl⟩ := hN.exists_eq y
  exacts [key hN.isSheet_up hg hx, key hN.isSheet_low hg' hx]

/-- The form of a gauge transformation which turns a parallel frame about an axis. -/
theorem IsSheet.formPullback_gaugeTransform_sub {T : ℍ[ℝ]} {θ : ℂ → ℝ} {u : N → ℍ[ℝ]}
    {f : ℝ × ℂ → ℍ[ℝ]} (hp : IsSheet I d p) (hB : IsConnection I q B) (hu : u ∈ gaugeGroup I q)
    (hf : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he p B) sheet f)
    (hf' : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ))
      (turnedForm (formPullback he p B) f T θ) sheet fun x => f x * exp (θ x.2 • T))
    (hup : ∀ x ∈ sheet, u (p x) = f x * exp (θ x.2 • T) * star (f x)) (hx : x ∈ sheet)
    (w : ℝ × ℂ) : formPullback he p (gaugeTransform e u B - B) x w =
      fderiv ℝ θ x.2 w.2 • (f x * T * (f x)⁻¹) := by
  have hi : IsIntertwiner (turnedForm (formPullback he p B) f T θ) (formPullback he p B) sheet
      (u ∘ p) := (hf'.isIntertwiner isOpen_sheet hf fun x _ w =>
    re_formPullback (fun i => (hB i).2.1) w).congr isOpen_sheet hup
  have h1 := DFunLike.congr_fun (hi.gaugeForm_eq hx (ne_zero_of_mem_gaugeGroup hu _)) w
  have h2 : formPullback he p (gaugeTransform e u B - B) x w =
      formPullback he p (gaugeTransform e u B) x w - formPullback he p B x w := by
    simp only [formPullback_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [h2, formPullback_gaugeTransform
    ((hp.contMDiffOn.contMDiffAt (isOpen_sheet.mem_nhds hx)).mdifferentiableAt (by simp))
    (hu.1.mdifferentiable (by simp) _), ← h1]
  obtain ⟨hf0, h5⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1
    ((hf'.norm_eq_one x hx).trans_ne one_ne_zero))
  have h3 : star (f x) = (f x)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hf.norm_eq_one x hx]
    simp)
  have h4 : exp (θ x.2 • T) * T = T * exp (θ x.2 • T) :=
    (((Commute.refl T).smul_right (θ x.2)).exp_right).eq.symm
  rw [gaugeForm_apply, gaugeForm_apply, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub]
  simp only [turnedForm, sub_apply, sub_sub_cancel, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Function.comp_apply, hup x hx,
    h3, mul_smul_comm, smul_mul_assoc, mul_inv_rev, inv_inv]
  refine congrArg _ ?_
  simp only [mul_assoc, inv_mul_cancel_left₀ hf0]
  rw [← mul_assoc T, ← h4, mul_assoc, inv_mul_cancel_left₀ h5]

/-- A function in a parallel frame. -/
theorem IsFrameAlong.fderiv_star_mul_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : F → F →L[ℝ] ℍ[ℝ]} {g k : F → ℍ[ℝ]} {W : Set F}
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ F) α W g) (hα : IsConnectionOn α W) (hW : IsOpen W)
    {x : F} (hk : DifferentiableAt ℝ k x) (hx : x ∈ W) :
    ∃ D : F →L[ℝ] ℍ[ℝ], HasFDerivAt (fun y => star (g y) * k y * g y) D x ∧
      ∀ w, D w = star (g x) * (fderiv ℝ k x w + ⁅α x w, k x⁆) * g x := by
  have h1 : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hg.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, ((conjugation.hasFDerivAt.comp x h1).mul' hk.hasFDerivAt).mul' h1, fun w => ?_⟩
  have h2 := hg.fderiv_eq x w hx
  have h3 : star (α x w) = -α x w := Quaternion.star_eq_neg.2 (hα.re x w hx)
  rw [ContinuousLinearMap.id_apply] at h2
  simp only [h2, h3, add_apply, smul_apply, ContinuousLinearMap.comp_apply, conjugation_apply,
    star_neg, star_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul,
    Function.comp_apply, Pi.mul_apply, Ring.lie_def]
  noncomm_ring

variable [BoundarylessManifold I N] {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

/-- **Closed forms from angles** on the upper sheet. -/
theorem IsNeckFrame.exists_closedForm (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hB : IsConnection I q B) (h : IsNeckFrame he q d d' up low B s g g')
    {a b : ℝ} (ha : exp (a • (q (d 0))⁻¹) = 1) (hb : exp (b • (q (d 0))⁻¹) = 1) :
    ∃ v : ι → N → ℍ[ℝ], IsConnection I q v ∧ (∀ i j y, covExtDeriv he B v i j y = 0) ∧
      ∀ x ∈ sheet, ∀ w, formPullback he up v x w =
        fderiv ℝ (upperAngle a b) x.2 w.2 • (g x * (q (d 0))⁻¹ * (g x)⁻¹) := by
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  have key : ∀ {p : ℍ[ℝ]} {a : ℝ} (s : ℤ), p = 1 ∨ p = -1 → exp (a • (q (d 0))⁻¹) = 1 → ∀ r : ℝ,
      s • p⁻¹ * exp ((r + a) • (q (d 0))⁻¹) = exp (r • (q (d 0))⁻¹) * s • p⁻¹ :=
    fun {p a} s hp ha r => by
      rw [add_smul, exp_add_of_commute (((Commute.refl _).smul_left r).smul_right a), ha, mul_one]
      rcases hp with rfl | rfl <;> simp [(Int.cast_commute s _).eq]
  obtain ⟨h1, h2⟩ := (IsFlatFrame.mk h.up h.low h.ring).turn hN ht hq (key _ hq.up_one ha)
    (key _ hq.up_I hb)
  obtain ⟨u, hu, hu1, hu2⟩ := hN.exists_mem_gaugeGroup_eq ht h1 h2
    (fun t z hz => by simp only [h.ring t z hz, ringAngle_ringInversion hz]) h.up h.low h.ring
  have hv := (hB.gaugeTransform ht he hu).sub hB
  refine ⟨gaugeTransform e u B - B, hv, fun i j y => ?_, fun x hx =>
    hN.isSheet_up.formPullback_gaugeTransform_sub hB hu h.up.isFrameAlong h1.isFrameAlong hu1 hx⟩
  have hflat := hN.curvature_eq_zero ht hB h.up.isFrameAlong h.low.isFrameAlong
  have hd : ∀ {A : ι → N → ℍ[ℝ]}, IsConnection I q A → ∀ k,
      MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) y := fun hA k => (hA k).1.mdifferentiable (by simp) y
  have hl : ⁅(gaugeTransform e u B - B) i y, (gaugeTransform e u B - B) j y⁆ = 0 := by
    have key : ∀ {p : ℝ × ℂ → N} {d : Fin 3 → G} {γ : G} {x : ℝ × ℂ} {n : ℍ[ℝ]} {θ : ℂ → ℝ},
        IsSheet I d p → x ∈ sheet → (∀ w, formPullback he p (gaugeTransform e u B - B) x w =
          fderiv ℝ θ x.2 w.2 • n) → ⁅(gaugeTransform e u B - B) i (γ • p x),
            (gaugeTransform e u B - B) j (γ • p x)⁆ = 0 := fun {p d γ x n θ} hp hx hn => by
      obtain ⟨v, -, hi⟩ := hp.exists_mfderiv_eq (he := he) hx i
      obtain ⟨w, -, hj⟩ := hp.exists_mfderiv_eq (he := he) hx j
      have hq0 := ht.ne_zero γ
      rw [(hv i).2.2, (hv j).2.2, ← hi (gaugeTransform e u B - B),
        ← hj (gaugeTransform e u B - B), hn, hn, Ring.lie_def]
      simp only [mul_smul_comm, smul_mul_assoc]
      rw [smul_comm, sub_self]
    obtain ⟨γ, x, hx, rfl | rfl⟩ := hN.exists_eq y
    · exact key hN.isSheet_up hx (hN.isSheet_up.formPullback_gaugeTransform_sub hB hu
        h.up.isFrameAlong h1.isFrameAlong hu1 hx)
    · exact key hN.isSheet_low hx (hN.isSheet_low.formPullback_gaugeTransform_sub hB hu
        h.low.isFrameAlong h2.isFrameAlong hu2 hx)
  have h3 := curvature_add he (hd hB) (hd hv) i j
  rw [add_sub_cancel, curvature_gaugeTransform he hu.1 (ne_zero_of_mem_gaugeGroup hu)
    (fun i => (hB i).1), hflat, hl, mul_zero, zero_mul, zero_add, add_zero] at h3
  exact h3.symm

/-- **Closed forms which are not exact.** -/
theorem IsFramedNeck.exists_closedForm {e : Fin 3 → (x : N) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {B : Fin 3 → N → ℍ[ℝ]} (hN : IsFramedNeck I e q d d' up low)
    (hB : IsConnection I q B) (h : IsNeckFrame he q d d' up low B s g g') :
    ∃ v : Fin 2 → Fin 3 → N → ℍ[ℝ], (∀ m, IsConnection I q (v m)) ∧
      (∀ m i j y, covExtDeriv he B (v m) i j y = 0) ∧
      ∀ (c : Fin 2 → ℝ) (f : N → ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ y, (f y).re = 0) →
        IsTwisted q f → (∀ i y, ∑ m, c m • v m i y = covDeriv e B f i y) → c = 0 := by
  have ht := hN.isTwist
  have hT := hN.time_inv_mul_self ht hN.toIsNeckTwist
  have h1 := exp_two_pi_smul hT
  have h0 : exp ((0 : ℝ) • (q (d 0))⁻¹) = 1 := by rw [zero_smul, exp_zero]
  obtain ⟨v, hv, hcl, hup⟩ := h.exists_closedForm hN.toIsGenusTwoNeck ht hN.toIsNeckTwist hB h1 h0
  obtain ⟨w, hw, hcl', hup'⟩ := h.exists_closedForm hN.toIsGenusTwoNeck ht hN.toIsNeckTwist hB h0 h1
  refine ⟨![v, w], Fin.forall_fin_two.2 ⟨hv, hw⟩, Fin.forall_fin_two.2 ⟨hcl, hcl'⟩,
    fun c f hf hre hft heq => ?_⟩
  -- the function in the frame
  let θ : ℂ → ℝ := fun z => c 0 * upperAngle (2 * Real.pi) 0 z + c 1 * upperAngle 0 (2 * Real.pi) z
  let F : ℝ × ℂ → ℍ[ℝ] := fun x => star (g x) * f (up x) * g x - θ x.2 • (q (d 0))⁻¹
  have hα := hN.isSheet_up.isSheetConnection (he := he) ht hB
  have hF : ∀ x ∈ sheet, HasFDerivAt F (0 : ℝ × ℂ →L[ℝ] ℍ[ℝ]) x := fun x hx => by
    have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I up x :=
      (hN.isSheet_up.contMDiffOn.contMDiffAt (isOpen_sheet.mem_nhds hx)).mdifferentiableAt (by simp)
    have hf1 := hf.mdifferentiable (by simp) (up x)
    obtain ⟨D, hD, hDw⟩ := h.up.isFrameAlong.fderiv_star_mul_mul hα.isConnectionOn isOpen_sheet
      (hf1.comp x hp).differentiableAt hx
    have h2 : ∀ a b, HasFDerivAt (fun x : ℝ × ℂ => upperAngle a b x.2)
        ((fderiv ℝ (upperAngle a b) x.2).comp (.snd ℝ ℝ ℂ)) x := fun a b =>
      (contDiff_upperAngle.differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd
    refine (hD.sub ((((h2 _ _).const_mul (c 0)).add ((h2 _ _).const_mul (c 1))).smul_const
      (q (d 0))⁻¹)).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    have h3 : formPullback he up (covDeriv e B f) x z =
        c 0 • formPullback he up v x z + c 1 • formPullback he up w x z := by
      simp only [formPullback_apply, ← heq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm (c _)]
    rw [formPullback_covDeriv hp hf1, hup x hx, hup' x hx] at h3
    have h4 := h.up.isFrameAlong.norm_eq_one x hx
    have h5 : star (g x) * g x = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h4]
      simp
    have h6 : star (g x) * (g x * (q (d 0))⁻¹ * (g x)⁻¹) * g x = (q (d 0))⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, h5, one_mul, mul_assoc,
        inv_mul_cancel₀ (right_ne_zero_of_mul_eq_one h5), mul_one]
    refine sub_eq_zero.2 ((hDw z).trans
      ((congrArg (fun a => star (g x) * a * g x) h3).trans ?_))
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h6]
    simp [smul_smul, add_smul]
  have hc : ∀ x ∈ sheet, ∀ y ∈ sheet, F x = F y := fun x hx y hy =>
    isOpen_sheet.is_const_of_fderiv_eq_zero isPreconnected_sheet
      (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hF x hx).fderiv)
      hx hy
  have hx0 := mem_sheet_of_mem_gluingRing sheetCenter_mem_gluingRing 0
  have hper : ∀ {γ : G} {σ : ℤˣ} {a b : ℍ[ℝ]} {y y' : N}, q γ = 1 ∨ q γ = -1 → y' = γ • y →
      b = q γ * a * ((σ : ℤ) • (q γ)⁻¹) → star b * f y' * b = star a * f y * a :=
    fun {γ σ a b y y'} hγ hy hb => by
      rw [hb, hy, hft]
      rcases hγ with h2 | h2 <;> rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [h2]
  have h2 := hc _ (add_one_mem_sheet.2 hx0) _ hx0
  have h3 := hc _ (add_I_mem_sheet.2 hx0) _ hx0
  have hT0 : (q (d 0))⁻¹ ≠ 0 := inv_ne_zero (ht.ne_zero _)
  simp only [F] at h2 h3
  rw [hper hN.up_one (hN.isSheet_up.add_one _ hx0) (h.up.add_one _ hx0), sub_right_inj] at h2
  rw [hper hN.up_I (hN.isSheet_up.add_I _ hx0) (h.up.add_I _ hx0), sub_right_inj] at h3
  have h4 := smul_left_injective ℝ hT0 h2
  have h5 := smul_left_injective ℝ hT0 h3
  simp only [θ, Prod.snd_add, upperAngle_add_one, upperAngle_add_I] at h4 h5
  have hpi := Real.two_pi_pos.ne'
  funext m
  fin_cases m
  exacts [(mul_eq_zero.1 (by linear_combination h4 : c 0 * (2 * Real.pi) = 0)).resolve_right hpi,
    (mul_eq_zero.1 (by linear_combination h5 : c 1 * (2 * Real.pi) = 0)).resolve_right hpi]

end FurtherProofs.PropertyP
