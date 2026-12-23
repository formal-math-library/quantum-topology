/-
Gauge transformations between the flat connections on the product of a circle and a surface of
genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Classes
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.FlatFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.RingAngle

/-!
# Flat connections of the same sign

Two flat connections on the product of a circle and a surface of genus two, for which the holonomy
of the quiet direction of the lower sheet has the same sign, differ by a gauge transformation and a
form with values in a line at each point.

## Main results

* `FurtherProofs.PropertyP.IsFlatFrame.exists_gaugeTransform_eq`
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold NormedSpace FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Exponential

variable {T U : ℍ[ℝ]}

/-- A unit quaternion which commutes with a square root `T` of `-1` is the exponential of a multiple
of `T`. -/
theorem exists_exp_smul_eq (hT : T * T = -1) (hU : ‖U‖ = 1) (h : T * U = U * T) :
    ∃ a : ℝ, exp (a • T) = U := by
  obtain ⟨r, hr⟩ := exists_eq_add_smul_of_commute hT h
  have hT1 := norm_eq_one_of_mul_eq hT
  have hT0 := Quaternion.re_eq_zero_of_mul_self hT
  have hn : U.re ^ 2 + r ^ 2 = 1 := by
    have h1 := sq_re_add_sq_norm_im U
    have h2 : U.im = r • T := by
      have h3 := congrArg (fun z : ℍ[ℝ] => z.im) hr
      simpa [eq_im hT0] using h3
    rwa [h2, norm_smul, hT1, mul_one, Real.norm_eq_abs, sq_abs, hU, one_pow] at h1
  let z : ℂ := ⟨U.re, r⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz])
  refine ⟨z.arg, ?_⟩
  have h1 : Real.sin ‖z.arg • T‖ / ‖z.arg • T‖ * z.arg = Real.sin z.arg := by
    rw [norm_smul, hT1, mul_one, Real.norm_eq_abs]
    rcases abs_cases z.arg with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2]
    · rcases eq_or_ne z.arg 0 with h3 | h3
      · simp [h3]
      · rw [div_mul_cancel₀ _ h3]
    · rcases eq_or_ne z.arg 0 with h3 | h3
      · simp [h3]
      · rw [Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ h3]
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [hT0]), smul_smul, h1, norm_smul, hT1, mul_one,
    Real.norm_eq_abs, Real.cos_abs, Complex.cos_arg hz0, Complex.sin_arg, hz, div_one, div_one]
  exact hr.symm

/-- The exponentials of multiples of a quaternion have norm one if its real part vanishes. -/
theorem norm_exp_smul (hT : T.re = 0) (r : ℝ) : ‖exp (r • T)‖ = 1 := by
  rw [Quaternion.norm_exp, Quaternion.re_smul, hT, smul_zero, exp_zero, norm_one]

end Exponential

section Sheet

variable {q h h' : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]} {T : ℍ[ℝ]}
  {θ : ℂ → ℝ} {x : ℝ × ℂ}

variable (α g T θ) in
/-- The form for which a frame that is turned by an angle about an axis is parallel. -/
def turnedForm (x : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℍ[ℝ] :=
  α x - ((fderiv ℝ θ x.2).comp (.snd ℝ ℝ ℂ)).smulRight (g x * T * (g x)⁻¹)

/-- **Turned frames.** -/
theorem IsGlobalFrame.turn (hg : IsGlobalFrame q α h g) (hT : T.re = 0)
    (hθ : ContDiffOn ℝ ∞ θ holedPlane) (h0 : ∀ z, h 0 * exp (θ z • T) = exp (θ z • T) * h' 0)
    (h1 : ∀ z, h 1 * exp (θ (z + 1) • T) = exp (θ z • T) * h' 1)
    (h2 : ∀ z, h 2 * exp (θ (z + Complex.I) • T) = exp (θ z • T) * h' 2) :
    IsGlobalFrame q (turnedForm α g T θ) h' fun x => g x * exp (θ x.2 • T) := by
  have hs : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => θ x.2) sheet :=
    hθ.comp contDiff_snd.contDiffOn fun x hx => hx
  have he : ContDiff ℝ ∞ fun r : ℝ => exp (r • T) :=
    (contDiff_iff_contDiffAt.2 fun y => (exp_analytic y).contDiffAt).comp
      (contDiff_id.smul contDiff_const)
  refine ⟨⟨hg.isFrameAlong.contDiffOn.mul (he.comp_contDiffOn hs), fun x hx => ?_,
    fun x v hx => ?_⟩, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [norm_mul, hg.isFrameAlong.norm_eq_one x hx, norm_exp_smul hT, one_mul]
  · have h3 : HasFDerivAt θ (fderiv ℝ θ x.2) x.2 :=
      ((hθ.contDiffAt (isOpen_holedPlane.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h4 := (hasDerivAt_exp_smul_const T (θ x.2)).hasFDerivAt.comp x
      (h3.comp x hasFDerivAt_snd)
    have h5 : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg.isFrameAlong.contDiffOn.contDiffAt (isOpen_sheet.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt
    have h6 : fderiv ℝ g x v = -(α x v * g x) := hg.isFrameAlong.fderiv_eq x v hx
    have h7 : fderiv ℝ (fun x => g x * exp (θ x.2 • T)) x = _ := (h5.mul' h4).fderiv
    have h8 : exp (θ x.2 • T) * T = T * exp (θ x.2 • T) :=
      (((Commute.refl T).smul_right (θ x.2)).exp_right).eq.symm
    have h9 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one x hx])
    rw [h7]
    simp only [turnedForm, ContinuousLinearMap.id_apply, add_apply, smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, h6, sub_apply, h8, sub_mul, smul_mul_assoc, mul_smul_comm, neg_sub,
      mul_assoc, inv_mul_cancel_left₀ h9, neg_mul, ← sub_eq_add_neg]
  · rw [hg.add_time x hx]
    simp [mul_assoc, h0]
  · rw [hg.add_one x hx]
    simp [mul_assoc, h1]
  · rw [hg.add_I x hx]
    simp [mul_assoc, h2]

end Sheet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low p : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- A gauge transformation which carries a turned frame of one connection to a frame of another one
changes the connection along an axis. -/
theorem IsSheet.exists_gaugeTransform_eq {A B : ι → N → ℍ[ℝ]} {T : ℍ[ℝ]} {θ : ℂ → ℝ} {u : N → ℍ[ℝ]}
    {f : ℝ × ℂ → ℍ[ℝ]} {x : ℝ × ℂ} (hp : IsSheet I d p) (hu : u ∈ gaugeGroup I q)
    (hi : IsIntertwiner (turnedForm (formPullback he p A) f T θ) (formPullback he p B) sheet
      (u ∘ p)) (hx : x ∈ sheet) :
    ∃ n : ℍ[ℝ], ∀ i, ∃ r : ℝ, gaugeTransform e u A i (p x) = B i (p x) + r • n := by
  refine ⟨(u (p x))⁻¹ * (f x * T * (f x)⁻¹) * u (p x), fun i => ?_⟩
  obtain ⟨v, -, hv⟩ := hp.exists_mfderiv_eq (he := he) hx i
  refine ⟨fderiv ℝ θ x.2 v.2, ?_⟩
  rw [← hv (gaugeTransform e u A), ← hv B, formPullback_gaugeTransform
    ((hp.contMDiffOn.contMDiffAt (isOpen_sheet.mem_nhds hx)).mdifferentiableAt (by simp))
    (hu.1.mdifferentiable (by simp) _), ← hi.gaugeForm_eq hx (ne_zero_of_mem_gaugeGroup hu _),
    gaugeForm_apply, gaugeForm_apply]
  simp only [turnedForm, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Function.comp_apply, mul_sub,
    sub_mul, mul_smul_comm, smul_mul_assoc]
  abel

variable {A B : ι → N → ℍ[ℝ]} {s : ℤ} {U V U' V' : ℍ[ℝ]} {g g' k k' : ℝ × ℂ → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [Fintype ι] in
/-- The holonomy of the circle is a square root of `-1`. -/
theorem IsGenusTwoNeck.time_inv_mul_self (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') : (q (d 0))⁻¹ * (q (d 0))⁻¹ = -1 := by
  rw [hN.time_eq fun g x => ht.eq_one_of_smul_eq g x, ← mul_inv_rev,
    mul_self_eq_neg_one_of_anticommute (ht.norm_eq_one _) (ht.ne_zero _) hq.anticommute]
  simp

/-- **Turned frames** on the two sheets. -/
theorem IsFlatFrame.turn (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d')
    (h : IsFlatFrame he q d d' up low A ![(q (d 0))⁻¹, U, V]
      ![(q (d' 0))⁻¹, s • (q (d' 1))⁻¹, (q (d' 2))⁻¹] g g') {a b : ℝ}
    (ha : ∀ r : ℝ, U * exp ((r + a) • (q (d 0))⁻¹) = exp (r • (q (d 0))⁻¹) * U')
    (hb : ∀ r : ℝ, V * exp ((r + b) • (q (d 0))⁻¹) = exp (r • (q (d 0))⁻¹) * V') :
    IsGlobalFrame (q ∘ d) (turnedForm (formPullback he up A) g (q (d 0))⁻¹ (upperAngle a b))
        ![(q (d 0))⁻¹, U', V'] (fun x => g x * exp (upperAngle a b x.2 • (q (d 0))⁻¹)) ∧
      IsGlobalFrame (q ∘ d') (turnedForm (formPullback he low A) g' (q (d 0))⁻¹ (ringAngle a b))
        ![(q (d' 0))⁻¹, s • (q (d' 1))⁻¹, (q (d' 2))⁻¹]
        fun x => g' x * exp (ringAngle a b x.2 • (q (d 0))⁻¹) := by
  have hd := hN.time_eq fun g x => ht.eq_one_of_smul_eq g x
  have hq0 := ht.ne_zero
  have hT0 := Quaternion.re_eq_zero_of_mul_self (hN.time_inv_mul_self ht hq)
  have hT2 : (q (d' 2))⁻¹ * (q (d 0))⁻¹ = -((q (d 0))⁻¹ * (q (d' 2))⁻¹) := by
    rw [hd, ← mul_inv_rev, hq.anticommute, inv_neg, mul_inv_rev]
  rw [← hd] at h ⊢
  set T := (q (d 0))⁻¹
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  have hc : ∀ {W : ℍ[ℝ]}, T * W = W * T → ∀ r : ℝ, W * exp (r • T) = exp (r • T) * W :=
    fun {W} hW r => (((show Commute T W from hW).symm.smul_right r).exp_right).eq
  have hc1 : T * s • (q (d' 1))⁻¹ = s • (q (d' 1))⁻¹ * T := by
    rw [mul_smul_comm, smul_mul_assoc]
    rcases hq.low_one with h2 | h2 <;> simp [h2]
  have hc2 : ∀ r : ℝ, (q (d' 2))⁻¹ * exp (-r • T) = exp (r • T) * (q (d' 2))⁻¹ := fun r => by
    have h2 := exp_conj' (q (d' 2))⁻¹ (r • T) (inv_ne_zero (hq0 _))
    rwa [mul_assoc, smul_mul_assoc, ← neg_eq_iff_eq_neg.2 hT2, smul_neg, ← neg_smul,
      mul_smul_comm, inv_mul_cancel_left₀ (inv_ne_zero (hq0 _)), mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (inv_ne_zero (hq0 _))] at h2
  exact ⟨h.up.turn hT0 contDiff_upperAngle.contDiffOn (fun z => hc rfl _)
    (fun z => upperAngle_add_one ▸ ha _) fun z => upperAngle_add_I ▸ hb _,
    h.low.turn hT0 contDiffOn_ringAngle (fun z => hc rfl _)
      (fun z => ringAngle_add_one (z := z) ▸ hc hc1 _) fun z => ringAngle_add_I (z := z) ▸ hc2 _⟩

variable [BoundarylessManifold I N]

/-- **Flat connections of the same sign** differ by a gauge transformation and a form with values in
lines. -/
theorem IsFlatFrame.exists_gaugeTransform_eq (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hU : (q (d 0))⁻¹ * U = U * (q (d 0))⁻¹) (hV : (q (d 0))⁻¹ * V = V * (q (d 0))⁻¹)
    (hU' : (q (d 0))⁻¹ * U' = U' * (q (d 0))⁻¹) (hV' : (q (d 0))⁻¹ * V' = V' * (q (d 0))⁻¹)
    (h : IsFlatFrame he q d d' up low A ![(q (d 0))⁻¹, U, V]
      ![(q (d' 0))⁻¹, s • (q (d' 1))⁻¹, (q (d' 2))⁻¹] g g')
    (h' : IsFlatFrame he q d d' up low B ![(q (d 0))⁻¹, U', V']
      ![(q (d' 0))⁻¹, s • (q (d' 1))⁻¹, (q (d' 2))⁻¹] k k') :
    ∃ u ∈ gaugeGroup I q, ∀ y, ∃ n : ℍ[ℝ], ∀ i, ∃ r : ℝ,
      gaugeTransform e u A i y = B i y + r • n := by
  have hT := hN.time_inv_mul_self ht hq
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  -- the angles
  have hab : ∀ {W W' : ℍ[ℝ]}, (q (d 0))⁻¹ * W = W * (q (d 0))⁻¹ →
      (q (d 0))⁻¹ * W' = W' * (q (d 0))⁻¹ → ‖W‖ = 1 → ‖W'‖ = 1 → ∃ a : ℝ, ∀ r : ℝ,
      W * exp ((r + a) • (q (d 0))⁻¹) = exp (r • (q (d 0))⁻¹) * W' := fun {W W'} hW hW' hn hn' => by
    have hW0 : W ≠ 0 := norm_ne_zero_iff.1 (by simp [hn])
    have hW1 : Commute (q (d 0))⁻¹ W := hW
    obtain ⟨a, ha⟩ := exists_exp_smul_eq (U := W⁻¹ * W') hT (by simp [hn, hn'])
      (hW1.inv_right₀.mul_right hW').eq
    refine ⟨a, fun r => ?_⟩
    rw [add_smul, exp_add_of_commute (((Commute.refl _).smul_left r).smul_right a), ha, ← mul_assoc,
      ((hW1.symm.smul_right r).exp_right).eq, mul_assoc, mul_inv_cancel_left₀ hW0]
  have hn := fun {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {h : Fin 3 → ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]}
    (hg : IsGlobalFrame (q ∘ d) α h g) => hg.norm_holonomy fun i => ht.norm_eq_one (d i)
  obtain ⟨a, ha⟩ := hab hU hU' (hn h.up 1) (hn h'.up 1)
  obtain ⟨b, hb⟩ := hab hV hV' (hn h.up 2) (hn h'.up 2)
  obtain ⟨h1, h2⟩ := h.turn hN ht hq ha hb
  obtain ⟨u, hu, hi, hi'⟩ := hN.exists_mem_gaugeGroup ht hB h1 h2
    (fun t z hz => by simp only [h.ring t z hz, ringAngle_ringInversion hz]) h'.up h'.low h'.ring
  refine ⟨u, hu, fun y => ?_⟩
  have hA' := hA.gaugeTransform ht he hu
  have key : ∀ (γ : G) (y : N), (∃ n : ℍ[ℝ], ∀ i, ∃ r : ℝ,
      gaugeTransform e u A i y = B i y + r • n) → ∃ n : ℍ[ℝ], ∀ i, ∃ r : ℝ,
        gaugeTransform e u A i (γ • y) = B i (γ • y) + r • n := fun γ y ⟨n, hy⟩ =>
    ⟨q γ * n * (q γ)⁻¹, fun i => (hy i).imp fun r hr => by
      rw [(hA' i).2.2, (hB i).2.2, hr, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]⟩
  obtain ⟨γ, x, hx, rfl | rfl⟩ := hN.exists_eq y
  · exact key γ _ (hN.isSheet_up.exists_gaugeTransform_eq hu hi hx)
  · exact key γ _ (hN.isSheet_low.exists_gaugeTransform_eq hu hi' hx)

/-- **Of three flat connections** two have the same sign. -/
theorem IsGenusTwoNeck.exists_gaugeTransform_eq (hN : IsGenusTwoNeck I d d' up low)
    (ht : IsTwist e q) (hq : IsNeckTwist q d d') {A : Fin 3 → ι → N → ℍ[ℝ]}
    (hA : ∀ m, IsConnection I q (A m)) (hflat : ∀ m i j x, curvature he (A m) i j x = 0) :
    ∃ m n, m ≠ n ∧ ∃ u ∈ gaugeGroup I q, ∀ y, ∃ v : ℍ[ℝ], ∀ i, ∃ r : ℝ,
      gaugeTransform e u (A m) i y = A n i y + r • v := by
  choose s U V g g' hU hV hg using fun m => hN.exists_isFlatFrame ht hq (hA m) (hflat m)
  obtain ⟨m, n, hmn, hs⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simp)
  exact ⟨m, n, hmn, IsFlatFrame.exists_gaugeTransform_eq hN ht hq (hA m) (hA n) (hU m) (hV m) (hU n)
    (hV n) (hg m) (hs ▸ hg n)⟩

end FurtherProofs.PropertyP
