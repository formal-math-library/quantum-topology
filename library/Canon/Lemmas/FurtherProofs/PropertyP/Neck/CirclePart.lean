/-
Closed forms of a flat connection on the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Classes
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.FlatFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Periods

/-!
# Integration over the circle

On the product of a circle and a surface of genus two a closed form of a flat connection is
integrated over the circle, in a parallel frame.  The covariant derivative of the integral is the
difference of the form and its conjugate by the holonomy of the circle.

## Main definitions

* `FurtherProofs.PropertyP.circlePart g β`: the integral over the circle.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_covDeriv_eq`: its covariant derivative.
* `FurtherProofs.PropertyP.IsGenusTwoNeck.lie_eq_zero_of_pair`: harmonic forms commute.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Sheet

variable {q h : Fin 3 → ℍ[ℝ]} {α β : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]} {x : ℝ × ℂ}

/-- The integral of the one-form `β - α` over the circle, in a parallel frame `g` of `α`. -/
def circlePart (g : ℝ × ℂ → ℍ[ℝ]) (β : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]) (x : ℝ × ℂ) : ℍ[ℝ] :=
  g x * segmentIntegral (gaugeForm g β) (1, 0) x * (g x)⁻¹

theorem add_smul_time_mem_sheet (hx : x ∈ sheet) (r : ℝ) : x + r • ((1 : ℝ), (0 : ℂ)) ∈ sheet :=
  fun m n => by simpa using hx m n

namespace IsGlobalFrame

variable (hg : IsGlobalFrame q α h g)
include hg

theorem ne_zero (hx : x ∈ sheet) : g x ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one x hx])

theorem star_eq_inv (hx : x ∈ sheet) : star (g x) = (g x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      hg.isFrameAlong.norm_eq_one x hx]
    simp)

theorem contDiffAt (hx : x ∈ sheet) : ContDiffAt ℝ ∞ g x :=
  hg.isFrameAlong.contDiffOn.contDiffAt (isOpen_sheet.mem_nhds hx)

/-- Another form in the frame. -/
theorem gaugeForm_eq (hx : x ∈ sheet) (v : ℝ × ℂ) :
    gaugeForm g β x v = (g x)⁻¹ * (β x v - α x v) * g x := by
  have h1 : fderiv ℝ g x v = -(α x v * g x) := hg.isFrameAlong.fderiv_eq x v hx
  rw [gaugeForm_apply, h1]
  noncomm_ring

/-- The translations of a form in the frame. -/
theorem gaugeForm_add (hα : IsSheetConnection q α) {τ : ℝ × ℂ} {i : Fin 3} (hτ : x + τ ∈ sheet)
    (hx : x ∈ sheet) (hgτ : g (x + τ) = q i * g x * h i)
    (hατ : ∀ v, α (x + τ) v = q i * α x v * (q i)⁻¹)
    (hβτ : ∀ v, β (x + τ) v = q i * β x v * (q i)⁻¹) (v : ℝ × ℂ) :
    gaugeForm g β (x + τ) v = (h i)⁻¹ * gaugeForm g β x v * h i := by
  have hq : q i ≠ 0 := norm_ne_zero_iff.1 (by simp [hα.norm_eq_one i])
  rw [hg.gaugeForm_eq hτ, hg.gaugeForm_eq hx, hgτ, hατ, hβτ, ← sub_mul, ← mul_sub, mul_inv_rev,
    mul_inv_rev]
  simp only [mul_assoc, inv_mul_cancel_left₀ hq]

theorem contDiffOn_gaugeForm (hβ : ContDiffOn ℝ ∞ β sheet) :
    ContDiffOn ℝ ∞ (gaugeForm g β) sheet := fun _ hx =>
  (contDiffAt_gaugeForm (n := ∞) (hg.contDiffAt hx) (hg.ne_zero hx)
    (hβ.contDiffAt (isOpen_sheet.mem_nhds hx))).contDiffWithinAt

/-- A closed form is closed in the frame. -/
theorem fderiv_gaugeForm_comm (hβ : ContDiffOn ℝ ∞ β sheet) (hx : x ∈ sheet) {v w : ℝ × ℂ}
    (hc : formCurvature β x v w = ⁅β x v - α x v, β x w - α x w⁆) :
    fderiv ℝ (gaugeForm g β) x v w = fderiv ℝ (gaugeForm g β) x w v := by
  have hg0 := hg.ne_zero hx
  have h1 := formCurvature_gaugeForm ((hg.contDiffAt hx).of_le (WithTop.coe_le_coe.2 le_top)) hg0
    ((hβ.contDiffAt (isOpen_sheet.mem_nhds hx)).of_le (by simp)) v w
  rw [hc, formCurvature, hg.gaugeForm_eq hx, hg.gaugeForm_eq hx] at h1
  have h2 : ∀ a b : ℍ[ℝ], ⁅(g x)⁻¹ * a * g x, (g x)⁻¹ * b * g x⁆ = (g x)⁻¹ * ⁅a, b⁆ * g x :=
    fun a b => by
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, mul_inv_cancel_left₀ hg0]
  rw [h2, add_eq_right, sub_eq_zero] at h1
  exact h1

variable (hα : IsSheetConnection q α) (hβ : IsSheetConnection q β)
  (hc : ∀ x ∈ sheet, ∀ v w, formCurvature β x v w = ⁅β x v - α x v, β x w - α x w⁆)
include hα

/-- The translations of the integral over the circle. -/
theorem circlePart_add {τ : ℝ × ℂ} {i : Fin 3} (hτ : ∀ x ∈ sheet, x + τ ∈ sheet)
    (hgτ : ∀ x ∈ sheet, g (x + τ) = q i * g x * h i)
    (hατ : ∀ x v, x ∈ sheet → α (x + τ) v = q i * α x v * (q i)⁻¹)
    (hβτ : ∀ x v, x ∈ sheet → β (x + τ) v = q i * β x v * (q i)⁻¹) (hx : x ∈ sheet) :
    circlePart g β (x + τ) = q i * circlePart g β x * (q i)⁻¹ := by
  have hh : h i ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_holonomy hα.norm_eq_one i])
  have h1 : segmentIntegral (gaugeForm g β) (1, 0) (x + τ) =
      (h i)⁻¹ * segmentIntegral (gaugeForm g β) (1, 0) x * h i := by
    have h2 : ∀ f : ℝ → ℍ[ℝ], ∫ s in (0 : ℝ)..1, (h i)⁻¹ * f s * h i =
        (h i)⁻¹ * (∫ s in (0 : ℝ)..1, f s) * h i := fun f => by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      exact (mulEquiv (inv_ne_zero hh) hh).integral_comp_comm f
    rw [segmentIntegral, segmentIntegral, ← h2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hs := add_smul_time_mem_sheet hx s
    rw [add_right_comm, hg.gaugeForm_add hα (hτ _ hs) hs (hgτ _ hs) (fun v => hατ _ v hs)
      fun v => hβτ _ v hs]
  rw [circlePart, circlePart, h1, hgτ x hx, mul_inv_rev, mul_inv_rev]
  simp only [mul_assoc, mul_inv_cancel_left₀ hh]

include hβ hc

/-- The derivative of the integral over the circle in the frame. -/
theorem hasFDerivAt_segmentIntegral (hx : x ∈ sheet) :
    HasFDerivAt (segmentIntegral (gaugeForm g β) (1, 0))
      ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (h 0)⁻¹ (h 0)).comp (gaugeForm g β x) -
        gaugeForm g β x) x := by
  obtain ⟨L, hL, h1⟩ := exists_hasFDerivAt_segmentIntegral isOpen_sheet
    (hg.contDiffOn_gaugeForm hβ.isConnectionOn.contDiffOn) fun τ _ => add_smul_time_mem_sheet hx τ
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  rw [h1, hg.gaugeForm_add hα (add_time_mem_sheet.2 hx) hx (hg.add_time x hx)
    (fun v => hα.add_time x v hx) fun v => hβ.add_time x v hx]
  refine (add_eq_right.2 ?_).trans rfl
  refine (intervalIntegral.integral_congr fun τ _ => ?_).trans intervalIntegral.integral_zero
  have hs := add_smul_time_mem_sheet hx τ
  exact sub_eq_zero.2 (hg.fderiv_gaugeForm_comm hβ.isConnectionOn.contDiffOn hs (hc _ hs _ _))

/-- The integral over the circle is smooth. -/
theorem contDiffOn_circlePart : ContDiffOn ℝ ∞ (circlePart g β) sheet := by
  have h1 := fun x hx => hg.hasFDerivAt_segmentIntegral hα hβ hc (x := x) hx
  have h2 := hg.contDiffOn_gaugeForm hβ.isConnectionOn.contDiffOn
  have h3 : ContDiffOn ℝ ∞ (segmentIntegral (gaugeForm g β) (1, 0)) sheet :=
    (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_sheet).2
      ⟨fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt,
        ((contDiffOn_const.clm_comp h2).sub h2).congr fun x hx => (h1 x hx).fderiv⟩
  refine ((hg.isFrameAlong.contDiffOn.mul h3).mul
    (conjugation.contDiff.comp_contDiffOn hg.isFrameAlong.contDiffOn)).congr fun x hx => ?_
  rw [Function.comp_apply, conjugation_apply, hg.star_eq_inv hx]
  rfl

/-- **The covariant derivative of the integral over the circle.** -/
theorem fderiv_circlePart_add (hx : x ∈ sheet) (w : ℝ × ℂ) :
    fderiv ℝ (circlePart g β) x w + ⁅α x w, circlePart g β x⁆ =
      (g x * h 0 * (g x)⁻¹)⁻¹ * (β x w - α x w) * (g x * h 0 * (g x)⁻¹) - (β x w - α x w) := by
  have hg0 := hg.ne_zero hx
  have hd : HasFDerivAt (circlePart g β) (fderiv ℝ (circlePart g β) x) x :=
    (((hg.contDiffOn_circlePart hα hβ hc).contDiffAt
      (isOpen_sheet.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hg.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have h1 := hd.mul' hgd
  have h2 := hgd.mul' (hg.hasFDerivAt_segmentIntegral hα hβ hc hx)
  have h3 : circlePart g β * g =ᶠ[𝓝 x] g * segmentIntegral (gaugeForm g β) (1, 0) := by
    filter_upwards [isOpen_sheet.mem_nhds hx] with y hy
    rw [Pi.mul_apply, circlePart, inv_mul_cancel_right₀ (hg.ne_zero hy), Pi.mul_apply]
  have h4 := DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq h3)) w
  have h5 : fderiv ℝ g x w = -(α x w * g x) := hg.isFrameAlong.fderiv_eq x w hx
  have h6 : α x w * g x * segmentIntegral (gaugeForm g β) (1, 0) x =
      α x w * (circlePart g β x * g x) := (mul_assoc _ _ _).trans (congrArg _ h3.self_of_nhds.symm)
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ContinuousLinearMap.mulLeftRight_apply, h5,
    hg.gaugeForm_eq hx, mul_neg, neg_mul, h6] at h4
  refine mul_right_cancel₀ hg0 ?_
  rw [Ring.lie_def, add_mul, sub_mul, mul_assoc (α x w), mul_assoc (circlePart g β x),
    eq_add_of_neg_add_eq h4]
  simp only [mul_inv_rev, inv_inv, mul_sub, sub_mul, mul_assoc, inv_mul_cancel₀ hg0, mul_one,
    mul_inv_cancel_left₀ hg0]
  abel

end IsGlobalFrame

end Sheet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low p : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {A a : ι → N → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {x : ℝ × ℂ}

omit [BoundarylessManifold I N] in
theorem formPullback_add_sub (v : ℝ × ℂ) :
    formPullback he p (A + a) x v - formPullback he p A x v = formPullback he p a x v := by
  simp only [formPullback_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib,
    add_sub_cancel_left]

/-- A closed form of a flat connection in coordinates. -/
theorem IsSheet.formCurvature_add (hp : IsSheet I d p) (hA : IsConnection I q A)
    (hflat : ∀ i j x, curvature he A i j x = 0) (ha : IsConnection I q a)
    (hcl : ∀ i j x, covExtDeriv he A a i j x = 0) (hx : x ∈ sheet) (v w : ℝ × ℂ) :
    formCurvature (formPullback he p (A + a)) x v w =
      ⁅formPullback he p (A + a) x v - formPullback he p A x v,
        formPullback he p (A + a) x w - formPullback he p A x w⁆ := by
  rw [curvature_formPullback isOpen_sheet hp.contMDiffOn (fun i => (hA.add ha i).1) hx,
    formPullback_add_sub, formPullback_add_sub]
  simp only [curvature_add he (fun i => (hA i).1.mdifferentiable (by simp) _)
    (fun i => (ha i).1.mdifferentiable (by simp) _), hflat, hcl, zero_add, formPullback_apply,
    Ring.lie_def, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_comm.trans ?_)
  simp only [mul_comm]

/-- The integral over the circle as a section on a sheet. -/
theorem IsSheet.isSheetSection_circlePart (hp : IsSheet I d p) (ht : IsTwist e q)
    (hA : IsConnection I q A) (ha : IsConnection I q a) {h : Fin 3 → ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]}
    (hg : IsGlobalFrame (q ∘ d) (formPullback he p A) h g) :
    IsSheetSection (conjAction ht) d (circlePart g (formPullback he p (A + a))) := by
  have hα := hp.isSheetConnection (he := he) ht hA
  have hβ := hp.isSheetConnection (he := he) ht (hA.add ha)
  exact ⟨fun x => hg.circlePart_add hα (i := 0) (fun _ => add_time_mem_sheet.2) hg.add_time
      hα.add_time hβ.add_time,
    fun x => hg.circlePart_add hα (i := 1) (fun _ => add_one_mem_sheet.2) hg.add_one
      hα.add_one hβ.add_one,
    fun x => hg.circlePart_add hα (i := 2) (fun _ => add_I_mem_sheet.2) hg.add_I
      hα.add_I hβ.add_I⟩

omit [BoundarylessManifold I N] in
/-- The covariant derivative in coordinates. -/
theorem IsSheet.exists_covDeriv_eq (hp : IsSheet I d p) {u : N → ℍ[ℝ]}
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) {f : ℝ × ℂ → ℍ[ℝ]} (hf : ∀ x ∈ sheet, u (p x) = f x)
    (hx : x ∈ sheet) (i : ι) : ∃ v : ℝ × ℂ,
      (∀ a : ι → N → ℍ[ℝ], formPullback he p a x v = a i (p x)) ∧
      covDeriv e A u i (p x) = fderiv ℝ f x v + ⁅formPullback he p A x v, f x⁆ := by
  obtain ⟨v, hv, h1⟩ := hp.exists_mfderiv_eq (he := he) hx i
  refine ⟨v, h1, ?_⟩
  have h2 : u ∘ p =ᶠ[𝓝 x] f := (isOpen_sheet.eventually_mem hx).mono hf
  have h3 := mfderiv_comp x (hu.mdifferentiable (by simp) (p x))
    ((hp.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, h2.fderiv_eq] at h3
  rw [covDeriv, h1, hf x hx]
  refine congrArg (· + ⁅A i (p x), f x⁆) (Eq.trans ?_ (DFunLike.congr_fun h3 v).symm)
  exact congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) u (p x)) hv.symm

/-- **Integration over the circle.**  The holonomy of the circle does not depend on the closed
form. -/
theorem IsGenusTwoNeck.exists_covDeriv_eq (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hA : IsConnection I q A)
    (hflat : ∀ i j x, curvature he A i j x = 0) : ∃ m : N → ℍ[ℝ], (∀ y, m y * m y = -1) ∧
      ∀ a, IsConnection I q a → (∀ i j x, covExtDeriv he A a i j x = 0) → ∃ u : N → ℍ[ℝ],
        ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ IsTwisted q u ∧
          ∀ i y, covDeriv e A u i y = (m y)⁻¹ * a i y * m y - a i y := by
  obtain ⟨s, U, V, g, g', -, -, hg⟩ := hN.exists_isFlatFrame ht hq hA hflat
  have hG := fun (g : G) (x : N) => ht.eq_one_of_smul_eq g x
  have hup := hN.isSheet_up
  have hlow := hN.isSheet_low
  -- points of a sheet
  have key : ∀ {p : ℝ × ℂ → N} {d : Fin 3 → G} {h : Fin 3 → ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]},
      IsSheet I d p → IsGlobalFrame (q ∘ d) (formPullback he p A) h g → h 0 * h 0 = -1 →
      ∀ γ : G, ∀ x ∈ sheet, ∃ m : ℍ[ℝ], m * m = -1 ∧ ∀ a (u : N → ℍ[ℝ]), IsConnection I q a →
        (∀ i j x, covExtDeriv he A a i j x = 0) → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → IsTwisted q u →
        (∀ x ∈ sheet, u (p x) = circlePart g (formPullback he p (A + a)) x) →
        ∀ i, covDeriv e A u i (γ • p x) = m⁻¹ * a i (γ • p x) * m - a i (γ • p x) :=
    fun {p d h g} hp hg hh γ x hx => by
      have hγ := ht.ne_zero γ
      have hg0 := hg.ne_zero hx
      have hsq : ∀ {b c : ℍ[ℝ]}, b ≠ 0 → c * c = -1 → b * c * b⁻¹ * (b * c * b⁻¹) = -1 :=
        fun {b c} hb hc => by
          have h1 : b * c * b⁻¹ * (b * c * b⁻¹) = b * (c * c) * b⁻¹ := by
            simp only [mul_assoc, inv_mul_cancel_left₀ hb]
          rw [h1, hc, mul_neg_one, neg_mul, mul_inv_cancel₀ hb]
      refine ⟨q γ * (g x * h 0 * (g x)⁻¹) * (q γ)⁻¹, hsq hγ (hsq hg0 hh),
        fun a u ha hcl hu hut hup i => ?_⟩
      obtain ⟨v, hv, h1⟩ := hp.exists_covDeriv_eq (A := A) hu hup hx i (he := he)
      have h2 : covDeriv e A u i (γ • p x) = q γ * covDeriv e A u i (p x) * (q γ)⁻¹ :=
        ((hut.frameDeriv ht (hu.mdifferentiable (by simp)) i).add
          ((hA i).2.2.lie ht.ne_zero hut)) γ (p x)
      rw [h2, h1, hg.fderiv_circlePart_add (hp.isSheetConnection ht hA)
        (hp.isSheetConnection ht (hA.add ha))
        (fun x hx v w => hp.formCurvature_add hA hflat ha hcl hx v w) hx, formPullback_add_sub,
        hv, (ha i).2.2, mul_inv_rev (q γ * _), mul_inv_rev (q γ), inv_inv]
      simp only [mul_sub, sub_mul, mul_assoc, inv_mul_cancel_left₀ hγ]
  have hT : (q (d 0))⁻¹ * (q (d 0))⁻¹ = -1 := by
    rw [hN.time_eq hG, ← mul_inv_rev, mul_self_eq_neg_one_of_anticommute (ht.norm_eq_one _)
      (ht.ne_zero _) hq.anticommute]
    simp
  have key' : ∀ y, ∃ m : ℍ[ℝ], m * m = -1 ∧ ∀ a (u : N → ℍ[ℝ]), IsConnection I q a →
      (∀ i j x, covExtDeriv he A a i j x = 0) → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → IsTwisted q u →
      (∀ x ∈ sheet, u (up x) = circlePart g (formPullback he up (A + a)) x) →
      (∀ x ∈ sheet, u (low x) = circlePart g' (formPullback he low (A + a)) x) →
      ∀ i, covDeriv e A u i y = m⁻¹ * a i y * m - a i y := fun y => by
    obtain ⟨γ, x, hx, rfl | rfl⟩ := hN.exists_eq y
    · obtain ⟨m, hm, h⟩ := key hup hg.up hT γ x hx
      exact ⟨m, hm, fun a u ha hcl hu hut h1 _ => h a u ha hcl hu hut h1⟩
    · obtain ⟨m, hm, h⟩ := key hlow hg.low (hN.time_eq hG ▸ hT) γ x hx
      exact ⟨m, hm, fun a u ha hcl hu hut _ h1 => h a u ha hcl hu hut h1⟩
  choose m hm h using key'
  refine ⟨m, hm, fun a ha hcl => ?_⟩
  obtain ⟨u, hu, hu1, hu2⟩ := hN.exists_section hG (hup.isSheetSection_circlePart ht hA ha hg.up)
    (hlow.isSheetSection_circlePart ht hA ha hg.low) fun t z hz => by
      have hs := mem_sheet_of_mem_gluingRing hz
      have hs' := mem_sheet_of_mem_gluingRing (ringInversion_mem hz)
      have h1 : ∀ (y : ℂ) (r : ℝ), (t, y) + r • ((1 : ℝ), (0 : ℂ)) = (t + r, y) := fun y r => by
        simp
      rw [circlePart, circlePart, hg.ring t z hz]
      refine congrArg (fun w => _ * w * _) (intervalIntegral.integral_congr fun r _ => ?_)
      rw [h1, h1, hg.up.gaugeForm_eq (hs _), hg.low.gaugeForm_eq (hs' _),
        hN.formPullback_up_time he _ hz, hN.formPullback_up_time he _ hz, hg.ring _ z hz]
  have hsm : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u := hN.contMDiff_of_sheets ht.contMDiff_smul hu
    ((hg.up.contDiffOn_circlePart (hup.isSheetConnection ht hA)
      (hup.isSheetConnection ht (hA.add ha))
      fun x hx v w => hup.formCurvature_add hA hflat ha hcl hx v w).congr hu1)
    ((hg.low.contDiffOn_circlePart (hlow.isSheetConnection ht hA)
      (hlow.isSheetConnection ht (hA.add ha))
      fun x hx v w => hlow.formCurvature_add hA hflat ha hcl hx v w).congr hu2)
  exact ⟨u, hsm, hu, fun i y => h y a u ha hcl hsm hu hu1 hu2 i⟩

/-- The conjugation by a unit quaternion. -/
theorem sq_norm_conj_sub {m : ℍ[ℝ]} (hm : ‖m‖ = 1) (a : ℍ[ℝ]) :
    ‖m⁻¹ * a * m - a‖ ^ 2 = -2 * ⟪a, m⁻¹ * a * m - a⟫ := by
  have h1 : ‖m⁻¹ * a * m‖ = ‖a‖ := by
    rw [norm_mul, norm_mul, norm_inv, hm, inv_one, one_mul, mul_one]
  rw [norm_sub_sq_real, h1, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N]

/-- The harmonic forms of a flat connection commute with the holonomy of the circle. -/
theorem IsGenusTwoNeck.exists_commute {e : Fin 3 → (x : N) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 3 → N → ℍ[ℝ]}
    (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q) (hq : IsNeckTwist q d d')
    (hA : IsConnection I q A) (hflat : ∀ i j x, curvature he A i j x = 0) :
    ∃ m : N → ℍ[ℝ], (∀ y, m y * m y = -1) ∧ ∀ a, IsConnection I q a →
      (∀ i j x, covExtDeriv he A a i j x = 0) → (∀ x, covDivergence he A a x = 0) →
      ∀ i y, Commute (m y) (a i y) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨m, hm, h⟩ := hN.exists_covDeriv_eq ht hq hA hflat
  refine ⟨m, hm, fun a ha hcl hdiv i y => ?_⟩
  obtain ⟨u, hu, -, h⟩ := h a ha hcl
  let S : N → ℝ := fun x => ∑ i, ‖covDeriv e A u i x‖ ^ 2
  have hS : Continuous S := continuous_finsetSum _ fun i _ => Continuous.pow (Continuous.norm
    ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu).continuous.add
      (((hA i).1.continuous.mul hu.continuous).sub (hu.continuous.mul (hA i).1.continuous)))) 2
  have h1 : ∀ y, ‖m y‖ = 1 := fun y => by
    have h1 := congrArg norm (hm y)
    rw [norm_mul, norm_neg, norm_one] at h1
    exact (mul_self_eq_one_iff.1 h1).resolve_right fun h2 => by linarith [norm_nonneg (m y)]
  have h2 : ∫ x, S x ∂frameVolume e = 0 := by
    have h3 : ∀ x, S x = -2 * ∑ i, ⟪a i x, covDeriv e A u i x⟫ := fun x => by
      simp only [S, Finset.mul_sum, h, sq_norm_conj_sub (h1 x)]
    simp only [h3]
    rw [integral_const_mul, integral_sum_inner_covDeriv he hA ha hu]
    simp [hdiv]
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (hS.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h2
  have h4 : ∑ i, ‖covDeriv e A u i y‖ ^ 2 = 0 :=
    congrFun ((hS.ae_eq_iff_eq (frameVolume e) continuous_zero).1 h3) y
  have hm0 : m y ≠ 0 := norm_ne_zero_iff.1 (by simp [h1 y])
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4 i (Finset.mem_univ i)
  rw [h, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, mul_assoc, inv_mul_eq_iff_eq_mul₀ hm0] at h5
  exact h5.symm

/-- **The harmonic forms of a flat connection commute with each other.** -/
theorem IsGenusTwoNeck.lie_eq_zero_of_pair {e : Fin 3 → (x : N) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {A a b : Fin 3 → N → ℍ[ℝ]}
    (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q) (hq : IsNeckTwist q d d')
    (hA : IsConnection I q A) (hflat : ∀ i j x, curvature he A i j x = 0) (ha : IsConnection I q a)
    (hcl : ∀ i j x, covExtDeriv he A a i j x = 0) (hdiv : ∀ x, covDivergence he A a x = 0)
    (hb : IsConnection I q b) (hcl' : ∀ i j x, covExtDeriv he A b i j x = 0)
    (hdiv' : ∀ x, covDivergence he A b x = 0) (i k : Fin 3) (y : N) : ⁅a i y, b k y⁆ = 0 := by
  obtain ⟨m, hm, h⟩ := hN.exists_commute ht hq hA hflat
  rw [Ring.lie_def, commute_of_commute_sqrt (hm y) (h a ha hcl hdiv i y) (h b hb hcl' hdiv' k y),
    sub_self]

/-- **The components of a harmonic form of a flat connection commute.** -/
theorem IsGenusTwoNeck.lie_eq_zero {e : Fin 3 → (x : N) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {A a : Fin 3 → N → ℍ[ℝ]}
    (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q) (hq : IsNeckTwist q d d')
    (hA : IsConnection I q A) (hflat : ∀ i j x, curvature he A i j x = 0) (ha : IsConnection I q a)
    (hcl : ∀ i j x, covExtDeriv he A a i j x = 0) (hdiv : ∀ x, covDivergence he A a x = 0)
    (i k : Fin 3) (y : N) : ⁅a i y, a k y⁆ = 0 :=
  hN.lie_eq_zero_of_pair ht hq hA hflat ha hcl hdiv ha hcl hdiv i k y

end FurtherProofs.PropertyP
