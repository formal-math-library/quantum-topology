/-
Forms on the resolved conifold whose end does not depend on the radial coordinate.
-/
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The end of an asymptotic filling

Far from its zero section the resolved conifold looks like `[0, ∞) × S^*S³`, and a symplectic form
may be there of the form `d(e^t p dq) + τ` where `τ` is independent of `t`. A form with such an end
is asymptotic to the cone form: its discrepancy `τ` does not grow with `t`.

## Main results

* `ConifoldTransition.isAsymptoticToConeForm_of_end`: forms `d(e^t p dq) + τ` far out.
-/

namespace ConifoldTransition

open ResolvedConifoldTest Real Set Filter
open scoped RealInnerProductSpace ContDiff Topology

/-- The projection `(q, p) ↦ (q, p / |p|)` of `T^*S³ ∖ S³` to the unit cosphere bundle. -/
noncomputable def cosphereProjection (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (a.1, ‖a.2‖⁻¹ • a.2)

/-- The Liouville flow as a linear automorphism. -/
noncomputable def liouvilleEquiv (s : ℝ) :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (exp s) (exp_pos s).ne'))

theorem coe_liouvilleEquiv (s : ℝ) : ⇑(liouvilleEquiv s) = liouvilleFlow s := rfl

/-- The projection to the unit cosphere bundle, after the retraction, is constant along the
Liouville flow. -/
theorem cosphereProjection_liouvilleFlow (s : ℝ)
    (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    cosphereProjection (cotangentRetraction (liouvilleFlow s b)) =
      cosphereProjection (cotangentRetraction b) := by
  rw [(liouvilleFlow_regularSet s b).1]
  refine Prod.ext rfl ?_
  simp only [cosphereProjection, liouvilleFlow, norm_smul, norm_eq_abs, abs_exp, mul_inv, smul_smul]
  congr 1
  field_simp

/-- The derivatives of the pullback of a two-form by a linear automorphism. -/
theorem norm_iteratedFDeriv_pullbackTwoForm_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {β : V → V [⋀^Fin 2]→L[ℝ] ℝ} (L : V ≃L[ℝ] V) {a : V} (k : ℕ)
    (hβ : ContDiffAt ℝ ∞ β (L a)) :
    ‖iteratedFDeriv ℝ k (pullbackTwoForm L β) a‖ ≤
      ‖(L : V →L[ℝ] V)‖ ^ 2 * (‖iteratedFDeriv ℝ k β (L a)‖ * ‖(L : V →L[ℝ] V)‖ ^ k) := by
  let T : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (L : V →L[ℝ] V)
  have hT : ‖T‖ ≤ ‖(L : V →L[ℝ] V)‖ ^ 2 := by
    refine T.opNorm_le_bound (by positivity) fun f => ?_
    rw [mul_comm]
    exact f.norm_compContinuousLinearMap_le (L : V →L[ℝ] V)
  have h : pullbackTwoForm L β = T ∘ (β ∘ L) := by
    funext y
    rw [pullbackTwoForm, L.fderiv]
    rfl
  rw [h]
  refine (T.norm_iteratedFDeriv_comp_left (hβ.comp a L.contDiff.contDiffAt)
    (by exact_mod_cast le_top)).trans ?_
  refine mul_le_mul hT ?_ (norm_nonneg _) (by positivity)
  have h2 := L.iteratedFDerivWithin_comp_right β uniqueDiffOn_univ (mem_univ (L a)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h2
  rw [h2]
  simpa using (iteratedFDeriv ℝ k β (L a)).norm_compContinuousLinearMap_le
    fun _ => (L : V →L[ℝ] V)

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {τ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ} {R : ℝ}

theorem differentiableAt_cosphereProjection
    {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a.2 ≠ 0) :
    DifferentiableAt ℝ cosphereProjection a :=
  differentiableAt_fst.prodMk
    (((differentiableAt_snd.norm ℝ ha).inv (norm_ne_zero_iff.2 ha)).smul differentiableAt_snd)

/-- Where the form is `d(e^t p dq) + τ`, the discrepancy is the pullback of `τ`, also after the
Liouville flow. -/
theorem pullback_discrepancy_eq
    (h : ∀ a ∈ cotangentSphere, R ≤ ‖a.2‖ → ∀ u ∈ cotangentSphereTangent a,
      ∀ v ∈ cotangentSphereTangent a, pullbackTwoForm conifoldMap η a ![u, v] =
        canonicalForm a ![u, v] + pullbackTwoForm cosphereProjection τ a ![u, v])
    {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hb : b ∈ regularSet) {s : ℝ}
    (hR : R ≤ exp s * ‖(cotangentRetraction b).2‖) :
    pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) b =
      pullbackTwoForm (fun y => cosphereProjection (cotangentRetraction y)) τ b := by
  -- the statement at the moved point
  have hc := (liouvilleFlow_regularSet s b).2 hb
  set c := liouvilleFlow s b with hcdef
  have hr := cotangentRetraction_mem hc.1
  have hd := (contDiffAt_cotangentRetraction hc.1).differentiableAt (by simp)
  have hn : R ≤ ‖(cotangentRetraction c).2‖ := by
    rw [hcdef, (liouvilleFlow_regularSet s b).1]
    simpa [liouvilleFlow, norm_smul] using hR
  have key (u v) : conifoldDiscrepancy η c ![u, v] =
      pullbackTwoForm (fun y => cosphereProjection (cotangentRetraction y)) τ c ![u, v] := by
    have hmem (u) : fderiv ℝ cotangentRetraction c u ∈
        cotangentSphereTangent (cotangentRetraction c) :=
      fderiv_mem_cotangentSphereTangent hd
        ((continuousAt_fst.eventually_ne hc.1).mono fun _ h => cotangentRetraction_mem h) u
    have h1 := h _ hr hn _ (hmem u) _ (hmem v)
    have hF : fderiv ℝ (fun y => conifoldMap (cotangentRetraction y)) c =
        (fderiv ℝ conifoldMap (cotangentRetraction c)).comp (fderiv ℝ cotangentRetraction c) :=
      fderiv_comp c ((contDiffAt_conifoldMap hr hc.2).differentiableAt (by simp)) hd
    have hG : fderiv ℝ (fun y => cosphereProjection (cotangentRetraction y)) c =
        (fderiv ℝ cosphereProjection (cotangentRetraction c)).comp
          (fderiv ℝ cotangentRetraction c) :=
      fderiv_comp c (differentiableAt_cosphereProjection hc.2) hd
    rw [conifoldDiscrepancy, ContinuousAlternatingMap.sub_apply, pullbackTwoForm_apply,
      pullbackTwoForm_apply, pullbackTwoForm_apply, hF, hG]
    rw [pullbackTwoForm_apply, pullbackTwoForm_apply] at h1
    exact sub_eq_of_eq_add' h1
  refine twoForm_ext fun u v => ?_
  have hL : fderiv ℝ (liouvilleFlow s) b = liouvilleEquiv s := by
    rw [← coe_liouvilleEquiv, ContinuousLinearEquiv.fderiv]
  rw [pullbackTwoForm_apply, ← hcdef, key, pullbackTwoForm_apply, pullbackTwoForm_apply, hL]
  have hcomp : (fun y => cosphereProjection (cotangentRetraction y)) ∘ liouvilleEquiv s =
      fun y => cosphereProjection (cotangentRetraction y) :=
    funext fun y => cosphereProjection_liouvilleFlow s y
  have hD := (liouvilleEquiv s).comp_right_fderiv
    (f := fun y => cosphereProjection (cotangentRetraction y)) (x := b)
  rw [hcomp] at hD
  rw [hD, hcdef, cosphereProjection_liouvilleFlow]
  rfl

/-- **A form whose end is `d(e^t p dq) + τ`, with `τ` independent of `t`, is asymptotic to the cone
form.** The covector `(q, p)` of `T^*S³` stands for the point `t = log |p|` over `(q, p / |p|)`, so
that `d(e^t p dq)` is the canonical form, and `τ` is a two-form of the unit cosphere bundle. -/
theorem isAsymptoticToConeForm_of_end (hη : ContDiff ℝ ∞ η)
    (h : ∀ a ∈ cotangentSphere, R ≤ ‖a.2‖ → ∀ u ∈ cotangentSphereTangent a,
      ∀ v ∈ cotangentSphereTangent a, pullbackTwoForm conifoldMap η a ![u, v] =
        canonicalForm a ![u, v] + pullbackTwoForm cosphereProjection τ a ![u, v]) :
    IsAsymptoticToConeForm η := by
  have hm : 0 < 2 * max R 1 := by positivity
  set m : ℝ := log (2 * max R 1)
  have hm0 : 0 ≤ m := log_nonneg (by linarith [le_max_right R 1])
  have hK : IsCompact {a | a ∈ cotangentSphere ∧ 1 ≤ ‖a.2‖ ∧ ‖a.2‖ ≤ exp m} := by
    refine ((isCompact_sphere 0 1).prod (isCompact_closedBall 0 (exp m))).of_isClosed_subset ?_
      (fun a ha => ⟨by simpa using ha.1.1, by simpa using ha.2.2⟩)
    exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      ((isClosed_le continuous_const continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const))
  refine ⟨1, one_pos, fun k => ?_⟩
  have hcont : ContinuousOn (fun a => ‖iteratedFDeriv ℝ k (conifoldDiscrepancy η) a‖)
      {a | a ∈ cotangentSphere ∧ 1 ≤ ‖a.2‖ ∧ ‖a.2‖ ≤ exp m} := by
    intro a ha
    have hreg := mem_regularSet a ha.1 (norm_pos_iff.1 (one_pos.trans_le ha.2.1))
    exact ((contDiffAt_conifoldDiscrepancy hη hreg.1 hreg.2).iteratedFDeriv_right (m := 0)
      (by exact_mod_cast le_top)).continuousAt.norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont
  refine ⟨exp m ^ 2 * (C * exp m ^ k), fun s hs a ha hp => ?_⟩
  have hreg := mem_regularSet a ha (norm_pos_iff.1 (hp ▸ one_pos))
  -- beyond the level `m` nothing changes
  have heq : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) =ᶠ[𝓝 a]
      pullbackTwoForm (liouvilleFlow (min s m)) (conifoldDiscrepancy η) := by
    rcases le_total s m with hsm | hsm
    · rw [min_eq_left hsm]
    · rw [min_eq_right hsm]
      have hnear : ∀ᶠ y in 𝓝 a, 1 / 2 < ‖(cotangentRetraction y).2‖ := by
        have hc : ContinuousAt (fun y => ‖(cotangentRetraction y).2‖) a :=
          (continuousAt_snd.comp (contDiffAt_cotangentRetraction hreg.1).continuousAt).norm
        refine hc.eventually_const_lt ?_
        change 1 / 2 < ‖(cotangentRetraction a).2‖
        rw [cotangentRetraction_eq ha, hp]
        norm_num
      filter_upwards [hnear, isOpen_regularSet.mem_nhds hreg] with y hy hy'
      have hlevel (r : ℝ) (hr : m ≤ r) : R ≤ exp r * ‖(cotangentRetraction y).2‖ := by
        have h1 : 2 * max R 1 ≤ exp r := by
          rw [← exp_log hm]
          exact exp_le_exp.2 hr
        nlinarith [le_max_left R 1, le_max_right R 1]
      rw [pullback_discrepancy_eq h hy' (hlevel s hsm),
        pullback_discrepancy_eq h hy' (hlevel m le_rfl)]
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, sub_self, zero_mul, exp_zero, mul_one]
  have h0 : 0 ≤ min s m := le_min hs hm0
  have hL : ‖(liouvilleEquiv (min s m)).toContinuousLinearMap‖ ≤ exp m := by
    refine ContinuousLinearMap.opNorm_le_bound _ (exp_pos m).le fun x => ?_
    change ‖liouvilleFlow (min s m) x‖ ≤ _
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg x) (one_le_exp hm0))
    · rw [liouvilleFlow, norm_smul, norm_eq_abs, abs_exp]
      exact mul_le_mul (exp_le_exp.2 (min_le_right s m)) (norm_snd_le x) (norm_nonneg _)
        (exp_pos m).le
  have hmem : liouvilleFlow (min s m) a ∈
      {a | a ∈ cotangentSphere ∧ 1 ≤ ‖a.2‖ ∧ ‖a.2‖ ≤ exp m} := by
    refine ⟨⟨ha.1, ?_⟩, ?_⟩
    · rw [liouvilleFlow, inner_smul_right, ha.2, mul_zero]
    · rw [liouvilleFlow, norm_smul, norm_eq_abs, abs_exp, hp, mul_one]
      exact ⟨one_le_exp h0, exp_le_exp.2 (min_le_right s m)⟩
  have hregm := (liouvilleFlow_regularSet (min s m) a).2 hreg
  refine (norm_iteratedFDeriv_pullbackTwoForm_le (liouvilleEquiv (min s m)) k
    (contDiffAt_conifoldDiscrepancy hη hregm.1 hregm.2)).trans ?_
  have hB := hC (mem_image_of_mem _ hmem)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hB
  gcongr
  exact hB

end ConifoldTransition
