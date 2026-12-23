/-
Paths of variations that are orthogonal to waves are tangent to the path modulo gauge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasCurve
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Localisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WavePaths

/-!
# Tangent variations

A path of pairs and the phases of the spinors give a surface in the dual of the space of test
functions.  A path of variations for which all oscillatory integrals vanish is tangent to the
surface, so it is a multiple of the velocity up to a variation along the gauge orbit.

## Main result

* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_timeDeriv_add`
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Numbers of modulus one. -/
private theorem contDiff_exp_mul_I : ContDiff ℝ ∞ fun α : ℝ => Complex.exp (α * Complex.I) :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- Multiples of the variation along a gauge orbit. -/
theorem smul_orbitDirection (u : (x : Y) → TangentSpace (𝓡 3) x) (x : MonopoleFloer.Field Y)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (r : ℝ) :
    r • orbitDirection he u x f = orbitDirection he u x (r • f) := by
  refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
  · simp [orbitDirection, frameDeriv_const_smul i r (hf.mdifferentiableAt (by simp)), mul_left_comm]
  · simp [orbitDirection, mul_smul]

namespace PhaseAtlas

variable (P : PhaseAtlas e) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
include hu hz

/-- The derivatives of the integrals of a phase atlas at a point of a path, in the directions of a
variation, of the velocity and of the phase. -/
theorem exists_clm_deriv_total {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
    {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) (t : ℝ) : ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      (∀ p : ℝ × ℝ × ℝ, deriv (fun r : ℝ => P.total he u v
        (Complex.exp ((p.2.2 * r : ℝ) * Complex.I))
          (z t + r • (p.1 • h + p.2.1 • timeDeriv 1 z t))) 0 = L p) ∧
      ∀ p : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ =>
        P.total he u v (Complex.exp (q.2 * Complex.I)) (z q.1)) (t, 0) p = L (0, p) := by
  have hx := isSmoothField_slice hz t
  have hk := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t
  obtain ⟨k, hk'⟩ : ∃ k, k = timeDeriv 1 z t := ⟨_, rfl⟩
  rw [← hk'] at hk ⊢
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P.total he u v (Complex.exp (q.2.2 * Complex.I))
      (z t + (q.1 • h + q.2.1 • k)) := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ × ℝ) × Y => p.1.1 :=
      contDiff_fst.contMDiff.comp contMDiff_fst
    have h3 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ × ℝ) × Y => p.1.2.1 :=
      (contDiff_fst.comp contDiff_snd).contMDiff.comp contMDiff_fst
    exact P.contDiff_total he hu (isSmoothFunctionFamily_const hv)
      (contDiff_exp_mul_I.comp (contDiff_snd.comp contDiff_snd))
      ⟨(hx.1.comp contMDiff_snd).add ((h2.smul (hh.1.comp contMDiff_snd)).add
        (h3.smul (hk.1.comp contMDiff_snd))), (hx.2.comp contMDiff_snd).add
          ((h2.smul (hh.2.comp contMDiff_snd)).add (h3.smul (hk.2.comp contMDiff_snd)))⟩
  have h2 : ∀ p : ℝ × ℝ × ℝ, deriv (fun r : ℝ => P.total he u v
      (Complex.exp ((p.2.2 * r : ℝ) * Complex.I)) (z t + r • (p.1 • h + p.2.1 • k))) 0 =
        fderiv ℝ (fun q : ℝ × ℝ × ℝ => P.total he u v (Complex.exp (q.2.2 * Complex.I))
          (z t + (q.1 • h + q.2.1 • k))) 0 p := fun p => by
    have h3 := ((h1.differentiable (by simp)) ((0 : ℝ) • p)).hasFDerivAt.comp_hasDerivAt
      (f := fun r : ℝ => r • p) 0 ((hasDerivAt_id 0).smul_const p)
    rw [zero_smul, one_smul] at h3
    rw [← h3.deriv]
    refine congrArg (deriv · 0) (funext fun r => ?_)
    simp [smul_add, smul_smul, mul_comm]
  refine ⟨_, h2, fun p => ?_⟩
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℝ) hv)
    contDiff_exp_mul_I
  have h3 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : (ℝ × ℝ) × Y => (p.1.1, p.2) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h4 := (((hG.contDiff he contDiff_snd (z := fun q : ℝ × ℝ => z q.1)
    ⟨hz.1.comp h3, hz.2.comp h3⟩).differentiable (by simp)) (t, 0)).hasFDerivAt
  have h5 := (h4.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const _ _))).unique
      ((hG.isGradientOf he 0).hasDerivAt_comp he (fun n z hz => hG.isSmoothFamily he 0 hz) hz t)
  have h6 := (h4.comp_hasDerivAt (f := fun s : ℝ => (t, s)) 0
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id 0))).deriv
  have h7 := (hG.isGradientOf he 0 (z t) k hx hk).deriv
  have h8 := h2 (0, 1, 0)
  have h9 := h2 (0, 0, 1)
  simp only [zero_mul, one_smul, zero_smul, zero_add, one_mul, smul_zero, add_zero] at h8 h9
  have h10 (A : ℝ × ℝ →L[ℝ] ℝ) : A p = p.1 * A (1, 0) + p.2 * A (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  have h11 (B : ℝ × ℝ × ℝ →L[ℝ] ℝ) : B (0, p) = p.1 * B (0, 1, 0) + p.2 * B (0, 0, 1) :=
    h10 (B.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
  rw [h10, h11, ← h8, ← h9, h7, h5, ← hk']
  exact congrArg (_ + p.2 * ·) h6.symm

/-- The integrals of a phase atlas converge where the path does, uniformly in the phase. -/
private theorem tendstoUniformlyOn_total {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
    {R : ℝ} (hR : ∀ t, fieldNorm e 0 (z t) ≤ R) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    {l : Filter ℝ} (hl : TendsToField e l z x) (K : Set ℝ) :
    TendstoUniformlyOn (fun t (α : ℝ) => P.total he u v (Complex.exp (α * Complex.I)) (z t))
      (fun α => P.total he u v (Complex.exp (α * Complex.I)) x) l K := by
  have hzs := fun t => isSmoothField_slice hz t
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℂ) hv)
    contDiff_id
  obtain ⟨C, hC, h1⟩ := hG.exists_abs_sub_le he (isCompact_closedBall 0 1) (max R (fieldNorm e 0 x))
  have h2 := ((tendsToField_iff he hzs hx).1 hl 0).const_mul C
  rw [mul_zero] at h2
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [h2.eventually_lt_const hε] with t ht α _
  rw [dist_comm]
  exact (h1 _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I α).le) _ _ (hzs t) hx
    ((hR t).trans (le_max_left _ _)) (le_max_right _ _)).trans_lt ht

variable (V : DenseCurve Y P.Test) {χ : MonopoleFloer.Field Y → ℝ}
  (hχ : IsCosineFamily e fun _ : ℝ × ℝ => χ) {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
  {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y)
  (hzx : TendsToField e atBot z x) (hzy : TendsToField e atTop z y)
  (hi : Integrable fun t => χ (z t) * fieldNorm e 0 (w t))
  (hd : Integrable fun t => deriv (fun a : ℝ => χ (z t + a • w t)) 0)
include hχ hw hx hy hzx hzy hi hd

/-- **A path of variations which is orthogonal** to the gradients of the products of `χ` with waves
is tangent to the path modulo gauge. -/
theorem exists_eq_timeDeriv_add (h : ∀ (c : ℕ →₀ ℝ) (r : ℝ),
      ∫ p in univ ×ˢ Icc (-π) π, deriv (fun a : ℝ => χ (z p.1 + a • w p.1)) 0 *
        Real.cos (c.sum (fun n b => b * P.total he u (V.seq n) (Complex.exp (p.2 * Complex.I))
          (z p.1)) + r) -
      χ (z p.1) * c.sum (fun n b => b * deriv (fun a : ℝ => P.total he u (V.seq n)
          (Complex.exp (p.2 * Complex.I)) (z p.1 + a • w p.1)) 0) *
        Real.sin (c.sum (fun n b => b * P.total he u (V.seq n) (Complex.exp (p.2 * Complex.I))
          (z p.1)) + r) = 0)
    (hinj : ∀ s t, ∀ g ∈ gaugeGroup Y, z s = gaugeField he u g (z t) → s = t)
    (himm : ∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → timeDeriv 1 z t ≠ orbitDirection he u (z t) f)
    {t : ℝ} (h0 : (z t).2 ≠ 0) (hχt : χ (z t) ≠ 0)
    (hends : ∀ g ∈ gaugeGroup Y, z t ≠ gaugeField he u g x ∧ z t ≠ gaugeField he u g y) :
    ∃ (r : ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      w t = r • timeDeriv 1 z t + orbitDirection he u (z t) f := by
  obtain hY | hY := isEmpty_or_nonempty Y
  · exact absurd (Subsingleton.elim _ _) h0
  have hzs := fun t => isSmoothField_slice hz t
  obtain ⟨R, hR⟩ := exists_forall_fieldNorm_le he hz hx hy hzx hzy 0
  -- the surface and the vector field along it
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ × ℝ → ℝ, F = fun n p =>
    P.total he u (V.seq n) (Complex.exp (p.2 * Complex.I)) (z p.1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ × ℝ → ℝ, W = fun n p => χ (z p.1) * deriv (fun a : ℝ =>
    P.total he u (V.seq n) (Complex.exp (p.2 * Complex.I)) (z p.1 + a • w p.1)) 0 := ⟨_, rfl⟩
  choose L hL hL' using fun n => P.exists_clm_deriv_total he hu hz (V.contMDiff_seq n)
    (isSmoothField_slice hw t) t
  have hW' (n : ℕ) : W n (t, 0) = χ (z t) * L n (1, 0, 0) := by
    rw [← hL]
    simp [hW]
  -- properties of all combinations follow from those of the terms
  have hlin {Q : (ℝ × ℝ → ℝ) → Prop} (h0 : Q 0) (hadd : ∀ f g, Q f → Q g → Q (f + g))
      (hsmul : ∀ (r : ℝ) f, Q f → Q (r • f)) {F : ℕ → ℝ × ℝ → ℝ} (hF : ∀ n, Q (F n)) (c : ℕ →₀ ℝ) :
      Q (Finsupp.linearCombination ℝ F c) := by
    induction c using Finsupp.induction_linear with
    | zero => simpa
    | add f g hf hg => simpa using hadd _ _ hf hg
    | single n b => simpa using hsmul _ _ (hF n)
  have hsum (F : ℕ → ℝ × ℝ → ℝ) (c : ℕ →₀ ℝ) (p : ℝ × ℝ) :
      Finsupp.linearCombination ℝ F c p = c.sum fun n b => b * F n p := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have hF1 (n : ℕ) : ContDiff ℝ ∞ (F n) := by
    have h1 := (P.contDiff_total_variation he hu hz hw (V.contMDiff_seq n)).comp
      (f := fun p : ℝ × ℝ => (p, (0 : ℝ))) (by fun_prop)
    simpa [hF, Function.comp_def] using h1
  have hF2 (n : ℕ) : F n (t, 0) = P.total he u (V.seq n) 1 (z t) := by simp [hF]
  have hg {x' : MonopoleFloer.Field Y} (hx' : IsSmoothField x') {α : ℝ} (h : ∀ n,
      P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x' = F n (t, 0)) :=
    P.exists_eq_gaugeField_of_seq he hu V (hzs t) hx' (Complex.norm_exp_ofReal_mul_I α)
      fun n => (h n).trans (hF2 n)
  have hs (a b : ℝ) : IsSmoothField (a • w t + b • timeDeriv 1 z t) := by
    have h1 := isSmoothField_smul (isSmoothField_slice hw t) a
    have h2 := isSmoothField_smul (isSmoothField_slice
      (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t) b
    exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩
  have hsf (r : ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (r • f) :=
    (r • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf
  have key := exists_forall_eq_fderiv (V := ℕ →₀ ℝ) (y := Finsupp.linearCombination ℝ F)
    (W := Finsupp.linearCombination ℝ W)
    (m := fun p => deriv (fun a : ℝ => χ (z p.1 + a • w p.1)) 0) (t₀ := t)
    (hlin contDiff_const (fun _ _ => .add) (fun r _ hf => hf.const_smul r) hF1)
    (hlin continuous_const (fun _ _ => .add) (fun r _ hf => hf.const_smul r) fun n =>
      hW ▸ P.continuous_mul_deriv_total he hχ hz hw hu (V.contMDiff_seq n))
    (hχ.continuous_deriv he hz hw)
    (hlin (Q := fun f => IntegrableOn f (univ ×ˢ Icc (-π) π) volume) integrableOn_zero
      (fun _ _ hf hg => hf.add hg) (fun r _ hf => hf.smul r) fun n => hW ▸
        P.integrableOn_mul_deriv_total he hχ hz hw hu (V.contMDiff_seq n) hi hR (-π) π)
    (hχ.integrableOn_deriv he hz hw hd _ _) (fun c r => ?_) (fun p hp hp' => ?_) ?_
      (fun p hp => ?_)
  · -- the variation at the time `t`
    obtain ⟨q, hq⟩ := key
    have h1 (n : ℕ) : L n (χ (z t), -q.1, -q.2) = 0 := by
      have h2 : W n (t, 0) = fderiv ℝ (F n) (t, 0) q := by simpa using hq (Finsupp.single n 1)
      have h3 : ((χ (z t), -q.1, -q.2) : ℝ × ℝ × ℝ) = χ (z t) • (1, 0, 0) - (0, q) := by
        ext <;> simp
      rw [h3, map_sub, map_smul, smul_eq_mul, ← hW', h2, ← hL', hF, sub_self]
    obtain ⟨⟨f, hf, hf'⟩, -⟩ := P.exists_eq_orbitDirection_of_seq he hu V (hzs t) (hs _ _) (-q.2)
      fun n => (hL n (χ (z t), -q.1, -q.2)).trans (h1 n)
    refine ⟨(χ (z t))⁻¹ * q.1, (χ (z t))⁻¹ • f, hsf _ hf, ?_⟩
    rw [← smul_orbitDirection he u _ hf, ← hf', smul_add, smul_smul, inv_mul_cancel₀ hχt]
    module
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (h c r)
    simp only [hsum, hF, hW, Finsupp.mul_sum, mul_left_comm]
  · -- the surface is injective
    have h1 (n : ℕ) : F n p = F n (t, 0) := by simpa using hp' (Finsupp.single n 1)
    obtain ⟨⟨g, hg1, hg2⟩, h2⟩ := hg (hzs p.1) fun n =>
      (congrFun (congrFun hF n) p).symm.trans (h1 n)
    have h3 := hinj _ _ g hg1 hg2
    have h4 := congrArg Complex.re (h2 (by rw [h3]) h0)
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hp.2.1, Real.pi_pos])
        (by linarith [hp.2.2, Real.pi_pos])] at h4
    exact Prod.ext h3 h4
  · -- the limits do not lie on the surface
    have hlim {l : Filter ℝ} {x' : MonopoleFloer.Field Y} (hx' : IsSmoothField x')
        (hl : TendsToField e l z x') (hne : ∀ g ∈ gaugeGroup Y, z t ≠ gaugeField he u g x') :
        ∃ ζ : (ℕ →₀ ℝ) → ℝ → ℝ, (∀ v, TendstoUniformlyOn
          (fun t α => Finsupp.linearCombination ℝ F v (t, α)) (ζ v) l (Icc (-π) π)) ∧
            ∀ α ∈ Icc (-π) π, ∃ v, ζ v α ≠ Finsupp.linearCombination ℝ F v (t, 0) := by
      refine ⟨fun v => Finsupp.linearCombination ℝ (fun n (α : ℝ) =>
        P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x') v, fun v => ?_, fun α _ => ?_⟩
      · induction v using Finsupp.induction_linear with
        | zero => exact Metric.tendstoUniformlyOn_iff.2 fun ε hε => .of_forall fun t α _ => by simpa
        | add f g hf hg =>
          simp only [map_add, Pi.add_apply]
          exact hf.add hg
        | single n b =>
          simp only [Finsupp.linearCombination_single, hF]
          exact (uniformContinuous_const_smul b).comp_tendstoUniformlyOn
            (P.tendstoUniformlyOn_total he hu hz (V.contMDiff_seq n) hR hx' hl (Icc (-π) π))
      · by_contra! H
        obtain ⟨⟨g, hg1, hg2⟩, -⟩ := hg hx' (α := α) fun n => by simpa using H (Finsupp.single n 1)
        refine hne _ (inv_mem_gaugeGroup hg1) ?_
        rw [hg2, gaugeField_gaugeField hu.2 (inv_mem_gaugeGroup hg1) hg1]
        have h1 (y : Y) : g y * (g y)⁻¹ = 1 :=
          mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg1.2 y]))
        simp only [h1, gaugeField_one]
    rintro l (rfl | rfl)
    exacts [hlim hx hzx fun g hg => (hends g hg).1, hlim hy hzy fun g hg => (hends g hg).2]
  · -- the surface is immersed
    have h1 (n : ℕ) : L n (0, p) = 0 := by
      have h2 := hp (Finsupp.single n 1)
      rwa [Finsupp.linearCombination_single, one_smul, hF, hL'] at h2
    obtain ⟨⟨f, hf, hf'⟩, h2⟩ := P.exists_eq_orbitDirection_of_seq he hu V (hzs t) (hs _ _) p.2
      fun n => (hL n (0, p)).trans (h1 n)
    rcases eq_or_ne p.1 0 with h3 | h3
    · exact Prod.ext h3 (h2 (by simp [h3]) h0)
    · refine absurd ?_ (himm t (p.1⁻¹ • f) (hsf _ hf))
      rw [← smul_orbitDirection he u _ hf, ← hf', zero_smul, zero_add, inv_smul_smul₀ h3]

end PhaseAtlas

end FurtherProofs.MonopoleKnot
