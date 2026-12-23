/-
Transports along two loops which span a torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TwistedPair
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Path
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Holonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Holonomies of a product of two loops

The transports of a connection along the two ways round a square differ by at most the integral of
its curvature.  If a smooth map of the square carries opposite sides to each other by elements of
the group of a twist, then the holonomies of the two loops commute, up to the sign of the twist and
this integral.

A unit quaternion which nearly commutes with two unit quaternions is nearly real, if these two are
nearly imaginary and nearly orthogonal.  By the signs this is so for the holonomies of loops whose
values of the twist do not commute.

## Main results

* `FurtherProofs.PropertyP.norm_transport_mul_sub_le`: the two ways round a square.
* `FurtherProofs.PropertyP.norm_holonomy_mul_sub_le`: the holonomies of the two loops of a torus.
* `FurtherProofs.PropertyP.norm_im_le_of_commute`: the quaternion which is nearly real.
-/

open scoped ContDiff Quaternion Manifold
open Set MeasureTheory Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

section Quaternions

/-- A quaternion which nearly anticommutes with a unit quaternion is nearly imaginary. -/
theorem two_mul_abs_re_le {x s : ℍ[ℝ]} (hs : ‖s‖ = 1) : 2 * |x.re| ≤ ‖x * s + s * x‖ := by
  have h1 : s.re ^ 2 + s.imI ^ 2 + s.imJ ^ 2 + s.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hs, mul_one]
  have h2 : ((x * s + s * x) * star s).re = 2 * x.re := by
    simp
    linear_combination 2 * x.re * h1
  have h3 := abs_re_le_norm ((x * s + s * x) * star s)
  rwa [h2, abs_mul, abs_two, norm_mul, norm_star, hs, mul_one] at h3

/-- **A holonomy which is nearly real.**  It nearly commutes with `a` and `b`, which nearly
anticommute with unit quaternions `s` and `r`; and `b` nearly commutes with `s`. -/
theorem norm_im_le_of_commute {g a b r s : ℍ[ℝ]} {δ : ℝ} (hg : ‖g‖ = 1) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (has : ‖a * s + s * a‖ ≤ δ)
    (hbs : ‖b * s - s * b‖ ≤ δ) (hbr : ‖b * r + r * b‖ ≤ δ) (hga : ‖g * a - a * g‖ ≤ δ)
    (hgb : ‖g * b - b * g‖ ≤ δ) : ‖g.im‖ ≤ 4 * δ := by
  have hg1 : ‖g.im‖ ≤ 1 := (norm_im_le g).trans_eq hg
  rcases le_or_gt 1 (4 * δ) with hδ | hδ
  · exact hg1.trans hδ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans has
  -- the anticommutator of the two quaternions
  have hm : ‖a * b + b * a‖ ≤ 1 := by
    have h1 : 2 * |(a * b + b * a).re| ≤ 4 * δ := by
      refine (two_mul_abs_re_le hs).trans ?_
      have h2 : (a * b + b * a) * s + s * (a * b + b * a) = a * (b * s - s * b) +
          (a * s + s * a) * b + (b * (a * s + s * a) - (b * s - s * b) * a) := by noncomm_ring
      rw [h2]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_sub_le _ _)).trans ?_)
      simp only [norm_mul, ha, hb]
      linarith
    have h3 : (a * b + b * a).im = (2 * a.re) • b.im + (2 * b.re) • a.im := by
      ext <;> simp <;> ring
    have h4 : ‖(a * b + b * a).im‖ ≤ 2 * δ := by
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      have h5 := mul_le_mul ((two_mul_abs_re_le hs).trans has) ((norm_im_le b).trans_eq hb)
        (norm_nonneg _) hδ0
      have h6 := mul_le_mul ((two_mul_abs_re_le hr).trans hbr) ((norm_im_le a).trans_eq ha)
        (norm_nonneg _) hδ0
      linarith
    have h5 : ‖((a * b + b * a).re : ℍ[ℝ])‖ = |(a * b + b * a).re| := by
      rw [Quaternion.norm_coe, Real.norm_eq_abs]
    calc ‖a * b + b * a‖ = ‖((a * b + b * a).re : ℍ[ℝ]) + (a * b + b * a).im‖ := by
          rw [Quaternion.re_add_im]
      _ ≤ 2 * δ + 2 * δ := (norm_add_le _ _).trans (add_le_add (by linarith) h4)
      _ ≤ 1 := by linarith
  have h7 : ∀ c : ℍ[ℝ], g.im * c - c * g.im = g * c - c * g := fun c => by
    have h8 : g.im = g - (g.re : ℍ[ℝ]) := by rw [eq_sub_iff_add_eq', Quaternion.re_add_im]
    rw [h8, sub_mul, mul_sub, Quaternion.coe_commutes g.re c]
    abel
  have h8 := norm_le_of_norm_anticommutator_le (v := g.im) (by simp) ha hb hm
  rw [h7, h7] at h8
  linarith

end Quaternions

section Square

variable {α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]}

theorem IsConnectionOn.isImaginaryPath (hα : IsConnectionOn α univ) {c : ℝ → ℝ × ℝ}
    (hc : Continuous c) (v : ℝ × ℝ) : IsImaginaryPath fun s => α (c s) v :=
  ⟨((contDiffOn_univ.1 hα.contDiffOn).continuous.comp hc).clm_apply continuous_const,
    fun _ => hα.re _ _ (mem_univ _)⟩

theorem continuous_formCurvature (hα : ContDiff ℝ ∞ α) (v w : ℝ × ℝ) :
    Continuous fun x => formCurvature α x v w := by
  have h1 := hα.continuous_fderiv (by simp)
  have h2 := hα.continuous
  simp only [formCurvature, Ring.lie_def]
  fun_prop

/-- **The two ways round a square** are the ends of a path on the unit sphere which is no longer
than the integral of the curvature. -/
theorem exists_path_transport (hα : IsConnectionOn α univ) : ∃ z z' : ℝ → ℍ[ℝ], Continuous z' ∧
    (∀ s, HasDerivAt z (z' s) s ∧ ‖z s‖ = 1 ∧
      ‖z' s‖ ≤ ∫ t in (0 : ℝ)..1, ‖formCurvature α (s, t) (1, 0) (0, 1)‖) ∧
    z 0 = transport (fun t => α (0, t) (0, 1)) 1 ∧
    transport (fun s => α (s, 1) (1, 0)) 1 * z 1 =
      transport (fun t => α (1, t) (0, 1)) 1 * transport (fun s => α (s, 0) (1, 0)) 1 := by
  have hc : ContDiff ℝ ∞ α := contDiffOn_univ.1 hα.contDiffOn
  have h0 := hα.isImaginaryPath (c := fun s => (s, 0)) (by fun_prop) (1, 0)
  have h1 := hα.isImaginaryPath (c := fun s => (s, 1)) (by fun_prop) (1, 0)
  have hv : ∀ s, IsImaginaryPath fun t => α (s, t) (0, 1) := fun s =>
    hα.isImaginaryPath (c := fun t => (s, t)) (by fun_prop) (0, 1)
  have hF := (continuous_formCurvature hc (1, 0) (0, 1)).norm
  -- a frame which is parallel in the second direction and `1` below
  obtain ⟨g, hg, hg0⟩ := exists_isFrameAlong (j := ContinuousLinearMap.inr ℝ ℝ ℝ) hα isOpen_univ
    (fun x _ s s' => by
      have h := formCurvature_smul_smul α x (ContinuousLinearMap.inr ℝ ℝ ℝ 1) s s'
      rwa [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h)
    (σ := Prod.snd) (fun x s => by simp) contDiff_snd (fun _ _ _ _ => mem_univ _)
    (h := fun _ => 1) contDiffOn_const (fun _ _ => norm_one)
  have hgc : ContDiff ℝ ∞ g := contDiffOn_univ.1 hg.contDiffOn
  have hgd : ∀ x, HasFDerivAt g (fderiv ℝ g x) x := fun x =>
    (hgc.differentiable (by simp) _).hasFDerivAt
  have hgn : ∀ x, ‖g x‖ = 1 := fun x => hg.norm_eq_one x (mem_univ _)
  have hgt : ∀ s t, g (s, t) = transport (fun t => α (s, t) (0, 1)) t := fun s t => by
    have h := (hv s).eq_transport_mul (u := fun t => g (s, t)) (fun t => by
      have h3 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
      have h4 := (hgd _).comp_hasDerivAt t h3
      rwa [show ((0 : ℝ), (1 : ℝ)) = ContinuousLinearMap.inr ℝ ℝ ℝ 1 by simp,
        hg.fderiv_eq _ _ (mem_univ _)] at h4) t
    rw [h, hg0 _ (mem_univ _) rfl, mul_one]
  have hline : ∀ s t : ℝ, HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) s := fun s t =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  -- the first component of the form in this frame
  have hw0 : ∀ s, gaugeForm g α (s, 0) (1, 0) = α (s, 0) (1, 0) := fun s => by
    have h2 : fderiv ℝ g (s, 0) (1, 0) = 0 := by
      have h3 := (hgd (s, 0)).comp_hasDerivAt s (hline s 0)
      refine h3.unique (?_ : HasDerivAt _ _ _)
      rw [show g ∘ (fun s : ℝ => (s, (0 : ℝ))) = fun _ => 1 from
        funext fun s => hg0 _ (mem_univ _) rfl]
      exact hasDerivAt_const _ _
    rw [gaugeForm_apply, h2, hg0 _ (mem_univ _) rfl]
    simp
  have hw : ∀ s, ‖gaugeForm g α (s, 1) (1, 0) - α (s, 0) (1, 0)‖ ≤
      ∫ t in (0 : ℝ)..1, ‖formCurvature α (s, t) (1, 0) (0, 1)‖ := fun s => by
    have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => gaugeForm g α (s, t) (1, 0))
        ((g (s, t))⁻¹ * formCurvature α (s, t) (0, 1) (1, 0) * g (s, t)) t := fun t => by
      have h3 := hg.hasDerivAt_gaugeForm hα isOpen_univ (x := (s, 0)) (s := (1 : ℝ)) (τ := t)
        (mem_univ _) (1, 0)
      simpa using h3
    rw [← hw0 s]
    refine norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
      (fun t _ => (h2 t).continuousAt.continuousWithinAt)
      (fun t _ => (h2 t).differentiableAt.differentiableWithinAt) (.of_forall fun t _ => ?_)
      ((hF.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).intervalIntegrable _ _)
    rw [(h2 t).deriv, norm_mul, norm_mul, norm_inv, hgn, inv_one, one_mul, mul_one,
      formCurvature_swap, norm_neg]
  -- the transports along the two ways
  set u := transport fun s => α (s, 0) (1, 0) with hu
  set v := transport fun s => α (s, 1) (1, 0) with hv'
  have h2 (s : ℝ) : g (s, 1) * gaugeForm g α (s, 1) (1, 0) =
      α (s, 1) (1, 0) * g (s, 1) + fderiv ℝ g (s, 1) (1, 0) := by
    have h3 : g (s, 1) ≠ 0 := norm_ne_zero_iff.1 (by simp [hgn])
    rw [gaugeForm_apply, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h3,
      one_mul, one_mul]
  refine ⟨fun s => star (v s) * g (s, 1) * u s, fun s => star (v s) *
    (α (s, 1) (1, 0) * g (s, 1) + fderiv ℝ g (s, 1) (1, 0) - g (s, 1) * α (s, 0) (1, 0)) * u s,
    ?_, fun s => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have h3 := hgc.continuous_fderiv (by simp)
    have h4 := hgc.continuous
    have h5 := hc.continuous
    have h6 : Continuous u := continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_transport h0.continuous s).continuousAt
    have h7 : Continuous v := continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_transport h1.continuous s).continuousAt
    fun_prop
  · refine (((h1.hasDerivAt_star_transport s).mul ((hgd (s, 1)).comp_hasDerivAt s
      (hline s 1))).mul (hasDerivAt_transport h0.continuous s)).congr_deriv ?_
    simp only [← hv', ← hu, Function.comp_apply, Pi.mul_apply]
    noncomm_ring
  · rw [norm_mul, norm_mul, norm_star, hgn, hu, hv', h0.norm_transport, h1.norm_transport, one_mul,
      one_mul]
  · beta_reduce
    rw [← h2, ← mul_sub, norm_mul, norm_mul, norm_mul, norm_star, hgn, hu, hv', h0.norm_transport,
      h1.norm_transport, one_mul, one_mul, mul_one]
    exact hw s
  · simp only [hu, hv', transport_zero h0.continuous, transport_zero h1.continuous, hgt, star_one,
      one_mul, mul_one]
  · rw [← hgt, ← mul_assoc, ← mul_assoc, hv', h1.transport_mul_star, one_mul]

/-- **The two ways round a square.** -/
theorem norm_transport_mul_sub_le (hα : IsConnectionOn α univ) :
    ‖transport (fun t => α (1, t) (0, 1)) 1 * transport (fun s => α (s, 0) (1, 0)) 1 -
        transport (fun s => α (s, 1) (1, 0)) 1 * transport (fun t => α (0, t) (0, 1)) 1‖ ≤
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖formCurvature α (s, t) (1, 0) (0, 1)‖ := by
  obtain ⟨z, z', -, hz, h0, h1⟩ := exists_path_transport hα
  have hF := (continuous_formCurvature (contDiffOn_univ.1 hα.contDiffOn) (1, 0) (0, 1)).norm
  rw [← h0, ← h1, ← mul_sub, norm_mul,
    (hα.isImaginaryPath (c := fun s => (s, 1)) (by fun_prop) (1, 0)).norm_transport, one_mul]
  exact norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    (fun s _ => (hz s).1.continuousAt.continuousWithinAt)
    (fun s _ => (hz s).1.differentiableAt.differentiableWithinAt)
    (.of_forall fun s _ => (hz s).1.deriv ▸ (hz s).2.2)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _
      _).intervalIntegrable _ _)

/-- **A square whose opposite sides are conjugate.** -/
theorem norm_inv_mul_transport_mul_sub_le (hα : IsConnectionOn α univ) {p r : ℍ[ℝ]}
    (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) {ε : ℝ} (hε : p * r = ε • (r * p))
    (h1 : ∀ t, α (1, t) (0, 1) = p * α (0, t) (0, 1) * p⁻¹)
    (h2 : ∀ s, α (s, 1) (1, 0) = r * α (s, 0) (1, 0) * r⁻¹) :
    ‖(p⁻¹ * transport (fun s => α (s, 0) (1, 0)) 1) *
          (r⁻¹ * transport (fun t => α (0, t) (0, 1)) 1) -
        ε • ((r⁻¹ * transport (fun t => α (0, t) (0, 1)) 1) *
          (p⁻¹ * transport (fun s => α (s, 0) (1, 0)) 1))‖ ≤
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖formCurvature α (s, t) (1, 0) (0, 1)‖ := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have h3 := norm_transport_mul_sub_le hα
  simp only [h1, h2] at h3
  rw [(hα.isImaginaryPath (c := fun t => (0, t)) (by fun_prop) (0, 1)).transport_conj hp0,
    (hα.isImaginaryPath (c := fun s => (s, 0)) (by fun_prop) (1, 0)).transport_conj hr0] at h3
  refine le_trans (le_of_eq ?_) h3
  set a := transport (fun s => α (s, 0) (1, 0)) 1
  set b := transport (fun t => α (0, t) (0, 1)) 1
  have h4 : p * b * p⁻¹ * a - r * a * r⁻¹ * b =
      -(r * p * ((p⁻¹ * a) * (r⁻¹ * b) - ε • ((r⁻¹ * b) * (p⁻¹ * a)))) := by
    have h5 : r * p * (p⁻¹ * a * (r⁻¹ * b)) = r * a * r⁻¹ * b := by
      simp only [mul_assoc, mul_inv_cancel_left₀ hp0]
    have h6 : r * p * (ε • (r⁻¹ * b * (p⁻¹ * a))) = p * b * p⁻¹ * a := by
      rw [mul_smul_comm, ← smul_mul_assoc, ← hε]
      simp only [mul_assoc, mul_inv_cancel_left₀ hr0]
    rw [mul_sub, h5, h6]
    abel
  rw [h4, norm_neg, norm_mul, norm_mul, hp, hr, one_mul, one_mul]

end Square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : ι → M → ℍ[ℝ]}

/-- **The holonomies of the two loops of a torus** commute, up to the sign of the twist and the
integral of the curvature.  The torus is a square whose opposite sides correspond under `g`, `h`. -/
theorem norm_holonomy_mul_sub_le (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hq : ∀ g, ‖q g‖ = 1) (hA : IsConnection I q A) {σ : ℝ × ℝ → M}
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ σ) {g h : G} (h1 : ∀ t, σ (1, t) = g • σ (0, t))
    (h2 : ∀ s, σ (s, 1) = h • σ (s, 0)) {ε : ℝ} (hε : q g * q h = ε • (q h * q g)) :
    ‖((q g)⁻¹ * transport (fun s => formPullback he σ A (s, 0) (1, 0)) 1) *
          ((q h)⁻¹ * transport (fun t => formPullback he σ A (0, t) (0, 1)) 1) -
        ε • (((q h)⁻¹ * transport (fun t => formPullback he σ A (0, t) (0, 1)) 1) *
          ((q g)⁻¹ * transport (fun s => formPullback he σ A (s, 0) (1, 0)) 1))‖ ≤
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ‖formCurvature (formPullback he σ A) (s, t) (1, 0) (0, 1)‖ := by
  have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I σ x := fun x =>
    (hσ x).mdifferentiableAt (by simp)
  have hline : ∀ {c : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ}, HasDerivAt c v s →
      formPullback he σ A (c s) v = formPullback he (fun s => σ (c s)) A s 1 := fun {c v s} hc => by
    have h3 := DFunLike.congr_fun (formPullback_comp (he := he) (A := A) (hd (c s))
      hc.differentiableAt) (1 : ℝ)
    rw [ContinuousLinearMap.comp_apply, hc.hasFDerivAt.fderiv] at h3
    exact Eq.trans (by simp) h3.symm
  have hx : ∀ s t : ℝ, HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) s := fun s t =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hy : ∀ s t : ℝ, HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t := fun s t =>
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  refine norm_inv_mul_transport_mul_sub_le ⟨contDiffOn_formPullback isOpen_univ hσ.contMDiffOn
    fun i => (hA i).1, fun x v _ => re_formPullback (fun i x => (hA i).2.1 x) v⟩ (hq g) (hq h) hε
    (fun t => ?_) fun s => ?_
  · rw [hline (hy 1 t), hline (hy 0 t), ← formPullback_smul ht hA]
    · simp only [h1]
    · exact (hd _).comp t (hy 0 t).differentiableAt.mdifferentiableAt
  · rw [hline (hx s 1), hline (hx s 0), ← formPullback_smul ht hA]
    · simp only [h2]
    · exact (hd _).comp s (hx s 0).differentiableAt.mdifferentiableAt

end FurtherProofs.PropertyP
