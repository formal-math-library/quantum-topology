/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Analysis/Calculus/FDeriv/Equiv.lean
  Copyright (c) 2019 Jeremy Avigad. Authors: Jeremy Avigad, Sébastien Gouëzel, Yury Kudryashov
-/
/-
An oriented surface turned to leave its boundary in the zero direction of a tube.
-/
import Canon.Lemmas.Braid.AngularForm
import Canon.Lemmas.GordonLitherland.LinkAngle
import Canon.Lemmas.GordonLitherland.OrientedSlope
import Canon.Lemmas.GordonLitherland.TubeRotation
import Canon.Lemmas.Knot.SeifertMatrixPushOff
import Canon.Lemmas.Knot.SeifertSurfaceFamily
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# An oriented surface turned at its boundary

In a tube whose parallels have linking integral zero with the whole link, the inward field of an
oriented surface of the link does not wind, because its normal push-offs do not link the link.
So an ambient isotopy that fixes the link makes the surface leave along the zero direction.

## Main results

* `Knot.GordonLitherland.exists_inwardAngle`: the angle of the inward field is periodic.
* `Knot.GordonLitherland.exists_turnedSurface`: the turned surface, with the same Seifert matrix.
-/

open scoped Manifold ContDiff Topology InnerProductSpace ComplexConjugate
open Set Filter

namespace Knot.GordonLitherland

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {G : Set E3} {ν : E3 → E3}

/-- The image of a positive tangent cone under the differential of a map lies in the positive
tangent cone of the image. -/
theorem mapsTo_posTangentConeAt_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {s : Set E} {x : E}
    (h : HasFDerivWithinAt f f' s x) :
    MapsTo f' (posTangentConeAt s x) (posTangentConeAt (f '' s) (f x)) := by
  intro y hy
  rcases exists_fun_of_mem_tangentConeAt hy with ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩
  refine mem_tangentConeAt_of_seq l c (fun n => f (x + d n) - f x) ?_ ?_ ?_
  · rw [tendsto_sub_nhds_zero_iff]
    refine h.continuousWithinAt.tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, hds⟩
    simpa using tendsto_const_nhds.add hd₀
  · exact hds.mono fun n hn => ⟨x + d n, hn, by simp⟩
  · exact h.lim hd₀ hds (c := fun n => ((c n : NNReal) : ℝ)) hcd

/-- On the core of a tube the differential of the disc coordinate vanishes only on tangent
vectors of the core. -/
theorem exists_eq_smul_deriv_of_fderiv_discCoordE_eq_zero (T : Tube L) (j : Fin n) (t : ℝ)
    {a : E3} (h : fderiv ℝ (T.discCoordE j) (L j t) a = 0) :
    ∃ c : ℝ, a = c • deriv (L j) t := by
  obtain ⟨⟨τ, w⟩, hv⟩ : ∃ v : ℝ × ℂ, fderiv ℝ (T j) (t, 0) v = a := by
    obtain ⟨v, hv⟩ := (T.mfderiv_self_bijective j (t, 0)).2 a
    rw [mfderiv_eq_fderiv] at hv
    exact ⟨v, hv⟩
  have hw : w = 0 := by
    rw [← T.core j t, ← hv, T.fderiv_discCoordE_apply] at h
    exact h
  subst hw
  refine ⟨τ, ?_⟩
  have hL : HasDerivAt (L j) (fderiv ℝ (T j) (t, 0) (1, 0)) t := by
    have h1 := (((T.contDiff_apply j).differentiable (by simp)) (t, 0)).hasFDerivAt.comp_hasDerivAt
      t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (T.core j s).symm)
  rw [hL.deriv, ← hv, ← map_smul]
  simp [-map_smul]

/-- An argument lifts the class of twice the argument of a product. -/
theorem exists_arg_eq_add {z w : ℂ} {Θ : ℝ}
    (hz : z = (‖z‖ : ℂ) * Complex.exp ((Θ : ℂ) * Complex.I)) (hz0 : z ≠ 0) (hw : w ≠ 0) :
    ∃ k : ℤ, Θ + (w / z).arg - w.arg = 2 * Real.pi * k := by
  have hq : w / z ≠ 0 := div_ne_zero hw hz0
  have e : (‖z‖ : ℂ) * Complex.exp ((Θ : ℂ) * Complex.I) *
      ((‖w / z‖ : ℂ) * Complex.exp (((w / z).arg : ℂ) * Complex.I)) = w := by
    rw [← hz, Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hz0]
  have h1 : (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) =
      (‖w‖ : ℂ) * Complex.exp (((Θ + (w / z).arg : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.norm_mul_exp_arg_mul_I, Complex.ofReal_add, add_mul, Complex.exp_add]
    conv_lhs => rw [← e]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← norm_mul, mul_div_cancel₀ _ hz0]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by simpa using hw) h1).symm
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  linarith

/-- **The inward field does not wind.**  In a tube with zero parallels the disc coordinate sends
the inward field of an oriented surface of the link to positive multiples of `exp (iθ)` for
periodic smooth functions `θ`. -/
theorem exists_inwardAngle (T : Tube L)
    (hT : ∀ j, ∑ i, linkingIntegral (L i) (fun t => T j (t, 1)) = 0)
    (hG : IsSeifertMatrix.IsOrientedSurface L G ν) (j : Fin n) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Function.Periodic θ (2 * Real.pi) ∧
      ∀ t, ∃ r : ℝ, 0 < r ∧
        fderiv ℝ (T.discCoordE j) (L j t) (cross (ν (L j t)) (deriv (L j) t)) =
          (r : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  obtain ⟨-, hint, hedge, hν, hν1, ho⟩ := id hG
  set U : Set E3 := range (T j) with hU
  have hUo : IsOpen U := T.isOpen_range j
  have hLU : ∀ t, L j t ∈ U := fun t => ⟨(t, 0), T.core j t⟩
  have hdisc := T.contDiffOn_discCoordE j
  have hTd : ContDiff ℝ ∞ (deriv (L j)) := (contDiff_infty_iff_deriv.1 (L.contDiff j)).2
  have hdper : Function.Periodic (deriv (L j)) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const (L j) (2 * Real.pi) t]
    exact congrArg (fun g => deriv g t) (funext fun s => L.periodic j s)
  set D : ℝ → E3 →L[ℝ] ℂ := fun t => fderiv ℝ (T.discCoordE j) (L j t) with hD
  have hDs : ContDiff ℝ ∞ D := contDiff_iff_contDiffAt.2 fun t =>
    ((hdisc.fderiv_of_isOpen hUo (m := ∞) (by simp)).contDiffAt (hUo.mem_nhds (hLU t))).comp t
      (L.contDiff j).contDiffAt
  have hker : ∀ t a, D t a = 0 → ∃ c : ℝ, a = c • deriv (L j) t := fun t a =>
    exists_eq_smul_deriv_of_fderiv_discCoordE_eq_zero T j t
  set z : ℝ → ℂ := fun t => D t (ν (L j t)) with hz
  set z₂ : ℝ → ℂ := fun t => D t (cross (ν (L j t)) (deriv (L j) t)) with hz₂
  have hzs : ContDiff ℝ ∞ z := hDs.clm_apply (hν.comp (L.contDiff j))
  have hz₂s : ContDiff ℝ ∞ z₂ :=
    hDs.clm_apply (contDiff_cross (hν.comp (L.contDiff j)) hTd)
  have hzp : Function.Periodic z (2 * Real.pi) := fun t => by simp only [hz, hD, L.periodic j t]
  have hz₂p : Function.Periodic z₂ (2 * Real.pi) := fun t => by
    simp only [hz₂, hD, L.periodic j t, hdper t]
  have horth : ∀ t, ⟪ν (L j t), deriv (L j) t⟫_ℝ = 0 := fun t => hG.inner_eq_zero (hG.link_mem j t)
    (BallCurve.hasDerivAt_mem_tangentConeAt
      ((L.contDiff j).differentiable (by simp) t).hasDerivAt fun s => hG.link_mem j s)
  have hone : ∀ t, ⟪ν (L j t), ν (L j t)⟫_ℝ = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, hν1 _ (hG.link_mem j t), one_pow]
  have hz0 : ∀ t, z t ≠ 0 := fun t h => by
    obtain ⟨c, hc⟩ := hker t _ h
    have := hone t
    nth_rewrite 2 [hc] at this
    rw [inner_smul_right, horth t, mul_zero] at this
    exact zero_ne_one this
  have hratio : ∀ t (c : ℝ), z₂ t ≠ (c : ℂ) * z t := fun t c h => by
    obtain ⟨a, ha⟩ := hker t (cross (ν (L j t)) (deriv (L j) t) - c • ν (L j t)) (by
      rw [map_sub, map_smul, Complex.real_smul, sub_eq_zero]
      exact h)
    have hc : c = 0 := by
      have h0 : ⟪ν (L j t), cross (ν (L j t)) (deriv (L j) t)⟫_ℝ = 0 := by
        rw [real_inner_comm, inner_cross_left]
      have := congrArg (fun x => ⟪ν (L j t), x⟫_ℝ) ha
      simp only [inner_sub_right, inner_smul_right, hone t, horth t, h0] at this
      linarith
    rw [hc, zero_smul, sub_zero] at ha
    exact (hG.cross_mem_posTangentConeAt j t).2 a ha
  -- the polar angle of the normal
  obtain ⟨Θ, k, hΘ, hΘp, hpol⟩ := Link.AngularForm.exists_polar_angle
    (x := fun t => (z t).re) (y := fun t => (z t).im)
    (Complex.reCLM.contDiff.comp hzs) (Complex.imCLM.contDiff.comp hzs)
    (fun t => congrArg Complex.re (hzp t)) (fun t => congrArg Complex.im (hzp t))
    (fun t => by
      have := Complex.normSq_pos.2 (hz0 t)
      rw [Complex.normSq_apply] at this
      nlinarith)
  have hzpol : ∀ t, z t = (‖z t‖ : ℂ) * Complex.exp ((Θ t : ℂ) * Complex.I) := fun t => by
    have hn : ‖z t‖ = √((z t).re ^ 2 + (z t).im ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
    rw [hn]
    obtain ⟨hre, him⟩ := hpol t
    apply Complex.ext
    · simpa [Complex.exp_ofReal_mul_I_re] using hre
    · simpa [Complex.exp_ofReal_mul_I_im] using him
  -- a push-off along the normal, off the surface, close to the tangent direction
  have hclose : ∀ t₀ : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝 t₀, 0 < q.1 →
      L j q.2 + q.1 • ν (L j q.2) ∈ U ∧
        0 < (T.discCoordE j (L j q.2 + q.1 • ν (L j q.2)) * conj (z q.2)).re := by
    intro t₀
    set p := L j t₀ with hp
    have hda : HasStrictFDerivAt (T.discCoordE j) (D t₀) p :=
      (hdisc.contDiffAt (hUo.mem_nhds (hLU t₀))).hasStrictFDerivAt (by simp)
    set η := ‖z t₀‖ / 2 with hη
    have hz00 : 0 < ‖z t₀‖ := norm_pos_iff.2 (hz0 t₀)
    have hlim : Tendsto (fun q : ℝ × ℝ => (L j q.2 + q.1 • ν (L j q.2), L j q.2))
        (𝓝 0 ×ˢ 𝓝 t₀) (𝓝 (p, p)) := by
      rw [← nhds_prod_eq]
      have hc : Continuous fun q : ℝ × ℝ => (L j q.2 + q.1 • ν (L j q.2), L j q.2) :=
        (((L.contDiff j).continuous.comp continuous_snd).add (continuous_fst.smul
          (hν.continuous.comp ((L.contDiff j).continuous.comp continuous_snd)))).prodMk
            ((L.contDiff j).continuous.comp continuous_snd)
      simpa using hc.tendsto (0, t₀)
    have hpos : ∀ᶠ t in 𝓝 t₀,
        0 < (D t₀ (ν (L j t)) * conj (z t)).re - η * ‖z t‖ := by
      refine ContinuousAt.eventually_lt (f := fun _ => (0 : ℝ)) continuousAt_const ?_ ?_
      · exact ((Complex.continuous_re.comp (((D t₀).continuous.comp (hν.continuous.comp
          (L.contDiff j).continuous)).mul (Complex.continuous_conj.comp hzs.continuous))).sub
            (continuous_const.mul hzs.continuous.norm)).continuousAt
      · show 0 < (z t₀ * conj (z t₀)).re - η * ‖z t₀‖
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hη]
        nlinarith
    filter_upwards [hlim.eventually (prod_mem_nhds (hUo.mem_nhds (hLU t₀)) univ_mem),
      hlim.eventually (hda.isLittleO.bound (half_pos hz00)), hpos.prod_inr (𝓝 (0 : ℝ))]
      with q hqU hqb hqpos hq0
    refine ⟨hqU.1, ?_⟩
    set w := T.discCoordE j (L j q.2 + q.1 • ν (L j q.2)) with hw
    have hW0 : T.discCoordE j (L j q.2) = 0 := by rw [← T.core j q.2, T.discCoordE_apply]
    simp only [hW0, sub_zero, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hq0, hν1 _ (hG.link_mem j q.2), mul_one] at hqb
    set r := w - q.1 • D t₀ (ν (L j q.2)) with hr
    have hrc : |(r * conj (z q.2)).re| ≤ η * q.1 * ‖z q.2‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hqb (norm_nonneg _)
    have hsplit : (w * conj (z q.2)).re =
        (r * conj (z q.2)).re + q.1 * (D t₀ (ν (L j q.2)) * conj (z q.2)).re := by
      rw [← Complex.re_ofReal_mul, ← Complex.add_re, hr, Complex.real_smul]
      congr 1
      ring
    rw [hsplit]
    nlinarith [abs_le.1 hrc, mul_pos hq0 hqpos]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      L j t + ε • ν (L j t) ∈ U ∧
        0 < (T.discCoordE j (L j t + ε • ν (L j t)) * conj (z t)).re := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < ε →
        L j t + ε • ν (L j t) ∈ U ∧
          0 < (T.discCoordE j (L j t + ε • ν (L j t)) * conj (z t)).re :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
        rw [nhds_prod_eq]
        exact hclose t
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε h0 t ht
      using hε t ht h0
  obtain ⟨ε, hε, hoff⟩ := (hev.and (eventually_forall_add_smul_notMem hG.isCompact hint hedge
    hν.continuous.continuousOn hν1 fun γ w hγ hw => (ho γ w hγ hw).1)).exists
  set γ : ℝ → E3 := fun t => L j t + ε • ν (L j t) with hγ
  have hγs : ContDiff ℝ ∞ γ := (L.contDiff j).add ((hν.comp (L.contDiff j)).const_smul ε)
  have hγp : Function.Periodic γ (2 * Real.pi) := fun t => by simp only [hγ, L.periodic j t]
  set w : ℝ → ℂ := fun t => T.discCoordE j (γ t) with hw
  have hall : ∀ t, γ t ∈ U ∧ 0 < (w t * conj (z t)).re := by
    intro t
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
    rw [zero_add, zsmul_eq_mul] at hm
    have h := hε _ ⟨hm.1, hm.2.le⟩
    rw [hzp.int_mul m t] at h
    simp only [hw, hγ]
    rwa [((L.periodic j).int_mul m) t] at h
  have hwne : ∀ t, w t ≠ 0 := fun t h => by simpa [h] using (hall t).2
  have hslit : ∀ t, w t / z t ∈ Complex.slitPlane := fun t => by
    refine Or.inl ?_
    have h := Complex.normSq_pos.2 (hz0 t)
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ h
    have h2 := (hall t).2
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h2
    linarith
  have hzero : ∑ i, linkingIntegral (L i) γ = 0 :=
    hG.sum_linkingIntegral_eq_zero hγs hγp fun t => hoff _ (hG.link_mem j t)
  -- the lift of the angle of the link along the push-off
  obtain ⟨σ, hσ, u, hu, hΩu⟩ := exists_linkAngle_eq_arg_add T j (hT j)
  set φ : ℝ → ℝ := fun t => 2 * σ * (Θ t + (w t / z t).arg) + u (γ t) with hφ
  have hmem : ∀ t, γ t ∈ T j '' (univ ×ˢ {w : ℂ | w ≠ 0}) := fun t => by
    obtain ⟨⟨s, x⟩, hs⟩ := (hall t).1
    refine ⟨(s, x), ⟨mem_univ _, fun hx => hwne t ?_⟩, hs⟩
    simp only [hw]
    rw [← hs, T.discCoordE_apply]
    exact hx
  have hwc : Continuous w :=
    hdisc.continuousOn.comp_continuous hγs.continuous fun t => (hall t).1
  have hφc : Continuous φ := by
    refine (continuous_const.mul (hΘ.continuous.add (continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (hslit t)).comp (f := fun t => w t / z t)
        (hwc.continuousAt.div hzs.continuous.continuousAt (hz0 t))))).add ?_
    exact hu.continuousOn.comp_continuous hγs.continuous hmem
  have hlift : ∀ t, (φ t : AddCircle (4 * Real.pi)) = ∑ i, solidAngleAt (L i) (γ t) := fun t => by
    obtain ⟨⟨s, x⟩, ⟨-, hx⟩, hs⟩ := hmem t
    have hwx : w t = x := by
      simp only [hw]
      rw [← hs, T.discCoordE_apply]
    rw [← hs, hΩu s x hx, hφ]
    obtain ⟨m, hm⟩ := exists_arg_eq_add (hzpol t) (hz0 t) (hwne t)
    simp only [AddCircle.coe_add, ← hs, ← hwx]
    rw [Tube.coe_two_mul_int_mul_eq hm σ]
  have hne : ∀ i s t, L i s ≠ γ t := fun i s t h =>
    hoff _ (hG.link_mem j t) (show γ t ∈ G from h ▸ hG.link_mem i s)
  have hinc := sub_eq_sum_linkingIntegral (hγs.of_le (by simp)) hne hφc hlift
  rw [hzero] at hinc
  have hwp : w (2 * Real.pi) = w 0 := congrArg (T.discCoordE j) hγp.eq
  have hΘ2 := hΘp 0
  rw [zero_add] at hΘ2
  simp only [hφ, hγp.eq, hwp, hzp.eq, hΘ2] at hinc
  have hk : (k : ℝ) = 0 := by
    rcases hσ with rfl | rfl <;>
      · push_cast at hinc
        nlinarith [Real.pi_pos]
  have hΘper : Function.Periodic Θ (2 * Real.pi) := fun t => by rw [hΘp, hk]; ring
  -- the inward field makes a constant-sided angle with the normal
  have hz₂slit : ∀ t, z₂ t / z t ∈ Complex.slitPlane := fun t => by
    refine Or.inr fun him => hratio t (z₂ t / z t).re ?_
    rw [← div_eq_iff (hz0 t)]
    exact Complex.ext rfl (by simpa using him)
  refine ⟨fun t => Θ t + (z₂ t / z t).arg, ?_, fun t => by simp only [hΘper t, hzp t, hz₂p t],
    fun t => ⟨‖z₂ t‖, ?_, ?_⟩⟩
  · refine hΘ.add ?_
    have harg : (fun t => (z₂ t / z t).arg) = fun t => (Complex.log (z₂ t / z t)).im :=
      funext fun t => (Complex.log_im _).symm
    rw [harg]
    have hlog : ContDiff ℝ ∞ fun t => Complex.log (z₂ t / z t) :=
      contDiff_iff_contDiffAt.2 fun t =>
        ((Complex.contDiffAt_log (hz₂slit t)).restrict_scalars ℝ).comp (f := fun t => z₂ t / z t) t
          (by
            simp only [div_eq_mul_inv]
            exact hz₂s.contDiffAt.mul (hzs.contDiffAt.inv (hz0 t)))
    exact Complex.imCLM.contDiff.comp hlog
  · exact norm_pos_iff.2 fun h => hratio t 0 (by simpa using h)
  · show z₂ t = _
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    conv_lhs => rw [← div_mul_cancel₀ (z₂ t) (hz0 t), ← Complex.norm_mul_exp_arg_mul_I (z₂ t / z t)]
    rw [norm_div, Complex.ofReal_div]
    conv_lhs => arg 2; rw [hzpol t]
    field_simp [show (‖z t‖ : ℂ) ≠ 0 by simpa using hz0 t]

/-- **The turned surface.**  A tube with zero parallels of a link with an oriented surface gives
an oriented surface with the same Seifert forms that leaves the link along vectors on which the
disc coordinate has a nonzero real differential. -/
theorem exists_turnedSurface (T : Tube L)
    (hT : ∀ j, ∑ i, linkingIntegral (L i) (fun t => T j (t, 1)) = 0)
    (hG : IsSeifertMatrix.IsOrientedSurface L G ν) :
    ∃ G' ν', IsSeifertMatrix.IsOrientedSurface L G' ν' ∧
      (∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix.OnSurface G ν V →
        IsSeifertMatrix.OnSurface G' ν' V) ∧
      ∀ j t, ∃ a ∈ posTangentConeAt G' (L j t), ∃ r : ℝ, r ≠ 0 ∧
        fderiv ℝ (T.discCoordE j) (L j t) a = (r : ℂ) := by
  choose θ hθ hθp hθr using fun j => exists_inwardAngle T hT hG j
  obtain ⟨ψ, hψ, hψ0, hψL, hψd⟩ := exists_tubeRotation T θ hθ hθp
  have hL : L.mapDiffeo (ψ 1) = L := Link.ext fun i t => hψL 1 i t
  refine ⟨ψ 1 '' G, transportUnitNormal (ψ 1) ν, ?_,
    fun r V hV => IsSeifertMatrix.OnSurface.image_of_diffeomorph_family hG ψ hψ hψ0 hV,
    fun j t => ?_⟩
  · simpa only [hL] using hG.image_of_diffeomorph_family ψ hψ hψ0
  · obtain ⟨r, hr, hrd⟩ := hθr j t
    refine ⟨fderiv ℝ (ψ 1) (L j t) (cross (ν (L j t)) (deriv (L j) t)), ?_, r, hr.ne', ?_⟩
    · have hd : DifferentiableAt ℝ (ψ 1) (L j t) :=
        (((ψ 1).contMDiff.contDiff).differentiable (by simp)) _
      have := mapsTo_posTangentConeAt_image hd.hasFDerivAt.hasFDerivWithinAt
        (hG.cross_mem_posTangentConeAt j t).1
      rwa [hψL] at this
    · rw [hψd, hrd, mul_left_comm, ← Complex.exp_add]
      simp

end Knot.GordonLitherland
