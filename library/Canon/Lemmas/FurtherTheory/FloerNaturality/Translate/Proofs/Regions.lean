/-
Lemmas only: the triangular region between two small waves at one crossing of a band.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.PushedRegion
import Canon.Lemmas.FloerAnalysis.HS.Proofs.BandTranslateRegions
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# Regions between two small waves

Let a strand cross the core of a band where two waves differ.  Small multiples of the waves meet
at the zeros of their difference alone, and with the strand they bound a triangular region at
their top, in angles of the band that stay away from those opposite to the top.

## Main results

* `FurtherTheory.FloerNaturality.waveArg_smul`: the phase between multiples of two waves.
* `FurtherTheory.FloerNaturality.exists_region_of_waves`: the region.
-/

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.HS
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- A multiple of a wave. -/
theorem wave_smul (A : ℝ) (u : ℝ × ℝ) (t : ℝ) : wave (A • u) t = A * wave u t := by
  simp only [wave, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Positive multiples of two waves have the phase of the waves. -/
theorem waveArg_smul {A : ℝ} (hA : 0 < A) (u u' : ℝ × ℝ) :
    waveArg (A • u) (A • u') = waveArg u u' := by
  have e : (⟨(A • u' - A • u).1, -(A • u' - A • u).2⟩ : ℂ) = A * ⟨(u' - u).1, -(u' - u).2⟩ :=
    Complex.ext (by simp; ring) (by simp; ring)
  rw [waveArg, waveArg, e, Complex.arg_real_mul _ hA]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {d : ℕ} {n : Type*}

/-- **The triangle between two small waves.**  At a transverse crossing of the strand `a k` and
the core of the band `G i` where two waves differ there are a neighbourhood and a margin such that
for all small multiples of the waves their common points with the strand there are the first two
vertices of a region at the top, that keeps the margin from the opposite angle. -/
theorem exists_region_of_waves {G : n → ℝ × ℝ → S} (i : n) (hG : IsBand (G i))
    {a : Fin d → Circle → S} (ha : IsCurveFamily a) (k : Fin d) {σ s : ℝ}
    (h₀ : a k (Circle.exp σ) = G i (s, 0))
    (htr : signedArea (curveVelocity (fun x => a k (Circle.exp x)) σ)
      (curveVelocity (fun t => G i (t, 0)) s) ≠ 0)
    {u u' : ℝ × ℝ} (hs : wave u s ≠ wave u' s) :
    ∃ N ∈ 𝓝 (G i (s, 0)), ∃ ε > 0, ∀ᶠ A in 𝓝[>] (0 : ℝ), ∀ β γ : Circle → S,
      (∀ t : ℝ, β (Circle.exp t) = G i (t, wave (A • u) t)) →
      (∀ t : ℝ, γ (Circle.exp t) = G i (t, wave (A • u') t)) →
      ∀ x ∈ range (a k) ∩ range β, x ∈ N → ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
        IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
        K ⊆ G i '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - topAngle G (A • u) (A • u') i)} ∧
        Ψ (-I) = x ∧ Ψ I = v ∧ Ψ (-1) = topPoint G (A • u) (A • u') i := by
  classical
  obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (G i)
  have hα : α = if IsPositiveAt (G i) 0 then 0 else π := by
    rcases hcase with ⟨hp, rfl, -⟩ | ⟨hp, rfl, -⟩ <;> simp [hp]
  have hsin : ∀ t, Real.sin (t + α) = e * Real.sin t := fun t => by
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [Real.sin_add_pi]
  have hee : e * e = 1 := by rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have he1 : ∀ t, |e * t| = |t| := fun t => by
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
  have hne : u ≠ u' := fun h => hs (by rw [h])
  set ψ := waveArg u u' with hψ
  have hdiff : ∀ t, wave u' t - wave u t = waveNorm u u' * Real.sin (t - ψ) := wave_sub_eq_sin u u'
  set core₀ : Circle → S := Manifold.circleDescent fun t => G i (t, 0) with hcore₀
  have hc₀ : ∀ t, core₀ (Circle.exp t) = G i (t, 0) :=
    Manifold.circleDescent_exp fun t => hG.periodic t 0
  have hc₀1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => core₀ (Circle.exp t) := by
    simp only [hc₀]
    exact (hG.contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  -- the crossing seen from the top
  set s₀ := toIocMod Real.two_pi_pos (ψ - π) (s - α) with hs₀
  obtain ⟨hlo, hhi⟩ := toIocMod_mem_Ioc Real.two_pi_pos (ψ - π) (s - α)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s₀ + α = s + (m : ℝ) * (2 * π) := by
    refine ⟨-toIocDiv Real.two_pi_pos (ψ - π) (s - α), ?_⟩
    rw [hs₀, toIocMod, zsmul_eq_mul]
    push_cast
    ring
  have hsin₀ : Real.sin (s₀ - ψ) ≠ 0 := fun h => hs (by
    have h1 : Real.sin (s - ψ) = e * Real.sin (s₀ - ψ) := by
      rw [← hsin, ← Real.sin_add_int_mul_two_pi (s - ψ) m]
      congr 1
      linarith
    have := hdiff s
    rw [h1, h, mul_zero, mul_zero, sub_eq_zero] at this
    exact this.symm)
  have hneψ : s₀ ≠ ψ := fun h => hsin₀ (by rw [h, sub_self, Real.sin_zero])
  have hlt : |s₀ - ψ| < π := abs_lt.2 ⟨by linarith, lt_of_le_of_ne (by linarith) fun h =>
    hsin₀ (by rw [h, Real.sin_pi])⟩
  set η := (π - |s₀ - ψ|) / 2 with hη
  have hη0 : 0 < η := by simp only [η]; linarith
  have hη1 : η ≤ π / 2 := by simp only [η]; linarith [abs_nonneg (s₀ - ψ)]
  set core : Circle → S := fun w => core₀ (w * Circle.exp α) with hcoredef
  have hcore : ∀ t, core (Circle.exp t) = orientedBand (G i) (t, 0) := fun t => by
    simp only [hcoredef]
    rw [← Circle.exp_add, hc₀, hval, mul_zero]
  have hcore1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => core (Circle.exp t) := by
    simp only [hcoredef, ← Circle.exp_add]
    exact hc₀1.comp (contDiff_id.add contDiff_const).contMDiff
  have hG₀ : orientedBand (G i) (s₀, 0) = a k (Circle.exp σ) := by
    rw [hval, mul_zero, hm, hG.periodic_int, h₀]
  have htr' : (conj (velocity (a k) (Circle.exp σ)) * velocity core (Circle.exp s₀)).im ≠ 0 := by
    have e1 : velocity core (Circle.exp s₀) = bandDeriv (G i) (s₀ + α, 0) (1, 0) :=
      hG.velocity_eq hcore1 (q := fun t => (t + α, 0))
        (((hasDerivAt_id s₀).add_const α).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
        (Eventually.of_forall fun t => by rw [hcore, hval, mul_zero])
    have e2 : velocity core₀ (Circle.exp (s₀ + α)) = bandDeriv (G i) (s₀ + α, 0) (1, 0) :=
      hG.velocity_eq hc₀1 (q := fun t => (t, 0))
        ((hasDerivAt_id (s₀ + α)).prodMk (hasDerivAt_const (s₀ + α) (0 : ℝ)))
        (Eventually.of_forall hc₀)
    have e3 : Circle.exp (s₀ + α) = Circle.exp s := Circle.exp_eq_exp.2 ⟨m, hm⟩
    have hk0 : (fun t : ℝ => core₀ (Circle.exp t)) = fun t => G i (t, 0) := funext hc₀
    rw [e1, ← e2, e3, ← RegionIndex.curveVelocity_comp_exp hc₀1,
      ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k), hk0]
    intro h0
    refine htr ?_
    simp [signedArea] at h0 ⊢
    linarith
  obtain ⟨N, hN, τ, hτ, hreg⟩ := FarFloer.Signs.exists_translateRegion_pushed
    (isBand_orientedBand hG) (isPositive_orientedBand hG) ha k hcore1 hcore hG₀.symm htr'
    (lo := ψ - π + η) (hi := ψ + π - η) (by linarith) (θ := ψ)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [neg_abs_le (s₀ - ψ)], by linarith [le_abs_self (s₀ - ψ)]⟩ hneψ
  rw [hval, mul_zero, hm, hG.periodic_int] at hN
  refine ⟨N, hN, 1 - Real.cos η, ?_, ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hη0
    rw [Real.cos_zero] at this
    linarith
  set M := max (|u.1| + |u.2|) (|u'.1| + |u'.2|)
  have hsmall : ∀ᶠ A in 𝓝[>] (0 : ℝ), |A| * M < τ :=
    (((continuous_abs.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).eventually_lt_const
      hτ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with A hAτ (hA : 0 < A) β γ hβ hγ x hx hxN v hv hvN
  -- the graphs in the oriented band
  set g : ℝ × ℝ → ℝ → ℝ := fun w t => e * (A * wave w (t + α)) with hg
  have hgd : ∀ w t, HasDerivAt (g w)
      (e * (A * (w.1 * Real.cos (t + α) - w.2 * Real.sin (t + α)))) t := fun w t => by
    have h1 : HasDerivAt (fun t : ℝ => wave w (t + α))
        (w.1 * Real.cos (t + α) - w.2 * Real.sin (t + α)) t := by
      have hid := (hasDerivAt_id t).add_const α
      have := (hid.sin.const_mul w.1).add (hid.cos.const_mul w.2)
      simp only [id, mul_one] at this
      refine this.congr_deriv ?_
      ring
    exact (h1.const_mul A).const_mul e
  have hbound : ∀ w : ℝ × ℝ, |w.1| + |w.2| ≤ M → ∀ t, |g w t| < τ ∧ |deriv (g w) t| < τ := by
    intro w hw t
    rw [(hgd w t).deriv, hg]
    simp only [he1, abs_mul]
    have hle : ∀ r : ℝ, |r| ≤ |w.1| + |w.2| → |A| * |r| < τ := fun r hr =>
      (mul_le_mul_of_nonneg_left (hr.trans hw) (abs_nonneg A)).trans_lt hAτ
    refine ⟨hle _ (abs_wave_le w _), hle _ ?_⟩
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hgsm : ∀ w, ContDiff ℝ 1 (g w) := fun w => by
    simp only [hg, wave]
    fun_prop
  have hgper : ∀ w, Periodic (g w) (2 * π) := fun w t => by
    simp only [hg]
    rw [show t + 2 * π + α = t + α + 2 * π by ring, periodic_wave]
  have hgdiff : ∀ t, g u' t - g u t = A * waveNorm u u' * Real.sin (t - ψ) := fun t => by
    have h1 := hdiff (t + α)
    rw [show t + α - ψ = t - ψ + α by ring, hsin] at h1
    simp only [hg]
    linear_combination e * A * h1 + A * waveNorm u u' * Real.sin (t - ψ) * hee
  have hpos : 0 < A * waveNorm u u' := mul_pos hA (waveNorm_pos hne)
  have hshift : ∀ (c : Circle → S) (w : ℝ × ℝ),
      (∀ t, c (Circle.exp t) = G i (t, wave (A • w) t)) →
      ∀ t, (fun z => c (z * Circle.exp α)) (Circle.exp t) = orientedBand (G i) (t, g w t) :=
    fun c w hc t => by
      simp only [hg]
      rw [← Circle.exp_add, hc, hval, wave_smul, ← mul_assoc e e, hee, one_mul]
  have hrot : ∀ (c : Circle → S) {y : S}, y ∈ range c →
      y ∈ range fun w => c (w * Circle.exp α) := fun c y ⟨w, hw⟩ =>
    ⟨w * (Circle.exp α)⁻¹, by simpa using hw⟩
  obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hΨx, hΨv, hΨy⟩ := hreg (g u) (g u') (hgsm u) (hgsm u') (hgper u)
    (hgper u') (hbound u (le_max_left _ _)) (hbound u' (le_max_right _ _))
    (by
      have := hgdiff ψ
      rw [sub_self ψ, Real.sin_zero, mul_zero, sub_eq_zero] at this
      exact this.symm)
    (by
      have h1 : HasDerivAt (fun t => g u' t - g u t) (A * waveNorm u u' * Real.cos (ψ - ψ)) ψ := by
        rw [funext hgdiff]
        have := (((hasDerivAt_id ψ).sub_const ψ).sin).const_mul (A * waveNorm u u')
        simpa using this
      have h2 := ((hgd u' ψ).sub (hgd u ψ)).unique h1
      rw [sub_self, Real.cos_zero, mul_one] at h2
      rw [(hgd u ψ).deriv, (hgd u' ψ).deriv]
      linarith)
    (fun t ht htψ h => by
      have h0 := hgdiff t
      rw [h, sub_self, eq_comm, mul_eq_zero, or_iff_right hpos.ne',
        Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])] at h0
      exact htψ (sub_eq_zero.1 h0))
    _ _ (hshift β u hβ) (hshift γ u' hγ) x ⟨hx.1, hrot β hx.2⟩ hxN v ⟨hv.1, hrot γ hv.2⟩ hvN
  have htop : topAngle G (A • u) (A • u') i = ψ + α := by
    rw [topAngle, waveArg_smul hA, hα]
  refine ⟨K, E, Φ, Ψ, φ, hR.of_rotate, hK.trans ?_, hΨx, hΨv, ?_⟩
  · rintro _ ⟨q, ⟨hq, -, hq1⟩, rfl⟩
    refine ⟨(q.1 + α, e * q.2), ⟨(he1 _).trans_lt hq1, ?_⟩, (hval q).symm⟩
    rw [htop]
    show 1 - Real.cos η - 1 < Real.cos (q.1 + α - (ψ + α))
    have hq' : |q.1 - ψ| < π - η := abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hq'
    rw [Real.cos_abs, Real.cos_pi_sub] at this
    rw [add_sub_add_right_eq_sub]
    linarith
  · rw [hΨy, hval, topPoint, htop, wave_smul]
    simp only [hg]
    rw [← mul_assoc e e, hee, one_mul]

end FurtherTheory.FloerNaturality

end
