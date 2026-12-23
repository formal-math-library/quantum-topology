/-
Lemmas only: the triangular region between two low sine waves at one crossing of a band.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.PushedRegion
import Canon.Lemmas.FloerAnalysis.HS.Proofs.BandTranslateRegions
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# Regions between two sine waves

Two different multiples of the sine differ by one that rises through zero at the angle of their
top in the positive band.  So at a transverse crossing of a strand with the core off the real axis
of the angle they bound, with the strand, a region at that top, for all small multiples at once.

## Main results

* `FloerTheory.BorderedUniqueness.exists_sineRegion`: the region.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsBand bandDeriv wave waveArg topAngle topPoint)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The phase between two multiples of the sine is a zero of the sine where the second rises. -/
theorem waveArg_sine {b b' : ℝ} (hne : b ≠ b') :
    (waveArg (b, 0) (b', 0) = 0 ∨ waveArg (b, 0) (b', 0) = π) ∧
      0 < (b' - b) * Real.cos (waveArg (b, 0) (b', 0)) := by
  have e : waveArg (b, 0) (b', 0) = Complex.arg ((b' - b : ℝ) : ℂ) :=
    congrArg Complex.arg (Complex.ext (by simp) (by simp))
  rcases lt_or_gt_of_ne hne with h | h <;> rw [e]
  · rw [Complex.arg_ofReal_of_nonneg (by linarith)]
    simpa using h
  · rw [Complex.arg_ofReal_of_neg (by linarith)]
    simpa using h

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {d : ℕ} {n : Type*}

/-- **The region between two sine waves.**  At a transverse crossing of the strand `a k` and the
core of the band `G i` off the zeros of the sine there are a neighbourhood, a margin and a bound
such that the common points there of the strand and any two different waves below the bound are
the first two vertices of a region at their top within the margin. -/
theorem exists_sineRegion {G : n → ℝ × ℝ → S} (i : n) (hG : IsBand (G i))
    {a : Fin d → Circle → S} (ha : IsCurveFamily a) (k : Fin d) {core : Circle → S}
    (hcore1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => core (Circle.exp t))
    (hcore : ∀ t, core (Circle.exp t) = G i (t, 0)) {u z : Circle} (h₀ : a k u = core z)
    (htr : (conj (velocity (a k) u) * velocity core z).im ≠ 0) (hz : (z : ℂ).im ≠ 0) :
    ∃ N ∈ 𝓝 (core z), ∃ ε > 0, ∃ τ > 0, ∀ b b' : ℝ, |b| < τ → |b'| < τ → b ≠ b' →
      ∀ β γ : Circle → S, (∀ t, β (Circle.exp t) = G i (t, b * Real.sin t)) →
      (∀ t, γ (Circle.exp t) = G i (t, b' * Real.sin t)) →
      ∀ x ∈ range (a k) ∩ range β, x ∈ N → ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
        IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
        K ⊆ G i '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - topAngle G (b, 0) (b', 0) i)} ∧
        Ψ (-Complex.I) = x ∧ Ψ Complex.I = v ∧ Ψ (-1) = topPoint G (b, 0) (b', 0) i := by
  obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (G i)
  have hsin : ∀ t, Real.sin (t + α) = e * Real.sin t := fun t => by
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [Real.sin_add_pi]
  have he : ∀ t, |e * t| = |t| := fun t => by
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
  have htop : ∀ v v' : ℝ × ℝ, topAngle G v v' i = waveArg v v' + α := fun v v' => by
    rw [topAngle]
    rcases hcase with ⟨hp, rfl, -⟩ | ⟨hp, rfl, -⟩ <;> simp [hp]
  -- the core turned with the band
  set core' : Circle → S := fun w => core (w * Circle.exp α) with hcore'def
  have hcore' : ∀ t, core' (Circle.exp t) = orientedBand (G i) (t, 0) := fun t => by
    simp only [hcore'def]
    rw [← Circle.exp_add, hcore, hval, mul_zero]
  have hcore'1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => core' (Circle.exp t) := by
    simp only [hcore'def, ← Circle.exp_add]
    exact hcore1.comp (contDiff_id.add contDiff_const).contMDiff
  have key : ∀ ψ : ℝ, Real.sin ψ = 0 → ∃ N ∈ 𝓝 (core z), ∃ ε > 0, ∃ τ > 0, ∀ b b' : ℝ,
      |b| < τ → |b'| < τ → 0 < (b' - b) * Real.cos ψ → ∀ β γ : Circle → S,
        (∀ t, β (Circle.exp t) = G i (t, b * Real.sin t)) →
        (∀ t, γ (Circle.exp t) = G i (t, b' * Real.sin t)) →
        ∀ x ∈ range (a k) ∩ range β, x ∈ N → ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
        ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
          IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
          K ⊆ G i '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - (ψ + α))} ∧
          Ψ (-Complex.I) = x ∧ Ψ Complex.I = v ∧ Ψ (-1) = G i (ψ + α, 0) := by
    intro ψ hψ
    -- the crossing seen from the top
    obtain ⟨δ, hδ, hδπ, hδz⟩ : ∃ δ, δ ≠ 0 ∧ |δ| < π ∧ Circle.exp (ψ + δ + α) = z := by
      set δ := Complex.arg (z * Circle.exp (-(ψ + α)) : Circle)
      have hδz : Circle.exp (ψ + δ + α) = z := by
        rw [add_right_comm, Circle.exp_add, Circle.exp_arg, mul_comm z, ← mul_assoc,
          ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
      have him : Real.sin (ψ + δ + α) ≠ 0 := by
        rw [← hδz, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hz
        exact hz
      refine ⟨δ, fun h => him (by rw [h, add_zero, hsin, hψ, mul_zero]),
        lt_of_le_of_ne (Complex.abs_arg_le_pi _) fun h => him ?_, hδz⟩
      rcases (abs_eq Real.pi_pos.le).1 h with h | h <;>
        simp [h, hsin, Real.sin_add, hψ]
    set η := (π - |δ|) / 2 with hη
    have hη0 : 0 < η := by simp only [η]; linarith
    have hG₀ : orientedBand (G i) (ψ + δ, 0) = core z := by
      rw [← hcore', ← hδz]
      simp only [hcore'def, ← Circle.exp_add]
    have hvel : velocity core' (Circle.exp (ψ + δ)) = velocity core z := by
      rw [hG.velocity_eq hcore'1 (q := fun t => (t + α, 0))
        (((hasDerivAt_id (ψ + δ)).add_const α).prodMk (hasDerivAt_const (ψ + δ) (0 : ℝ)))
        (Eventually.of_forall fun t => by rw [hcore', hval, mul_zero]), ← hδz,
        hG.velocity_eq hcore1 (q := fun t => (t, 0))
          ((hasDerivAt_id (ψ + δ + α)).prodMk (hasDerivAt_const (ψ + δ + α) (0 : ℝ)))
          (Eventually.of_forall hcore)]
    obtain ⟨N, hN, τ, hτ, hreg⟩ := FarFloer.Signs.exists_translateRegion_pushed
      (isBand_orientedBand hG) (isPositive_orientedBand hG) ha k hcore'1 hcore'
      (h₀.trans hG₀.symm) (by rwa [hvel]) (lo := ψ - π + η) (hi := ψ + π - η) (θ := ψ)
      (by linarith) ⟨by linarith [abs_nonneg δ], by linarith [abs_nonneg δ]⟩
      ⟨by linarith [neg_abs_le δ], by linarith [le_abs_self δ]⟩ fun h => hδ (by linarith)
    rw [hG₀] at hN
    refine ⟨N, hN, 1 - Real.cos η, ?_, τ, hτ, fun b b' hb hb' hpos β γ hβ hγ x hx hxN v hv hvN =>
      ?_⟩
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [abs_nonneg δ]) hη0
      rw [Real.cos_zero] at this
      linarith
    have hle : ∀ {c r : ℝ}, |c| < τ → |r| ≤ 1 → |c * r| < τ := fun hc hr => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans_lt hc
    have hd : ∀ c t, deriv (fun t => c * Real.sin t) t = c * Real.cos t := fun c t =>
      ((Real.hasDerivAt_sin t).const_mul c).deriv
    have hshift : ∀ (c : Circle → S) (r : ℝ), (∀ t, c (Circle.exp t) = G i (t, r * Real.sin t)) →
        ∀ t, (fun w => c (w * Circle.exp α)) (Circle.exp t) =
          orientedBand (G i) (t, r * Real.sin t) := fun c r hc t => by
      simp only
      rw [← Circle.exp_add, hc, hval, hsin, mul_left_comm]
    have hrot : ∀ (c : Circle → S) {y : S}, y ∈ range c →
        y ∈ range fun w => c (w * Circle.exp α) := fun c y ⟨w, hw⟩ =>
      ⟨w * (Circle.exp α)⁻¹, by simpa using hw⟩
    have hnz : ∀ t ∈ Ioo (ψ - π + η) (ψ + π - η), t ≠ ψ → b * Real.sin t ≠ b' * Real.sin t := by
      intro t ht htψ h
      have h0 : Real.sin t = 0 := (mul_eq_zero.1 (show (b' - b) * Real.sin t = 0 by
        rw [sub_mul, h, sub_self])).resolve_left fun h0 => by simp [h0] at hpos
      rw [show t = t - ψ + ψ by ring, Real.sin_add, hψ, mul_zero, add_zero, mul_eq_zero,
        or_iff_left (right_ne_zero_of_mul hpos.ne'),
        Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])] at h0
      exact htψ (sub_eq_zero.1 h0)
    obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hΨx, hΨv, hΨy⟩ := hreg (fun t => b * Real.sin t)
      (fun t => b' * Real.sin t) (contDiff_const.mul Real.contDiff_sin)
      (contDiff_const.mul Real.contDiff_sin) (fun t => by simp [Real.sin_add_two_pi])
      (fun t => by simp [Real.sin_add_two_pi])
      (fun t => ⟨hle hb (Real.abs_sin_le_one t), by
        rw [hd]; exact hle hb (Real.abs_cos_le_one t)⟩)
      (fun t => ⟨hle hb' (Real.abs_sin_le_one t), by
        rw [hd]; exact hle hb' (Real.abs_cos_le_one t)⟩)
      (by simp [hψ]) (by rw [hd, hd]; linarith) hnz _ _ (hshift β b hβ) (hshift γ b' hγ)
      x ⟨hx.1, hrot β hx.2⟩ hxN v ⟨hv.1, hrot γ hv.2⟩ hvN
    refine ⟨K, E, Φ, Ψ, φ, hR.of_rotate, hK.trans ?_, hΨx, hΨv, ?_⟩
    · rintro _ ⟨q, ⟨hq, -, hq1⟩, rfl⟩
      refine ⟨(q.1 + α, e * q.2), ⟨(he _).trans_lt hq1, ?_⟩, (hval q).symm⟩
      have hq' : |q.1 - ψ| < π - η := abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hq'
      rw [Real.cos_abs, Real.cos_pi_sub] at this
      show 1 - Real.cos η - 1 < Real.cos (q.1 + α - (ψ + α))
      rw [add_sub_add_right_eq_sub]
      linarith
    · rw [hΨy, hval]
      simp [hψ]
  obtain ⟨N₀, hN₀, ε₀, hε₀, τ₀, hτ₀, h0⟩ := key 0 Real.sin_zero
  obtain ⟨N₁, hN₁, ε₁, hε₁, τ₁, hτ₁, h1⟩ := key π Real.sin_pi
  refine ⟨N₀ ∩ N₁, inter_mem hN₀ hN₁, min ε₀ ε₁, lt_min hε₀ hε₁, min τ₀ τ₁, lt_min hτ₀ hτ₁,
    fun b b' hb hb' hne β γ hβ hγ x hx hxN v hv hvN => ?_⟩
  obtain ⟨hψ, hpos⟩ := waveArg_sine hne
  have hpt : topPoint G (b, 0) (b', 0) i = G i (waveArg (b, 0) (b', 0) + α, 0) := by
    rw [topPoint, htop]
    have h0 : Real.sin (waveArg (b, 0) (b', 0) + α) = 0 := by
      rw [hsin]
      rcases hψ with h | h <;> simp [h]
    simp [wave, h0]
  rw [htop, hpt]
  rcases hψ with h | h <;> rw [h] at hpos ⊢
  · obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx', hv', hy⟩ := h0 b b' (hb.trans_le (min_le_left _ _))
      (hb'.trans_le (min_le_left _ _)) hpos β γ hβ hγ x hx hxN.1 v hv hvN.1
    exact ⟨K, E, Φ, Ψ, φ, hR, hK.trans (image_mono fun q hq =>
      ⟨hq.1, by linarith [hq.2, min_le_left ε₀ ε₁]⟩), hx', hv', hy⟩
  · obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx', hv', hy⟩ := h1 b b' (hb.trans_le (min_le_right _ _))
      (hb'.trans_le (min_le_right _ _)) hpos β γ hβ hγ x hx hxN.2 v hv hvN.2
    exact ⟨K, E, Φ, Ψ, φ, hR, hK.trans (image_mono fun q hq =>
      ⟨hq.1, by linarith [hq.2, min_le_right ε₀ ε₁]⟩), hx', hv', hy⟩

end FloerTheory.BorderedUniqueness

end
