import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureStraight

/-!
# Arcs at a marked point turned into a half plane

Straight pieces of the arcs at a marked point in the interior can be turned about it as long as no
two of them meet. So a diagram without crossings is isotopic to one whose arcs leave the marked
point into an open half plane.

## Main results

* `isEndMove_turn`: turning straight pieces, faded out towards the edge of the ball, moves the
  ends of the diagram.
* `exists_isStraight_mem_Ioo`: straight pieces with angles between `0` and `π`.
-/

noncomputable section

open Set Real Canon.MarkedSurface Canon.MarkedSurface.CurveDiagram
open scoped ContDiff

namespace Published.Links.IntegerLamination

variable {M : Canon.MarkedSurface} {D : CurveDiagram M} {Q : PunctureChart M}

/-- Straight pieces turn about the marked point from the angles `θ` to the angles `θ'` near it, and
stay as they are near the edge of the ball of radius `R`, if on the way no two angles agree. -/
theorem isEndMove_turn {R : ℝ} {ℓ σ θ θ' : D.EndsAt (Q.toFun 0) → ℝ}
    (h : D.IsStraight Q R ℓ σ θ) (hR : 0 < R)
    (hθ : ∀ e e', e ≠ e' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
      θ e' + t * (θ' e' - θ e') ≠ θ e + t * (θ' e - θ e) + k * (2 * π)) :
    D.IsEndMove Q R ℓ fun e s u ↦ polarPlane (σ e * u)
      (θ e + smoothTransition s * smoothTransition (2 - 3 * (σ e * u) / R) * (θ' e - θ e)) := by
  have hT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hT01 s : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hσ := h.speed_pos
  have hφ e : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ θ e +
      smoothTransition q.1 * smoothTransition (2 - 3 * (σ e * q.2) / R) * (θ' e - θ e) := by
    fun_prop
  have hd e s u (hu : u ∈ Icc 0 (ℓ e)) : ∃ a, derivWithin (fun u ↦ polarPlane (σ e * u) (θ e +
      smoothTransition s * smoothTransition (2 - 3 * (σ e * u) / R) * (θ' e - θ e)))
      (Icc 0 (ℓ e)) u = polarPlane (σ e) (θ e +
        smoothTransition s * smoothTransition (2 - 3 * (σ e * u) / R) * (θ' e - θ e)) +
      polarPlane (σ e * u * a) (θ e +
        smoothTransition s * smoothTransition (2 - 3 * (σ e * u) / R) * (θ' e - θ e) + π / 2) :=
    ⟨_, (hasDerivWithinAt_polarPlane
      (by simpa using ((hasDerivAt_id u).const_mul (σ e)).hasDerivWithinAt)
      (((hφ e).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        u).hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc (h.pos e) u hu)⟩
  have hfar e s u (hu : 2 * R / 3 ≤ σ e * u) : polarPlane (σ e * u) (θ e +
      smoothTransition s * smoothTransition (2 - 3 * (σ e * u) / R) * (θ' e - θ e)) =
        polarPlane (σ e * u) (θ e) := by
    rw [smoothTransition.zero_of_nonpos (x := 2 - 3 * (σ e * u) / R)
      (by rw [sub_nonpos, le_div_iff₀ hR]; linarith), mul_zero, zero_mul, add_zero]
  refine ⟨fun e ↦ (contDiff_polarPlane (contDiff_const.mul contDiff_snd) (hφ e)).contDiffOn,
    fun e u hu ↦ ?_, fun e s ↦ by simp, fun e ↦ ⟨ℓ e / 3, by linarith [h.pos e], fun s u hu ↦ ?_⟩,
    fun e s u hu ↦ ?_, fun e s u hu ↦ ?_, fun e e' s u hu u' hu' heq ↦ ?_,
    fun e e' hne s r hr ↦ ?_⟩
  · simp [h.endPath_eq e u hu]
  · rw [h.endPath_eq e u hu.1]
    exact hfar e s u (by nlinarith [mem_Ioi.1 hu.2, h.radius e, hσ e])
  · refine (lt_or_ge (σ e * u) R).imp (fun hlt ↦ ?_) fun hge ↦ ?_
    · simpa [abs_of_nonneg (mul_nonneg (hσ e).le hu.1)] using hlt
    · rw [h.endPath_eq e u hu, hfar e s u (by linarith)]
  · obtain ⟨a, ha⟩ := hd e s u hu
    exact ha ▸ polarPlane_velocity_ne_zero (.inl (hσ e).ne')
  · obtain rfl | h0 := hu.1.eq_or_lt
    · exact .inl ⟨rfl, by simpa [(hσ e').ne'] using congrArg (‖·‖) heq⟩
    obtain ⟨hr, k, hk⟩ :=
      (polarPlane_eq_iff (mul_pos (hσ e) h0) (mul_nonneg (hσ e').le hu'.1)).1 heq
    obtain rfl | he := eq_or_ne e e'
    · exact .inr ⟨rfl, mul_left_cancel₀ (hσ e).ne' hr⟩
    · exact absurd (by simpa [hr] using hk) (hθ e e' he
        (smoothTransition s * smoothTransition (2 - 3 * (σ e * u) / R))
        ⟨mul_nonneg (hT01 _).1 (hT01 _).1, mul_le_one₀ (hT01 _).2 (hT01 _).1 (hT01 _).2⟩ k)
  · obtain ⟨a, ha⟩ := hd e s 0 (left_mem_Icc.2 (h.pos e).le)
    obtain ⟨a', ha'⟩ := hd e' s 0 (left_mem_Icc.2 (h.pos e').le)
    rw [ha, ha']
    intro heq
    simp only [mul_zero, zero_mul, polarPlane_zero, add_zero, smul_polarPlane, zero_div,
      sub_zero, smoothTransition.one_of_one_le one_le_two, mul_one] at heq
    obtain ⟨-, k, hk⟩ := (polarPlane_eq_iff (hσ e) (mul_nonneg hr.le (hσ e').le)).1 heq
    exact hθ e e' hne _ (hT01 s) k hk

/-- A diagram without crossings is isotopic to one whose arcs start at a given marked point as
straight pieces with angles between `0` and `π`. -/
theorem exists_isStraight_mem_Ioo (hD : D.IsCrossingless) (Q : PunctureChart M) :
    ∃ D' : CurveDiagram M, D.IsIsotopic D' ∧ D'.IsCrossingless ∧ ∃ R > 0, ∃ ℓ σ θ,
      D'.IsStraight Q R ℓ σ θ ∧ ∀ e, θ e ∈ Ioo 0 π := by
  obtain ⟨D₁, hiso, hD₁, -, m, eq, R, hR, ℓ, σ, hst⟩ := hD.exists_isStraight_equiv Q
  obtain ⟨D', hiso', hD', -, eq', ℓ', hst'⟩ := hst.exists_turn hR hD₁
      (θ' := fun e ↦ π * ((eq.symm e : ℕ) + 1) / (m + 1)) fun e e' hne t ht k hk ↦ by
    have hm : (0 : ℝ) < m := by exact_mod_cast (eq.symm e).pos
    have hlt f : ((eq.symm f : ℕ) : ℝ) < m := by exact_mod_cast (eq.symm f).2
    have hne' : ((eq.symm e' : ℕ) : ℝ) - (eq.symm e : ℕ) ≠ 0 := fun h0 ↦
      hne (eq.symm.injective (Fin.ext (by exact_mod_cast (sub_eq_zero.1 h0).symm)))
    -- the difference of the two angles is a multiple of `c`, which is at most `2 * π / m`
    set c : ℝ := (1 - t) * (2 / m) + t * (1 / (m + 1)) with hc
    have hc0 : 0 < c := by
      obtain rfl | h0 := ht.1.eq_or_lt
      · rw [hc]; positivity
      · have := sub_nonneg.2 ht.2
        positivity
    have hcm : c * m ≤ 2 := by
      have h1 : 2 / (m : ℝ) * m = 2 := div_mul_cancel₀ _ hm.ne'
      have h2 : 1 / ((m : ℝ) + 1) * m ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one₀] <;> linarith
      nlinarith [ht.1]
    have hck : (((eq.symm e' : ℕ) : ℝ) - (eq.symm e : ℕ)) * c = 2 * k :=
      mul_left_cancel₀ pi_ne_zero (by linear_combination hk)
    have hk0 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hlt e, hlt e', (eq.symm e : ℕ).cast_nonneg (α := ℝ),
        (eq.symm e' : ℕ).cast_nonneg (α := ℝ)]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk0)
    exact mul_ne_zero hne' hc0.ne' (by simpa using hck)
  refine ⟨D', hiso.trans _ _ _ hiso', hD', R / 3, by positivity, ℓ', _, _, hst', fun e ↦ ?_⟩
  have hlt : ((eq.symm (eq'.symm e) : ℕ) : ℝ) < m := by exact_mod_cast (eq.symm (eq'.symm e)).2
  refine ⟨by simp only [Function.comp_apply]; positivity, ?_⟩
  rw [Function.comp_apply, div_lt_iff₀ (by positivity)]
  gcongr

end Published.Links.IntegerLamination

end
