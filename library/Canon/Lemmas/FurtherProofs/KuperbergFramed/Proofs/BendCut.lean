import Canon.Bridge.Proofs.Heegaard.Stable.Level
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FollowZeros
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A bend before its neck is joined

The zeros of `u ^ 3 / 3 + u + v ^ 2 - w ^ 2` are moved in a ball, by an isotopy of the space, to
those of the model of a bend whose neck is cut at `w = 0`. At all times the zeros are regular, and
where the derivative along `u` vanishes on them the one along `w` does not.

## Main definitions and results

* `FurtherProofs.KuperbergFramed.bendCut`: the family of functions.
* `FurtherProofs.KuperbergFramed.exists_bendCut_isotopy`: the isotopy.
-/

open Set Metric Real
open Canon.BirthModel (Space flat height cutoff)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The functions which lead from `flat` to the model of a bend whose neck is cut. -/
def bendCut (t : ℝ) (p : Space) : ℝ :=
  flat 1 (-1) p + smoothTransition t * (cutoff p *
    (smoothTransition (2 - 12 * p 2 ^ 2) * smoothTransition (2 * p 0 + 2) - 2 * p 0))

theorem contDiff_bendCut : ContDiff ℝ ∞ fun q : ℝ × Space => bendCut q.1 q.2 := by
  have h := smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hc : ContDiff ℝ ∞ cutoff := h.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  unfold bendCut flat
  fun_prop

theorem bendCut_zero : bendCut 0 = flat 1 (-1) := by
  ext p
  rw [bendCut, smoothTransition.zero_of_nonpos le_rfl, zero_mul, add_zero]

theorem bendCut_one : bendCut 1 = fun p => height 1 (-1) 0 p + cutoff p *
    (smoothTransition (2 - 12 * p 2 ^ 2) * smoothTransition (2 * p 0 + 2)) := by
  ext p
  rw [bendCut, smoothTransition.one_of_one_le le_rfl, height, flat, Canon.BirthModel.coeff]
  ring

/-- The slope of the smooth transition. -/
private theorem hasDerivAt_smoothTransition (y : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition y) y :=
  (smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt

/-- The smooth transition is flat at both ends. -/
theorem deriv_smoothTransition_eq_zero {y : ℝ} (h : y ≤ 0 ∨ 1 ≤ y) :
    deriv smoothTransition y = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (.of_forall fun z => by
      rw [smoothTransition.zero_of_nonpos h]
      exact smoothTransition.nonneg z)
  · exact IsLocalMax.deriv_eq_zero (.of_forall fun z => by
      rw [smoothTransition.one_of_one_le h]
      exact smoothTransition.le_one z)

/-- The derivative of the cut-off. -/
theorem hasFDerivAt_cutoff (p : Space) : HasFDerivAt cutoff
    (-(deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) / 512) • innerSL ℝ p) p := by
  have h : HasFDerivAt (fun q : Space => 2 - ‖q‖ ^ 2 / 1024)
      (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
    refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
      (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
    ext q
    simp
    ring
  refine ((hasDerivAt_smoothTransition (2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p h).congr_fderiv ?_
  ext q
  simp
  ring

/-- The derivatives of the family. -/
theorem fderiv_bendCut (t : ℝ) (p v : Space) : fderiv ℝ (bendCut t) p v =
    (p 0 ^ 2 + 1) * v 0 + 2 * p 1 * v 1 - 2 * p 2 * v 2 + smoothTransition t *
      ((smoothTransition (2 - 12 * p 2 ^ 2) * smoothTransition (2 * p 0 + 2) - 2 * p 0) *
          (-(deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) / 512) * inner ℝ p v) +
        cutoff p * (deriv smoothTransition (2 - 12 * p 2 ^ 2) * (-24 * p 2 * v 2) *
            smoothTransition (2 * p 0 + 2) +
          smoothTransition (2 - 12 * p 2 ^ 2) *
            (deriv smoothTransition (2 * p 0 + 2) * (2 * v 0)) - 2 * v 0)) := by
  have h (i : Fin 3) : HasFDerivAt (fun q : Space => q i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have hb := (hasDerivAt_smoothTransition _).comp_hasFDerivAt p
    ((((h 2).pow 2).const_mul 12).const_sub 2)
  have he := (hasDerivAt_smoothTransition _).comp_hasFDerivAt p (((h 0).const_mul 2).add_const 2)
  have hf := (((h 0).pow 3).mul_const (3 : ℝ)⁻¹).add (h 0) |>.add
    ((((h 1).pow 2).const_mul 1).add (((h 2).pow 2).const_mul (-1)))
  have key : HasFDerivAt (bendCut t) _ p := hf.add (((hasFDerivAt_cutoff p).mul
    ((hb.mul he).sub ((h 0).const_mul 2))).const_mul (smoothTransition t))
  rw [key.fderiv]
  simp
  ring

/-- On the zeros the derivatives along the first and the last axis do not vanish together. -/
theorem fderiv_bendCut_ne_zero {t : ℝ} {p : Space} (h : bendCut t p = 0)
    (h₀ : fderiv ℝ (bendCut t) p (EuclideanSpace.single 0 1) = 0) :
    fderiv ℝ (bendCut t) p (EuclideanSpace.single 2 1) ≠ 0 := by
  intro h₂
  rw [fderiv_bendCut, EuclideanSpace.inner_single_right] at h₀ h₂
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hI (y : ℝ) : 0 ≤ smoothTransition y ∧ smoothTransition y ≤ 1 :=
    ⟨smoothTransition.nonneg y, smoothTransition.le_one y⟩
  have hI' (y : ℝ) : 0 ≤ deriv smoothTransition y ∧ deriv smoothTransition y ≤ 2 :=
    ⟨smoothTransition.monotone.deriv_nonneg, Canon.deriv_smoothTransition_le_two y⟩
  have hD : 2048 ≤ ‖p‖ ^ 2 ∨ ‖p‖ ^ 2 ≤ 1024 →
      deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) = 0 := fun h =>
    deriv_smoothTransition_eq_zero (h.imp (fun h => by linarith) fun h => by linarith)
  have hc : ‖p‖ ^ 2 ≤ 1024 → cutoff p = 1 := fun h =>
    smoothTransition.one_of_one_le (by linarith)
  have hc' : 0 ≤ cutoff p ∧ cutoff p ≤ 1 := hI _
  rw [bendCut, flat] at h
  simp at h₀ h₂
  generalize p 0 = x at *
  generalize p 1 = y at *
  generalize p 2 = w at *
  generalize cutoff p = c at *
  have hD' := hI' (2 - ‖p‖ ^ 2 / 1024)
  generalize deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) = D at *
  generalize ‖p‖ ^ 2 = N at *
  have hs := hI t
  generalize smoothTransition t = s at *
  -- the derivative along the last axis vanishes in the plane of the cut alone
  have hw : w = 0 := by
    have hb := hI (2 - 12 * w ^ 2)
    have he := hI (2 * x + 2)
    have hB := (hI' (2 - 12 * w ^ 2)).1
    generalize smoothTransition (2 - 12 * w ^ 2) = b at *
    generalize smoothTransition (2 * x + 2) = e at *
    generalize deriv smoothTransition (2 - 12 * w ^ 2) = B at *
    have hx : -1 ≤ (b * e - 2 * x) * (D / 512) := by
      rcases le_or_gt 2048 N with hN | hN
      · rw [hD (.inl hN)]
        norm_num
      · have h46 : x ≤ 46 := by nlinarith [sq_nonneg y, sq_nonneg w]
        nlinarith [mul_nonneg (show 0 ≤ b * e - 2 * x + 92 by
          nlinarith [mul_nonneg hb.1 he.1]) hD'.1]
    have hp : 0 ≤ c * B * e := mul_nonneg (mul_nonneg hc'.1 hB) he.1
    have hk : 0 < 2 + s * ((b * e - 2 * x) * (D / 512) + 24 * (c * B * e)) := by
      nlinarith [mul_nonneg hs.1 (show 0 ≤ (b * e - 2 * x) * (D / 512) + 24 * (c * B * e) + 1 by
        linarith)]
    have hz : w * (2 + s * ((b * e - 2 * x) * (D / 512) + 24 * (c * B * e))) = 0 := by
      linear_combination -h₂
    exact (mul_eq_zero.1 hz).resolve_right hk.ne'
  subst hw
  clear h₂
  rw [show smoothTransition (2 - 12 * (0 : ℝ) ^ 2) = 1 from
    smoothTransition.one_of_one_le (by norm_num)] at h h₀
  have he := hI (2 * x + 2)
  have hE := (hI' (2 * x + 2)).1
  rcases le_or_gt N 1024 with hN | hN
  -- there the function is positive where the derivative along the first axis vanishes
  · rw [hc hN, hD (.inr hN)] at *
    rcases le_or_gt (-(1 / 2)) x with hx | hx
    · rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * x + 2 by linarith)] at h
      rw [deriv_smoothTransition_eq_zero (.inr (show 1 ≤ 2 * x + 2 by linarith))] at h₀
      have hs' : s = (x ^ 2 + 1) / 2 := by linear_combination -h₀ / 2
      subst hs'
      have hx1 : x ≤ 1 := by nlinarith [hs.2]
      nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx1), hs.2]
    · generalize smoothTransition (2 * x + 2) = e at *
      generalize deriv smoothTransition (2 * x + 2) = E at *
      have hx3 : 0 < -x ^ 3 := by
        have := pow_pos (show 0 < -x by linarith) 3
        nlinarith
      have h1 := mul_nonneg (mul_nonneg hs.1 hE) (show 0 ≤ -x by linarith)
      have h2 := mul_nonneg hs.1 he.1
      have h3 : x ^ 3 / 3 - x ^ 3 + 2 * (s * E * -x) + y ^ 2 + s * e = 0 := by
        linear_combination h - x * h₀
      linarith [sq_nonneg y]
  · generalize smoothTransition (2 * x + 2) = e at *
    generalize deriv smoothTransition (2 * x + 2) = E at *
    have hsc := mul_nonneg hs.1 hc'.1
    have hsc1 : s * c ≤ 1 := mul_le_one₀ hs.2 hc'.1 hc'.2
    have hsD := mul_nonneg hs.1 hD'.1
    have hsDe : s * D * e ≤ 2 := by nlinarith [mul_le_mul hs.2 hD'.2 hD'.1 zero_le_one]
    have hx2 : x ^ 2 ≤ 2 := by
      have h1 : s * D * e * x ≤ 1 + x ^ 2 := by
        nlinarith [mul_nonneg hsD he.1, sq_nonneg (x - 1), sq_nonneg (x + 1)]
      nlinarith [mul_nonneg hsc hE, mul_nonneg hsD (sq_nonneg x)]
    have hx : -2 ≤ x ∧ x ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    nlinarith [mul_nonneg hsc he.1, mul_nonneg (sq_nonneg x) (show 0 ≤ x + 2 by linarith)]

/-- **The isotopy of a bend before its neck is joined.** -/
theorem exists_bendCut_isotopy : ∃ (H : ℝ → Space → ℝ) (ψ : ℝ → Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space),
    ContDiff ℝ ∞ (fun q : ℝ × Space => H q.1 q.2) ∧ H 0 = flat 1 (-1) ∧
    (H 1 = fun p => height 1 (-1) 0 p + cutoff p * (Real.smoothTransition (2 - 12 * p 2 ^ 2) *
      Real.smoothTransition (2 * p 0 + 2))) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × Space => ψ q.1 q.2) ∧
    (∀ p, ψ 0 p = p) ∧ (∀ t p, 47 ≤ ‖p‖ → ψ t p = p ∧ H t p = H 0 p) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, SignType.sign (H t (ψ t p)) = SignType.sign (H 0 p)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, H t p = 0 → fderiv ℝ (H t) p (EuclideanSpace.single 0 1) = 0 →
      fderiv ℝ (H t) p (EuclideanSpace.single 2 1) ≠ 0 := by
  have hF := contDiff_bendCut
  set F : ℝ × Space → ℝ := fun q => bendCut q.1 q.2
  have hd (q : ℝ × Space) : HasFDerivAt F (fderiv ℝ F q) q :=
    (hF.differentiable (by simp) q).hasFDerivAt
  have hout {p : Space} (hp : 47 ≤ ‖p‖) : cutoff p = 0 :=
    smoothTransition.zero_of_nonpos (by nlinarith)
  have ht (t : ℝ) (p : Space) : fderiv ℝ F (t, p) (1, 0) = deriv smoothTransition t * (cutoff p *
      (smoothTransition (2 - 12 * p 2 ^ 2) * smoothTransition (2 * p 0 + 2) - 2 * p 0)) := by
    have h₁ : HasDerivAt (fun u => F (u, p)) (fderiv ℝ F (t, p) (1, 0)) t :=
      (hd (t, p)).comp_hasDerivAt (f := fun u => (u, p)) t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
    exact h₁.unique (((hasDerivAt_smoothTransition t).mul_const (cutoff p *
      (smoothTransition (2 - 12 * p 2 ^ 2) * smoothTransition (2 * p 0 + 2) - 2 * p 0))).const_add
        (flat 1 (-1) p))
  have hp (t : ℝ) (p v : Space) : fderiv ℝ F (t, p) (0, v) = fderiv ℝ (bendCut t) p v := by
    have h : HasFDerivAt (bendCut t)
        ((fderiv ℝ F (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) p :=
      (hd (t, p)).comp p (hasFDerivAt_prodMk_right t p)
    rw [h.fderiv]
    simp
  obtain ⟨ψ, hψ, h0, hfix, hsign⟩ := exists_isotopy_following_zeros hF
    (HasCompactSupport.intro ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : Space) 47)) fun q hq => by
        rw [ht]
        by_cases h : q.1 ∈ Icc (0 : ℝ) 1
        · rw [hout (le_of_not_ge fun h' => hq ⟨h, mem_closedBall_zero_iff.2 h'⟩), zero_mul,
            mul_zero]
        · rw [deriv_smoothTransition_eq_zero (by
            by_contra! h'
            exact h ⟨h'.1.le, h'.2.le⟩), zero_mul])
    (fun q hq => by
      by_cases h : fderiv ℝ (bendCut q.1) q.2 (EuclideanSpace.single 0 1) = 0
      · exact ⟨_, (hp _ _ _).trans_ne (fderiv_bendCut_ne_zero hq h)⟩
      · exact ⟨_, (hp _ _ _).trans_ne h⟩)
  refine ⟨bendCut, ψ, hF, bendCut_zero, bendCut_one, ?_, h0,
    fun t p h => ⟨hfix p (fun t => ?_) t, ?_⟩, fun t _ p => hsign t p,
    fun t _ p => fderiv_bendCut_ne_zero⟩
  · have h := hψ.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  · rw [ht, hout h, zero_mul, mul_zero]
  · simp only [bendCut, hout h, zero_mul, mul_zero]

end FurtherProofs.KuperbergFramed

end
