/-
Raising a Morse function above a cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Restrict
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence

/-!
# Raising a function above a cut

A Morse function with a splitting is raised by a constant near the level of the cut and above it
without a change near a compact set below the level and with the same splitting.

## Main results

* `HandleCalculus.exists_raise`: the raised function;
* `HandleCalculus.isLowCritical_iff_of_eventuallyEq`: lowness depends only on the germ.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {f : M → ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Being low depends only on the germ. -/
theorem isLowCritical_iff_of_eventuallyEq {f' : M → ℝ} {x : M} (h : f' =ᶠ[𝓝 x] f) :
    IsLowCritical f' x ↔ IsLowCritical f x :=
  and_congr (isCriticalPoint_iff_of_eventuallyEq h)
    (by rw [chartHessian_congr_of_eventuallyEq h])

/-- The function raised by `K` from just below the level of the cut upwards. -/
theorem exists_raise [CompactSpace M] (hfm : IsMorseFunction (𝓡 3) f) {X : M → E3}
    {k : M → ℝ} (hs : IsSplitting f X k) {A : Set M} (hA : IsCompact A) (hAk : ∀ x ∈ A, k x < 0)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ f' : M → ℝ, IsMorseFunction (𝓡 3) f' ∧ IsSplitting f' X k ∧
      (∀ x ∈ A, f' =ᶠ[𝓝 x] f) ∧ ∀ x, k x = 0 → f' =ᶠ[𝓝 x] fun z => K + f z := by
  set k' : M → ℝ := fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X x) with hk'
  have hk'c : Continuous k' :=
    continuous_differential_apply hs.pseudoGradient.contMDiff_field hs.cut.contMDiff
  set B : Set M := {x | k' x ≤ 0} ∪ A
  have hB : IsCompact B := (isClosed_le hk'c continuous_const).isCompact.union hA
  have hne : ∀ x ∈ B, k x ≠ 0 := fun x hx h0 => by
    rcases hx with hx | hx
    · exact (hs.cut.pos x h0).not_ge hx
    · exact (hAk x hx).ne h0
  obtain ⟨δ₀, hδ₀, hB₀⟩ := hB.exists_forall_le' (f := fun x => |k x|)
    hs.cut.contMDiff.continuous.abs.continuousOn fun x hx => abs_pos.2 (hne x hx)
  set δ := δ₀ / 2 with hδ'
  have hδ : 0 < δ := by positivity
  have hBδ : ∀ x ∈ B, δ < |k x| := fun x hx => (half_lt_self hδ₀).trans_le (hB₀ x hx)
  set θ : ℝ → ℝ := fun s => smoothTransition (2 / δ * (s + δ))
  have hθc : ContDiff ℝ ∞ θ :=
    smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
  have hθd : ∀ s, 0 ≤ deriv θ s := fun s => by
    refine (smoothTransition.monotone.comp fun a b hab => ?_).deriv_nonneg
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hθ0 : ∀ s ≤ -δ, θ s = 0 := fun s h => smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hθ1 : ∀ s, -(δ / 2) ≤ s → θ s = 1 := fun s h => smoothTransition.one_of_one_le (by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith)
  have hθder : ∀ s, δ ≤ |s| → deriv θ s = 0 := fun s h => by
    rcases le_abs.1 h with h | h
    · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z => by
        rw [hθ1 s (by linarith)]; exact smoothTransition.le_one _)
    · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => by
        rw [hθ0 s (by linarith)]; exact smoothTransition.nonneg _)
  set f' : M → ℝ := fun x => K * θ (k x) + f x
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' :=
    (contMDiff_const.mul (hθc.contMDiff.comp hs.cut.contMDiff)).add hfm.1
  have hrate : ∀ x, differential (𝓡 3) 𝓘(ℝ, ℝ) f' x (X x) =
      K * deriv θ (k x) * k' x + differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) := fun x => by
    have hθk : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => K * θ (k z)) x
        ((K * deriv θ (k x)) • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x) := by
      have h1 := (((hθc.differentiable (by simp) (k x)).hasDerivAt.const_mul
        K).hasFDerivAt.hasMFDerivAt).comp x
          (hs.cut.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
      refine h1.congr_mfderiv ?_
      ext v
      exact mul_comm (G := ℝ) _ _
    show (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f' x) (X x) = _
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f' x _ :=
      hθk.add (hfm.1.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h2.mfderiv]
    rfl
  -- the critical points are the old ones, and the function is only raised there
  have hcrit : ∀ x, IsCriticalPoint (𝓡 3) f' x → IsCriticalPoint (𝓡 3) f x := fun x hx => by
    by_contra hc
    have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) f' x (X x) = 0 := DFunLike.congr_fun hx.2 (X x)
    rw [hrate x] at h0
    have hpos := hs.pseudoGradient.pos x hc
    rcases le_or_gt (k' x) 0 with hle | hgt
    · rw [hθder _ (hBδ x (Or.inl hle)).le] at h0
      linarith
    · nlinarith [mul_nonneg (mul_nonneg hK (hθd (k x))) hgt.le]
  have hlocal : ∀ x, δ < |k x| → ∃ C, f' =ᶠ[𝓝 x] fun z => C + f z := fun x hx => by
    have hkc := hs.cut.contMDiff.continuous.continuousAt (x := x)
    rcases lt_abs.1 hx with h | h
    · refine ⟨K, ?_⟩
      filter_upwards [hkc.eventually (eventually_gt_nhds (show -(δ / 2) < k x by linarith))] with z hz
      simp [f', hθ1 _ hz.le]
    · refine ⟨0, ?_⟩
      filter_upwards [hkc.eventually (eventually_lt_nhds (show k x < -δ by linarith))] with z hz
      simp [f', hθ0 _ hz.le]
  refine ⟨f', ⟨hf', fun x hx => ?_⟩, ⟨⟨hs.pseudoGradient.contMDiff_field, fun p hp =>
    hs.pseudoGradient.eq_zero p (hcrit p hp), fun p hp => ?_⟩, hs.cut, fun p hp => ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · have hc := hcrit x hx
    have hB' : x ∈ B := Or.inl (by simp [k', hs.pseudoGradient.eq_zero x hc])
    obtain ⟨C, hC⟩ := hlocal x (hBδ x hB')
    refine IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_ hC
    simpa using isNondegenerateCriticalPoint_affine (hfm.2 x hc) C one_ne_zero
  · by_cases hc : IsCriticalPoint (𝓡 3) f p
    · exfalso
      have hB' : p ∈ B := Or.inl (by simp [k', hs.pseudoGradient.eq_zero p hc])
      obtain ⟨C, hC⟩ := hlocal p (hBδ p hB')
      exact hp ((isCriticalPoint_iff_of_eventuallyEq hC).2
        ((isCriticalPoint_const_add_iff hfm.1 C p).2 hc))
    rw [hrate p]
    have hpos := hs.pseudoGradient.pos p hc
    rcases le_or_gt (k' p) 0 with hle | hgt
    · rw [hθder _ (hBδ p (Or.inl hle)).le]
      linarith
    · nlinarith [mul_nonneg (mul_nonneg hK (hθd (k p))) hgt.le]
  · have hc := hcrit p hp
    have hB' : p ∈ B := Or.inl (by simp [k', hs.pseudoGradient.eq_zero p hc])
    obtain ⟨C, hC⟩ := hlocal p (hBδ p hB')
    rw [hs.neg_iff p hc, isLowCritical_iff_of_eventuallyEq hC,
      isLowCritical_const_add_iff hfm.1]
  · have h1 : δ < -k x := by
      have := hBδ x (Or.inr hx)
      rwa [abs_of_neg (hAk x hx)] at this
    obtain ⟨C, hC⟩ := hlocal x (by rw [abs_of_neg (hAk x hx)]; exact h1)
    have h2 := hC.eq_of_nhds
    simp only [f', hθ0 (k x) (by linarith), mul_zero, zero_add] at h2
    obtain rfl : C = 0 := by linarith
    simpa using hC
  · filter_upwards [(hs.cut.contMDiff.continuous.continuousAt (x := x)).eventually
      (eventually_gt_nhds (show -(δ / 2) < k x by rw [hx]; linarith))] with z hz
    simp [f', hθ1 _ hz.le]

end HandleCalculus

end
