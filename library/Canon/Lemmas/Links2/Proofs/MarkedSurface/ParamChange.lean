/-
Changes of the parameters of the curves of a diagram.
-/
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SmoothingSystem
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy

/-!
# Changes of parameter

A curve of a diagram on a marked surface may be run through with another parameter, forwards or
backwards.  The changes of parameter of one direction form a convex set, and the curves of a
transverse multicurve stay a transverse multicurve when their parameters are changed.

## Main definitions and results

* `Published2.Links.MarkedSurface.IsParamChange`: the changes of parameter of a curve.
* `Published2.Links.MarkedSurface.IsParamChange.lerp`: they form a convex set.
* `Published2.Links.MarkedSurface.isTransverseMulticurve_comp`: transverse multicurves.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface
open Canon.MarkedSurface.CurveDiagram

/-- The sign of a change of parameter: `-1` if it turns the curve around. -/
def turnSign (r : Bool) : ℝ := bif r then -1 else 1

/-- The square of a sign is one. -/
theorem turnSign_mul_self (r : Bool) : turnSign r * turnSign r = 1 := by
  cases r <;> simp [turnSign]

/-- A **change of parameter** of an arc (if `a` holds) or of a loop, which turns the curve around
if `r` holds: a smooth map without critical points that preserves or exchanges the ends of the unit
interval, or of degree one or minus one. -/
structure IsParamChange (a r : Bool) (w : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ w (paramDomain a)
  deriv_pos : ∀ t ∈ paramDomain a, 0 < turnSign r * derivWithin w (paramDomain a) t
  apply_endParam : a = true → ∀ b, w (endParam b) = endParam (b ^^ r)
  apply_add_one : a = false → ∀ t, w (t + 1) = w t + turnSign r

/-- The parameters of a curve form a convex set. -/
theorem convex_paramDomain (a : Bool) : Convex ℝ (paramDomain a) := by
  cases a
  exacts [convex_univ, convex_Icc 0 1]

/-- The parameters of a curve form a set on which derivatives are unique. -/
theorem uniqueDiffOn_paramDomain (a : Bool) : UniqueDiffOn ℝ (paramDomain a) := by
  cases a
  exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]

/-- The curve itself, or the curve run backwards. -/
theorem isParamChange_turn (a r : Bool) : IsParamChange a r fun t => bif r then 1 - t else t := by
  refine ⟨?_, fun t ht => ?_, fun _ b => ?_, fun _ t => ?_⟩
  · cases r
    exacts [contDiffOn_id, contDiffOn_const.sub contDiffOn_id]
  · have hu := uniqueDiffOn_paramDomain a t ht
    cases r
    · have h : derivWithin (fun t : ℝ => t) (paramDomain a) t = 1 := derivWithin_id _ _ hu
      simp [turnSign, h]
    · have h : derivWithin (fun t : ℝ => 1 - t) (paramDomain a) t = -1 :=
        ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt.derivWithin hu
      simp [turnSign, h]
  · cases r <;> cases b <;> simp [endParam]
  · cases r
    · simp [turnSign]
    · simp only [turnSign, cond_true]; ring

/-- Changes of parameter of one direction form a convex set. -/
theorem IsParamChange.lerp {a r : Bool} {w w' : ℝ → ℝ} (h : IsParamChange a r w)
    (h' : IsParamChange a r w') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsParamChange a r fun t => (1 - s) * w t + s * w' t := by
  refine ⟨(contDiffOn_const.mul h.contDiffOn).add (contDiffOn_const.mul h'.contDiffOn),
    fun t ht => ?_, fun ha b => ?_, fun ha t => ?_⟩
  · have hd := (((h.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt.const_mul
      (1 - s)).add ((h'.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt.const_mul
      s)).derivWithin (uniqueDiffOn_paramDomain a t ht)
    have hd' : derivWithin (fun t => (1 - s) * w t + s * w' t) (paramDomain a) t = _ := hd
    have h1 := h.deriv_pos t ht
    have h2 := h'.deriv_pos t ht
    rw [hd', mul_add, mul_left_comm, mul_left_comm _ s]
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) h1.le) (mul_pos h0 h2)
  · rw [h.apply_endParam ha, h'.apply_endParam ha]; ring
  · rw [h.apply_add_one ha, h'.apply_add_one ha]; ring

namespace IsParamChange

variable {a r : Bool} {w : ℝ → ℝ} (h : IsParamChange a r w)
include h

/-- A change of parameter is monotone in its direction. -/
theorem strictMonoOn : StrictMonoOn (fun t => turnSign r * w t) (paramDomain a) := by
  refine strictMonoOn_of_deriv_pos (convex_paramDomain a)
    (continuousOn_const.mul h.contDiffOn.continuousOn) fun t ht => ?_
  have hn := mem_interior_iff_mem_nhds.1 ht
  have hd : DifferentiableAt ℝ w t := (h.contDiffOn.contDiffAt hn).differentiableAt (by simp)
  have h1 := h.deriv_pos t (interior_subset ht)
  rw [derivWithin_of_mem_nhds hn] at h1
  rwa [deriv_const_mul _ hd]

/-- A change of parameter is injective. -/
theorem injOn : InjOn w (paramDomain a) := fun _ hs _ ht e =>
  h.strictMonoOn.injOn hs ht (congrArg (turnSign r * ·) e)

/-- Parameters inside the curve stay inside. -/
theorem mapsTo_innerDomain : MapsTo w (innerDomain a) (innerDomain a) := fun t ht => by
  cases a
  · trivial
  · have h0 := h.strictMonoOn (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
    have h1 := h.strictMonoOn (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
    have e0 := h.apply_endParam rfl false
    have e1 := h.apply_endParam rfl true
    simp only [endParam, cond_false, cond_true] at e0 e1
    simp only [e0, e1] at h0 h1
    cases r <;> simp [turnSign] at h0 h1 <;> constructor <;> linarith

/-- Parameters of the curve stay parameters of the curve. -/
theorem mapsTo_paramDomain : MapsTo w (paramDomain a) (paramDomain a) := fun t ht => by
  rcases mem_innerDomain_or_eq_endParam ht with h' | ⟨rfl, b, rfl⟩
  · exact innerDomain_subset _ (h.mapsTo_innerDomain h')
  · rw [h.apply_endParam rfl]
    exact endParam_mem_paramDomain _

/-- The change over an integer number of periods of a loop. -/
theorem apply_add_int (ha : a = false) (t : ℝ) (n : ℤ) : w (t + n) = w t + turnSign r * n := by
  have hp : Function.Periodic (fun t => w t - turnSign r * t) 1 := fun t => by
    simp only [h.apply_add_one ha]; ring
  have := hp.int_mul n t
  simp only [mul_one] at this
  linarith

/-- Inner parameters of one point of the curve come from parameters of one point. -/
theorem exists_eq_add_int {s t : ℝ} (hs : s ∈ innerDomain a) (ht : t ∈ innerDomain a)
    (he : ∃ k : ℤ, w t = w s + k) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := he
  cases a
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, turnSign r * m = k := by
      cases r
      exacts [⟨k, by simp [turnSign]⟩, ⟨-k, by simp [turnSign]⟩]
    exact ⟨m, h.injOn trivial trivial (by rw [h.apply_add_int rfl, hm, hk])⟩
  · have h1 := h.mapsTo_innerDomain hs
    have h2 := h.mapsTo_innerDomain ht
    have h3 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
    have h4 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [h1.2, h2.1]
    rw [Int.cast_lt] at h3 h4
    obtain rfl : k = 0 := by omega
    exact ⟨0, by
      rw [Int.cast_zero, add_zero] at hk ⊢
      exact h.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) hk⟩

variable {S : Canon.MarkedSurface} {c : ℝ → S.carrier}

/-- The velocity of a curve run through with another parameter. -/
theorem curveVelocityWithin_comp (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a)) {t : ℝ}
    (ht : t ∈ paramDomain a) : curveVelocityWithin S a (fun t => c (w t)) t =
      derivWithin w (paramDomain a) t • curveVelocityWithin S a c (w t) := by
  set d := derivWithin w (paramDomain a) t
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) w (paramDomain a) t
      (ContinuousLinearMap.toSpanSingleton ℝ d) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (h.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt.hasFDerivWithinAt
  have h2 := ((hc _ (h.mapsTo_paramDomain ht)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp t hd h.mapsTo_paramDomain
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c ∘ w) (paramDomain a) t (1 : ℝ) =
    d • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) (w t) (1 : ℝ)
  rw [h2.mfderivWithin (uniqueDiffOn_paramDomain a t ht).uniqueMDiffWithinAt]
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) (w t) ((1 : ℝ) • d) = _
  rw [one_smul]
  exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) (w t))
    (smul_eq_mul d (1 : ℝ) ▸ (mul_one d).symm)).trans (map_smul _ d (1 : ℝ))

/-- The velocities of a curve and of the same curve with another parameter are parallel. -/
theorem curveVelocityWithin_eq {c' : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    (he : ∀ t ∈ paramDomain a, c (w t) = c' t) {t : ℝ} (ht : t ∈ paramDomain a) :
    curveVelocityWithin S a c' t =
      derivWithin w (paramDomain a) t • curveVelocityWithin S a c (w t) := by
  rw [← h.curveVelocityWithin_comp hc ht, curveVelocityWithin, curveVelocityWithin,
    mfderivWithin_congr (fun s hs => (he s hs).symm) (he t ht).symm]
  rfl

/-- The direction in which an arc run through with another parameter leaves its ends. -/
theorem endVelocity_comp (ha : a = true)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a)) (b : Bool) :
    endVelocity S (fun t => c (w t)) b =
      (turnSign r * derivWithin w (paramDomain a) (endParam b)) • endVelocity S c (b ^^ r) := by
  subst ha
  rw [endVelocity, endVelocity, h.curveVelocityWithin_comp hc (endParam_mem_paramDomain b),
    h.apply_endParam rfl, smul_smul, smul_smul]
  congr 1
  cases r <;> cases b <;> simp [turnSign]

end IsParamChange

/-- **Transverse multicurves stay transverse** when the parameters of their curves are changed. -/
theorem isTransverseMulticurve_comp {S : Canon.MarkedSurface} {n : ℕ} {a r : Fin n → Bool}
    {c w : Fin n → ℝ → _} (h : IsTransverseMulticurve S a c)
    (hw : ∀ i, IsParamChange (a i) (r i) (w i)) :
    IsTransverseMulticurve S a fun i t => c i (w i t) := by
  have hsm := h.2.1
  have hv := fun i t ht => (hw i).curveVelocityWithin_comp (hsm i) (t := t) ht
  have hd : ∀ i, ∀ t ∈ paramDomain (a i), derivWithin (w i) (paramDomain (a i)) t ≠ 0 :=
    fun i t ht h0 => by
      have := (hw i).deriv_pos t ht
      rw [h0, mul_zero] at this
      exact this.false
  have hin := fun i => (hw i).mapsTo_innerDomain
  have hsub := fun i => innerDomain_subset (a i)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun i hi t => ?_, fun i => ?_, fun i t ht => ?_, fun i hi b => ⟨?_, fun hb => ?_⟩,
    fun i t ht => h5 i _ (hin i ht), fun i j s hs t ht he hne => ?_,
    fun i j k x hx s hs t ht he he' => ?_, fun i j hi hj b b' he hne ρ hρ => ?_⟩
  · show c i (w i (t + 1)) = c i (w i t)
    rw [(hw i).apply_add_one hi]
    cases r i
    · exact h1 i hi _
    · exact (h1 i hi).sub_eq (w i t)
  · exact (h2 i).comp (hw i).contDiffOn.contMDiffOn (hw i).mapsTo_paramDomain
  · rw [hv i t ht]
    exact smul_ne_zero (hd i t ht) (h3 i _ ((hw i).mapsTo_paramDomain ht))
  · beta_reduce
    rw [(hw i).apply_endParam hi]
    exact (h4 i hi _).1
  · beta_reduce at hb ⊢
    rw [(hw i).apply_endParam hi] at hb
    rw [(hw i).endVelocity_comp hi (h2 i), PiLp.smul_apply]
    exact smul_ne_zero ((hw i).deriv_pos _ (hi ▸ endParam_mem_paramDomain b)).ne' ((h4 i hi _).2 hb)
  · rw [hv i s (hsub i hs), hv j t (hsub j ht)]
    have hli := h6 i j _ (hin i hs) _ (hin j ht) he fun ⟨hij, hk⟩ => hne ⟨hij, by
      subst hij; exact (hw i).exists_eq_add_int hs ht hk⟩
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro x y hxy
    rw [smul_smul, smul_smul] at hxy
    obtain ⟨hx, hy⟩ := hli _ _ hxy
    exact ⟨(mul_eq_zero.1 hx).resolve_right (hd i s (hsub i hs)),
      (mul_eq_zero.1 hy).resolve_right (hd j t (hsub j ht))⟩
  · rcases h7 i j k _ (hin i hx) _ (hin j hs) _ (hin k ht) he he' with
      ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · exact .inl ⟨rfl, (hw i).exists_eq_add_int hx hs hk⟩
    · exact .inr (.inl ⟨rfl, (hw j).exists_eq_add_int hs ht hk⟩)
    · exact .inr (.inr ⟨rfl, (hw i).exists_eq_add_int hx ht hk⟩)
  · beta_reduce at he ⊢
    rw [(hw i).apply_endParam hi, (hw j).apply_endParam hj] at he
    rw [(hw i).endVelocity_comp hi (h2 i), (hw j).endVelocity_comp hj (h2 j)]
    have hp := (hw i).deriv_pos _ (hi ▸ endParam_mem_paramDomain b)
    have hp' := (hw j).deriv_pos _ (hj ▸ endParam_mem_paramDomain b')
    set x := turnSign (r i) * derivWithin (w i) (paramDomain (a i)) (endParam b)
    set y := turnSign (r j) * derivWithin (w j) (paramDomain (a j)) (endParam b')
    intro e
    refine h8 i j hi hj _ _ he (fun ⟨hij, hb⟩ => hne ⟨hij, ?_⟩) (x⁻¹ * (ρ * y)) (by positivity) ?_
    · subst hij
      simpa using hb
    · rw [mul_smul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

end Published2.Links.MarkedSurface
