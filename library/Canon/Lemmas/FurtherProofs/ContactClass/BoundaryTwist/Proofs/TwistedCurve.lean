/-
The value of a cocycle on a curve turned once in a band.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.CurveValues

/-!
# The value on a twisted curve

A curve crosses a band once.  After a turn against the direction of the core it runs first once
along the core backwards and then as before, so the value of a cocycle on it is the product of the
inverse of the value on the core and the old value.

## Main result

* `FurtherProofs.ContactClass.circleValue_bandShift`
-/

open Set Topology Function FloerAnalysis FloerAnalysis.Surgery VanKampen
open FloerAnalysis.Isotopy (IsBand)
open scoped Manifold Real ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {H : Type*} [Group H]
  {Φ : ∀ a b : S, Path a b → H}

/-- **The value on a twisted curve.** -/
theorem circleValue_bandShift (hΦ : IsCocycleOn univ Φ) {G : ℝ × ℝ → S} (hG : IsBand G)
    {γ c : Circle → S} {s₀ δ : ℝ} (hγ : IsBandRadius G γ s₀)
    (hc : ∀ s : ℝ, c (Circle.exp s) = G (s₀ + s, 0)) {χ : ℝ → ℝ} (hχ : IsShift δ χ)
    (h0 : ∀ r ≤ 0, χ r = 0) (h1 : ∀ r, δ ≤ r → χ r = -(2 * π)) :
    circleValue Φ (bandShift G χ ∘ γ) = (circleValue Φ c)⁻¹ * circleValue Φ γ := by
  have hδ : 0 < δ := by
    by_contra hδ
    have := (h0 0 le_rfl).symm.trans (h1 0 (not_lt.1 hδ))
    linarith [Real.pi_pos]
  have hGc := hG.contMDiff.continuous
  have hγc : Continuous fun t : ℝ => γ (Circle.exp t) :=
    hγ.isSmoothEmbedding.isEmbedding.continuous.comp Circle.exp.continuous
  have hper : ∀ t, G (s₀ + -(2 * π), t) = G (s₀, t) := fun t => by
    rw [← hG.periodic (s₀ + -(2 * π))]
    ring_nf
  -- beyond the band the curve is as before
  have hfar : ∀ t ∈ Icc δ (2 * π), bandShift G χ (γ (Circle.exp t)) = γ (Circle.exp t) := by
    intro t ht
    by_cases hb : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ γ (Circle.exp t) = G p
    · obtain ⟨p, hp, hpt⟩ := hb
      obtain ⟨θ, hθ, hθt⟩ := hγ.eq_exp _ p hp hpt
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hθt
      rw [hθt, hγ.apply_exp θ hθ, hG.bandShift_apply χ (p := (s₀, θ)) hθ]
      have hθ' := abs_lt.1 hθ
      rcases le_or_gt θ 0 with hle | hpos
      · rw [h0 θ hle, add_zero]
      · have hk0 : k = 0 := by
          have a1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, ht.2]
          have a2 : (-1 : ℝ) < k := by nlinarith [Real.pi_gt_three, ht.1]
          have a1' : k < 1 := by exact_mod_cast a1
          have a2' : -1 < k := by exact_mod_cast a2
          omega
        rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
        rw [h1 θ (hk ▸ ht.1), hper]
    · push Not at hb
      exact bandShift_of_notMem χ fun p hp h => hb p hp h.symm
  have hnear : ∀ t ∈ Icc 0 δ, bandShift G χ (γ (Circle.exp t)) = G (s₀ + χ t, t) := fun t ht => by
    have ht1 : |t| < 1 := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hχ.lt_one
    rw [hγ.apply_exp t ht1, hG.bandShift_apply χ (p := (s₀, t)) ht1]
  have hcont : Continuous fun t : ℝ => bandShift G χ (γ (Circle.exp t)) :=
    (hG.contMDiff_bandShift hχ).continuous.comp hγc
  have hδ2 : δ ≤ 2 * π := by linarith [hχ.lt_one, Real.pi_gt_three]
  have chasles : ∀ {F : ℝ → S}, Continuous F → ∀ a b c, segOn Φ F a b * segOn Φ F b c =
      segOn Φ F a c := fun hF a b c => hΦ.segOn_mul_segOn ordConnected_univ hF.continuousOn
    (fun _ _ => trivial) trivial trivial trivial
  -- the turn in the band
  have e1 : segOn Φ (fun t => bandShift G χ (γ (Circle.exp t))) 0 δ =
      segOn Φ (fun s => G (s, 0)) s₀ (s₀ + -(2 * π)) * segOn Φ (fun t => γ (Circle.exp t)) 0 δ := by
    rw [segOn_congr Φ (G := fun t => G (s₀ + χ t, t)) fun t ht => hnear t (uIcc_of_le hδ.le ▸ ht),
      segOn_congr Φ (F := fun t => γ (Circle.exp t)) (G := fun t => G (s₀ + -(2 * π), t))
        fun t ht => by
          rw [uIcc_of_le hδ.le] at ht
          exact (hγ.apply_exp t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hχ.lt_one)).trans
            (hper t).symm]
    exact (segOn_mul_segOn_of_continuous hΦ hGc (fun _ => trivial) (c₁ := fun s => (s, 0))
      (c₂ := fun t => (s₀ + -(2 * π), t)) (c₃ := fun t => (s₀ + χ t, t)) (by fun_prop) (by fun_prop)
      (by have := hχ.contDiff.continuous; fun_prop) rfl (by simp [h0 0 le_rfl])
      (by simp [h1 δ le_rfl])).symm
  have e2 : segOn Φ (fun s => G (s, 0)) s₀ (s₀ + -(2 * π)) = (circleValue Φ c)⁻¹ := by
    have hG0 : Continuous fun s => G (s, 0) := by fun_prop
    rw [circleValue, funext hc, segOn_symm hΦ hG0 (fun _ => trivial)]
    congr 1
    have h2 := segOn_add_period hΦ hG0 (fun _ => trivial) (fun s => hG.periodic s 0) 1
      (s₀ + -(2 * π)) s₀
    rw [← h2]
    have h3 := hΦ.segOn_comp (F := fun s => G (s, 0)) (a := 0) (b := 2 * π) (θ := fun s => s₀ + s)
      ordConnected_univ hG0.continuousOn (fun _ _ => trivial) (by fun_prop) fun _ _ => trivial
    rw [h3]
    congr 1 <;> push_cast <;> ring
  rw [circleValue]
  show segOn Φ (fun t => bandShift G χ (γ (Circle.exp t))) 0 (2 * π) = _
  rw [← chasles hcont 0 δ, e1, e2, segOn_congr Φ (a := δ) fun t ht => hfar t (uIcc_of_le hδ2 ▸ ht),
    mul_assoc, chasles hγc]
  rfl

end FurtherProofs.ContactClass

end
