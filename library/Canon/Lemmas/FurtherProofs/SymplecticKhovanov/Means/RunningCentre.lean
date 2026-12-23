/-
A clock gives the time of a disc that moves off.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Clock
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.NeckEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignedCurve

/-!
# The time of a disc that moves off

A disc moves off to late or to early times.  In both cases a function that tells its time is, up to
the sign, a centre functional, for the time of the strip counted in the direction of the disc.

## Main results

* `SeidelSmith.IsClock.isCentre`: the centre functional.
-/

open Set Filter Metric Topology
open FloerAnalysis
open FloerAnalysis.GLUB (stripCurve stripPointIn IsCentre)

noncomputable section

namespace SeidelSmith

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E] {e : X → E}

/-- Two translations of a disc. -/
theorem translate_translate (a b : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) :
    translate a (translate b w) = translate (a + b) w := by
  simp only [translate_eq_comp_diskShift, ContinuousMap.comp_assoc, ← diskShift_add, add_comm]

variable {r : C(closedBall (0 : ℂ) 1, X)} {τ : C(closedBall (0 : ℂ) 1, X) → ℝ} {σ : ℝ}

/-- **A clock counts the time** in either direction of the strip. -/
theorem IsClock.exists_strictMonoOn_signed (h : IsClock e r τ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ δ > 0, ∃ R : ℝ,
      (∃ ε > 0, ∀ w b, (∀ s t, |t| ≤ R →
        dist (signedCurve e σ w s (b + t)) (signedCurve e σ r s t) ≤ ε) →
          StrictMonoOn (fun x => σ * (τ (translate (σ * (b + x)) w) - τ r)) (Icc (-δ) δ)) ∧
      ∀ η ∈ Ioc 0 δ, ∃ ε > 0, ∀ w b, (∀ s t, |t| ≤ R →
        dist (signedCurve e σ w s (b + t)) (signedCurve e σ r s t) ≤ ε) →
          σ * (τ (translate (σ * (b - η)) w) - τ r) < 0 ∧
            0 < σ * (τ (translate (σ * (b + η)) w) - τ r) := by
  obtain ⟨δ, hδ, R, ⟨ε, hε, hm⟩, hs⟩ := h.exists_strictMonoOn
  have htr (w : C(closedBall (0 : ℂ) 1, X)) (b x : ℝ) :
      translate (σ * (b + x)) w = translate (σ * x) (translate (σ * b) w) := by
    rw [translate_translate, mul_add, add_comm]
  refine ⟨δ, hδ, R, ⟨ε, hε, fun w b hw => ?_⟩, fun η hη => ?_⟩
  · have h1 := hm _ fun s t ht => dist_stripCurve_translate_le hσ hw s ht
    simp only [htr]
    rcases hσ with rfl | rfl
    · simpa [StrictMonoOn] using h1
    · intro x hx y hy hxy
      have h2 := h1 (a := -y) (b := -x) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
      simp only [neg_one_mul] at h2 ⊢
      linarith
  · obtain ⟨ε, hε, h1⟩ := hs η hη
    refine ⟨ε, hε, fun w b hw => ?_⟩
    obtain ⟨h2, h3⟩ := h1 _ fun s t ht => dist_stripCurve_translate_le hσ hw s ht
    rw [sub_eq_add_neg b, htr, htr]
    rcases hσ with rfl | rfl
    · simp only [one_mul] at h2 h3 ⊢
      constructor <;> linarith
    · simp only [neg_one_mul, neg_neg] at h2 h3 ⊢
      constructor <;> linarith

/-- **A clock is a centre functional** for the second of two discs. -/
theorem IsClock.isCentre (h : IsClock e r τ) (he : Function.Injective e) [T2Space X]
    (hσ : σ = 1 ∨ σ = -1) {f : Icc (0 : ℝ) 1 → ℝ → E} (S : Set C(closedBall (0 : ℂ) 1, X)) :
    IsCentre (fun w : S => signedCurve e σ w.1) f (signedCurve e σ r) (fun _ b => b)
      fun w x => σ * (τ (translate (σ * x) w.1) - τ r) := by
  obtain ⟨δ, hδ, R, ⟨ε, hε, hm⟩, hs⟩ := h.exists_strictMonoOn_signed hσ
  refine isCentre_of_strictMonoOn (R := R) ?_ ?_ hδ ⟨ε, hε, fun w => hm w.1⟩ fun η hη =>
    (hs η hη).imp fun ε h => ⟨h.1, fun w => h.2 w.1⟩
  · have h1 : Continuous fun p : S × ℝ => (σ * p.2, (p.1 : C(closedBall (0 : ℂ) 1, X))) := by
      fun_prop
    exact continuous_const.mul ((h.continuous.comp (continuous_comp_diskShift.comp h1)).sub
      continuous_const)
  · intro u v c huv x
    have h1 : v.1 = translate (σ * c) u.1 := GLUB.eq_of_forall_stripPointIn fun s t => he (by
      have h2 := huv s (σ * t)
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      simp only [signedCurve, mul_add, ← mul_assoc, hσ2, one_mul] at h2
      rwa [GLUB.translate_stripPointIn])
    rw [h1, translate_translate, mul_add]

end SeidelSmith
