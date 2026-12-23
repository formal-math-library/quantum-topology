/-
A radius of a band, turned or not, and the core.
-/
import Canon.Lemmas.FloerAnalysis.INV.CrossingSlide
import Canon.Lemmas.FloerAnalysis.SURG.RadialBands
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCrossing
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve

/-!
# A radius and the core of a band

A circle that crosses a positive band along one radius crosses the core of the band once, from the
right to the left.  The same holds after a twist of the band that fixes the low half.

## Main definition

* `FurtherProofs.ContactClass.coreFrom`: the core from a given point on.

## Main results

* `FurtherProofs.ContactClass.coreFrom_eq_twisted_iff`: the circles meet once.
* `FurtherProofs.ContactClass.im_coreFrom_twisted_pos`: the sign of the crossing.
-/

open Set Function Topology Filter HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The core of a band, from the angle `s₀` on. -/
def coreFrom (G : ℝ × ℝ → S) (s₀ : ℝ) : Circle → S :=
  graphCircle (fun p => G (p.1 + s₀, p.2)) 0

variable [RiemannSurface S] {G : ℝ × ℝ → S} {s₀ : ℝ}

/-- The points of the core. -/
theorem coreFrom_exp (hG : IsBand G) (s : ℝ) : coreFrom G s₀ (Circle.exp s) = G (s₀ + s, 0) := by
  rw [add_comm]
  exact graphCircle_zero_exp (INV.isBand_shift hG s₀) s

/-- The core is an embedded circle. -/
theorem isSmoothEmbedding_coreFrom (hG : IsBand G) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (coreFrom G s₀) :=
  (INV.isBand_shift hG s₀).isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
    fun _ => abs_zero.trans_lt one_pos

/-- The core has the same points from every angle on. -/
theorem range_coreFrom (hG : IsBand G) : range (coreFrom G s₀) = range (graphCircle G 0) := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨z, rfl⟩ <;> obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  · exact ⟨Circle.exp (s₀ + s), (graphCircle_zero_exp hG _).trans (coreFrom_exp hG s).symm⟩
  · refine ⟨Circle.exp (s - s₀), ?_⟩
    rw [coreFrom_exp hG, add_sub_cancel]
    exact (graphCircle_zero_exp hG _).symm

variable {γ : Circle → S} {χ : ℝ → ℝ}

omit [RiemannSurface S] in
/-- A twisted radius in the band. -/
theorem twisted_exp (hG : IsBand G) (hγ : IsBandRadius G γ s₀) {θ : ℝ} (hθ : |θ| < 1) :
    (bandShift G χ ∘ γ) (Circle.exp θ) = G (s₀ + χ θ, θ) := by
  rw [comp_apply, hγ.apply_exp θ hθ, hG.bandShift_apply χ (p := (s₀, θ)) hθ]

/-- **A twisted radius meets the core once.** -/
theorem coreFrom_eq_twisted_iff (hG : IsBand G) (hγ : IsBandRadius G γ s₀) (h0 : χ 0 = 0)
    (s t : Circle) : coreFrom G s₀ s = (bandShift G χ ∘ γ) t ↔ s = 1 ∧ t = 1 := by
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective s
    rw [coreFrom_exp hG] at h
    have h1 : γ t = G (s₀ + s + (-χ) 0, 0) := by
      rw [← hG.bandShift_apply (-χ) (p := (s₀ + s, 0)) (by simp), h, comp_apply, hG.bandShift_neg]
    obtain ⟨θ, hθ, rfl⟩ := hγ.eq_exp t _ (by simp) h1
    rw [hγ.apply_exp θ hθ] at h1
    obtain ⟨h2, k, hk⟩ := hG.injective (s₀, θ) (s₀ + s + (-χ) 0, 0) hθ (by simp) h1
    obtain rfl : θ = 0 := h2
    refine ⟨?_, Circle.exp_zero⟩
    rw [← Circle.exp_zero, Circle.exp_eq_exp]
    refine ⟨-k, ?_⟩
    simp only [Pi.neg_apply, h0] at hk
    push_cast
    linarith
  · rintro ⟨rfl, rfl⟩
    rw [← Circle.exp_zero, coreFrom_exp hG, twisted_exp hG hγ (by simp), h0]

/-- **The sign of the crossing with a twisted radius.** -/
theorem im_coreFrom_twisted_pos (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))))
    (hγ : IsBandRadius G γ s₀) {δ : ℝ} (hχ : IsShift δ χ) (h0 : χ 0 = 0) :
    0 < (conj (velocity (coreFrom G s₀) 1) * velocity (bandShift G χ ∘ γ) 1).im := by
  have h1 : velocity (coreFrom G s₀) 1 = bandDeriv G (s₀, 0) (1, 0) := by
    have := hG.velocity_eq (c := coreFrom G s₀) (q := fun s => (s₀ + s, 0)) (θ := 0) (v := (1, 0))
      (((isSmoothEmbedding_coreFrom hG).contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (((hasDerivAt_id (0 : ℝ)).const_add s₀).prodMk (hasDerivAt_const 0 0))
      (Eventually.of_forall (coreFrom_exp hG))
    rwa [Circle.exp_zero, add_zero] at this
  have h2 : velocity (bandShift G χ ∘ γ) 1 = bandDeriv G (s₀, 0) (deriv χ 0, 1) := by
    have := hG.velocity_eq (c := bandShift G χ ∘ γ) (q := fun s => (s₀ + χ s, s)) (θ := 0)
      (v := (deriv χ 0, 1)) ((((hG.contMDiff_bandShift hχ).comp
        hγ.isSmoothEmbedding.contMDiff).comp contMDiff_circleExp).of_le (by simp))
      ((((hχ.contDiff.differentiable (by simp)) 0).hasDerivAt.const_add s₀).prodMk
        (hasDerivAt_id 0))
      (by
        filter_upwards [eventually_abs_sub_lt (0 : ℝ) one_pos] with θ hθ
        exact twisted_exp hG hγ (by simpa using hθ))
    rwa [Circle.exp_zero, h0, add_zero] at this
  rw [im_conj_mul_eq_signedArea, h1, h2, Isotopy.signedArea_map]
  have := hpos (s₀, 0) (by simp)
  simpa using this

end FurtherProofs.ContactClass

end
