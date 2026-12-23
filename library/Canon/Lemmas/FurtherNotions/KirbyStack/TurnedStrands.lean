/-
The picture of two strands through a 1-handle of which the lower one is turned up.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Crossed
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedLeg

/-!
# Strands that are turned up

Two vertical strands run through a 1-handle, one from below and one from above.  The lower one is
turned in the tube of the handle, so that it ends on the upper side of the coupons in the feet.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsTurned`: bands with the lower strands turned up.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasFrames.turned_inter_ball_eq`: their picture in the
  ball of a foot.
-/

open Set Function Filter Metric Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

section

variable {β : ℝ → ℝ} {v : Space} {x : ℝ}

/-- The turn of the lower half does not move the upper half. -/
theorem turnLower_of_pos (hv : 0 < v 2) : turnLower β v = v :=
  if_neg hv.not_gt

/-- In the upper half the turn of the lower half has the identity as differential. -/
theorem fderiv_turnLower_of_pos (hv : 0 < v 2) (w : Space) : fderiv ℝ (turnLower β) v w = w := by
  have h : turnLower β =ᶠ[𝓝 v] id := by
    filter_upwards [(EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.continuousAt.eventually
      (lt_mem_nhds hv)] with w hw using turnLower_of_pos hw
  rw [h.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

/-- The turn of the velocity of a lower strand. -/
theorem fderiv_turnLower_single (hβ : ContDiff ℝ ∞ β) (hx : 0 < x) (a : ℝ) :
    fderiv ℝ (turnLower β) (EuclideanSpace.single 2 (-x)) (EuclideanSpace.single 2 a) =
      -a • deriv (turnedLeg β) x := by
  rw [show (EuclideanSpace.single 2 a : Space) = a • EuclideanSpace.single 2 1 by
    ext j
    simp, map_smul, fderiv_turnLower_single_two hβ hx, smul_neg, neg_smul]

/-- The turn of the framing vector of a lower strand. -/
theorem fderiv_turnLower_sub (hβ : ContDiff ℝ ∞ β) (hx : 0 < x) (a b : ℝ) :
    fderiv ℝ (turnLower β) (EuclideanSpace.single 2 (-x))
      (EuclideanSpace.single 2 a - EuclideanSpace.single 1 b) =
        -a • deriv (turnedLeg β) x - EuclideanSpace.single 1 b := by
  rw [map_sub, fderiv_turnLower_single hβ hx, show (EuclideanSpace.single 1 b : Space) =
    b • EuclideanSpace.single 1 1 by
      ext j
      simp, map_smul, fderiv_turnLower_single_one hβ hx]

end

namespace OneHandlebody

variable {s t n : ℕ} {V : OneHandlebody s t} {g g' : Fin n → ℝ × ℝ → V.region.Front}
  {φ : AttachingMap} {β : ℝ → ℝ} {e : Bool} {r₀ : ℝ} {C : Type*} {X : C} {d : Bool → Bool}

variable (V g g' φ β) in
/-- The bands `g'` are the bands `g` with the lower strands through the 1-handle `φ` turned up. -/
def IsTurned : Prop :=
  ∀ e, ∀ v ∈ shell, ∀ τ ν, V.region.IsFrame (φ e) g' v τ ν ↔
    ∃ w τ' ν', V.region.IsFrame (φ e) g w τ' ν' ∧ v = turnLower β w ∧
      τ = fderiv ℝ (turnLower β) w τ' ∧ ν = fderiv ℝ (turnLower β) w ν'

/-- **The picture of the turned strands.** -/
theorem HasFrames.turned_inter_ball_eq (h : V.HasFrames g φ e d) (hg' : V.IsTurned g g' φ β)
    (hβ : ContDiff ℝ ∞ β) (hφ : φ ∈ V.handles) (hup : IsUprightFoot φ e r₀) :
    {z | z ∈ frameFigure V.height X (V.IsPicturePoint (cutRadius fun _ => 1) g') ∧
      z.1 ∈ toCube V.height '' (φ e '' ball 0 2)} =
    frameFigure V.height X fun p τ ν => ∃ x ∈ Ico (1 : ℝ) 2, ν = EuclideanSpace.single 1 (-1) ∧
      (p = φ e (EuclideanSpace.single 2 x) ∧ τ = EuclideanSpace.single 2 (outward (d true)) ∨
        p = φ e (turnedLeg β x) ∧
          τ = -outward (d false) • mirror e (deriv (turnedLeg β) x)) := by
  rw [frameFigure_inter_ball hφ hup]
  have ho : ∀ d : Bool, outward d * outward d = 1 := fun d => by cases d <;> simp [outward]
  have ht : outward true = 1 := if_pos rfl
  have hf : outward false = -1 := if_neg Bool.false_ne_true
  refine Subset.antisymm (frameFigure_subset ?_) (frameFigure_subset ?_)
  · rintro _ _ _ ⟨v, τ, ν, hv, hf', rfl, rfl, rfl⟩
    obtain ⟨v₀, τ₀, ν₀, hf₀, rfl, rfl, rfl⟩ := (hg' e v ⟨by linarith [hv.1], hv.2⟩ τ ν).1 hf'
    rw [norm_turnLower] at hv
    obtain ⟨top, x, hx, c, hc, b, hb, a, rfl, rfl, rfl⟩ := h.1 v₀ τ₀ ν₀ hv hf₀
    have hx0 : 0 < x := by linarith [hx.1]
    refine ⟨c⁻¹, inv_pos.2 hc, b⁻¹, inv_pos.2 hb, -(a * outward (d top) / (b * c)), x, hx, ?_⟩
    cases top
    · rw [hf, neg_one_mul, turnLower_single β hx0, fderiv_turnLower_single hβ hx0,
        fderiv_turnLower_sub hβ hx0, mirror_sub, mirror_smul, mirror_smul, mirror_single_one]
      refine ⟨?_, Or.inr ⟨rfl, ?_⟩⟩
      · ext i
        fin_cases i <;> simp
        · field_simp
          linear_combination a * (mirror e (deriv (turnedLeg β) x)) 0 * ho (d false)
        · field_simp
          linear_combination a * (mirror e (deriv (turnedLeg β) x)) 1 * ho (d false)
        · field_simp
          linear_combination a * (mirror e (deriv (turnedLeg β) x)) 2 * ho (d false)
      · rw [smul_smul]
        congr 1
        field_simp
    · rw [ht, one_mul]
      have hx2 : 0 < (EuclideanSpace.single 2 x : Space) 2 := by simpa using hx0
      rw [turnLower_of_pos hx2, fderiv_turnLower_of_pos hx2, fderiv_turnLower_of_pos hx2]
      refine ⟨?_, Or.inl ⟨rfl, ?_⟩⟩
      · rw [mirror_sub, mirror_single_two, mirror_single_two, mirror_single_one]
        ext i
        fin_cases i <;> simp [hb.ne']
        field_simp
        linear_combination -a * ho (d true)
      · rw [mirror_single_two]
        ext i
        fin_cases i <;> simp [hc.ne']
  · rintro _ _ _ ⟨x, hx, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hx0 : 0 < x := by linarith [hx.1]
      have hx2 : 0 < (EuclideanSpace.single 2 x : Space) 2 := by simpa using hx0
      obtain ⟨c, hc, b, hb, a, hf₀⟩ := h.2 true x hx
      rw [ht, one_mul] at hf₀
      refine ⟨c, hc, b, hb, a * outward (d true), _, _, _, ?_, (hg' e _ ?_ _ _).2 ⟨_, _, _, hf₀,
        (turnLower_of_pos hx2).symm, rfl, rfl⟩, rfl, ?_, ?_⟩
      · rwa [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hx0]
      · rw [shell, mem_ofPred_eq, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hx0]
        exact ⟨by linarith [hx.1], hx.2⟩
      · rw [fderiv_turnLower_of_pos hx2, mirror_single_two]
        ext i
        fin_cases i <;> simp
      · rw [fderiv_turnLower_of_pos hx2, mirror_sub, mirror_single_two, mirror_single_one]
        ext i
        fin_cases i <;> simp
        linear_combination a * ho (d true)
    · have hx0 : 0 < x := by linarith [hx.1]
      obtain ⟨c, hc, b, hb, a, hf₀⟩ := h.2 false x hx
      rw [hf, neg_one_mul] at hf₀
      have hn : ‖turnedLeg β x‖ = x := by
        rw [← turnLower_single β hx0, norm_turnLower, PiLp.norm_single, Real.norm_eq_abs, abs_neg,
          abs_of_pos hx0]
      refine ⟨c, hc, b, hb, a * outward (d false), _, _, _, ?_, (hg' e _ ?_ _ _).2 ⟨_, _, _, hf₀,
        (turnLower_single β hx0).symm, rfl, rfl⟩, rfl, ?_, ?_⟩
      · rwa [hn]
      · rw [shell, mem_ofPred_eq, hn]
        exact ⟨by linarith [hx.1], hx.2⟩
      · rw [fderiv_turnLower_single hβ hx0, mirror_smul, smul_smul]
        congr 1
        ring
      · rw [fderiv_turnLower_sub hβ hx0, mirror_sub, mirror_smul, mirror_single_one]
        ext i
        fin_cases i <;> simp
        · linear_combination a * (mirror e (deriv (turnedLeg β) x)) 0 * ho (d false)
        · linear_combination -a * (mirror e (deriv (turnedLeg β) x)) 1 * ho (d false)
        · linear_combination a * (mirror e (deriv (turnedLeg β) x)) 2 * ho (d false)

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
