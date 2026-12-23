/-
The cores of framed links that run straight through the tubes of 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.FootFans
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameMap
import Canon.Lemmas.FurtherNotions.KirbyValue.Lifts

/-!
# The frames of a fan

The bands of a framed link that runs straight through the tube of a 1-handle form fans at its feet.
The cores of a fan are rays in the plane of the picture, and its framing vectors point to the
viewer, up to multiples of the velocities.

## Main results

* `FurtherNotions.KirbyFullness.RunsStraight.isFrame`
-/

open Set Function Filter Topology Skein FurtherNotions.RelativeHandlebody
open FurtherNotions.RelativeHandlebody.Region
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

variable {R : Region} {φ : AttachingMap} {n k : ℕ} {b : Fin n → ℝ × ℝ → R.Front} {ε : ℝ}
  {a : Fin k → ℝ} {w ρ : ℝ}

/-- **The cores near a foot** run along the middle lines of the fan, and up to multiples of their
velocities the framing vectors point to the viewer. -/
theorem RunsStraight.isFrame (h : RunsStraight R φ b ε a w ρ) (hb : IsBandFamily (𝓡 3) b)
    (hw : 0 < w) {e : Bool} (hφ : ContDiff ℝ ∞ (φ e)) {v τ ν : Space} (hv : 1 / 2 < ‖v‖)
    (hv' : ‖v‖ < ρ) (hf : R.IsFrame (φ e) b v τ ν) :
    v 1 = 0 ∧ 0 < ε * v 2 ∧ (∃ j, v 0 = a j * (ε * v 2)) ∧
      ∃ x : ℝ, ∃ y > (0 : ℝ), ν = x • τ - EuclideanSpace.single 1 y := by
  obtain ⟨i, s, κ, hκ, hev, rfl, rfl, rfl⟩ := hf
  have hc : ContinuousAt κ (s, 0) := hκ.continuousAt
  have ht : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| ≤ 1 :=
    (continuous_snd.abs.continuousAt.eventually_lt_const (show |((s, 0) : ℝ × ℝ).2| < 1 by
      simp)).mono fun q hq => hq.le
  have hfan : ∀ᶠ q in 𝓝 (s, 0), 0 < ε * κ q 2 ∧ κ q 1 = -(w * q.2 * (ε * κ q 2)) ∧
      ∃ j, κ q 0 = a j * (ε * κ q 2) := by
    filter_upwards [hev, ht, hc.norm.eventually_const_lt hv, hc.norm.eventually_lt_const hv']
      with q h1 h2 h3 h4
    exact (h e (κ q) h3 h4 h1.1 q.2 h2).1 ⟨i, q.1, h1.2.symm⟩
  obtain ⟨h0, h1, j, hj⟩ := hfan.self_of_nhds
  have hi : ∀ i, HasFDerivAt (fun q => κ q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ κ (s, 0))) (s, 0) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (s, 0)
      (hκ.differentiableAt (by simp)).hasFDerivAt
  -- the slope is locally constant
  have hslope : ∀ᶠ q in 𝓝 (s, 0), κ q 0 = a j * (ε * κ q 2) := by
    have hm : ContinuousAt (fun q => κ q 0 / (ε * κ q 2)) (s, 0) :=
      (hi 0).continuousAt.div (continuousAt_const.mul (hi 2).continuousAt) h0.ne'
    have hT : IsClosed (range a \ {a j}) := ((finite_range a).sdiff).isClosed
    have hmj : κ (s, 0) 0 / (ε * κ (s, 0) 2) ∉ range a \ {a j} := by
      rw [hj, mul_div_cancel_right₀ _ h0.ne']
      exact fun h => h.2 rfl
    filter_upwards [hfan, hm.eventually (hT.isOpen_compl.mem_nhds hmj)]
      with q ⟨h2, _, l, hl⟩ h3
    rw [hl, mul_div_cancel_right₀ _ h2.ne'] at h3
    rw [hl, not_not.1 fun h4 => h3 ⟨mem_range_self l, h4⟩]
  have hd0 : ∀ u, fderiv ℝ κ (s, 0) u 0 = a j * (ε * fderiv ℝ κ (s, 0) u 2) := fun u =>
    DFunLike.congr_fun ((hi 0).unique
      ((((hi 2).const_mul ε).const_mul (a j)).congr_of_eventuallyEq hslope)) u
  have hd1 : ∀ u, fderiv ℝ κ (s, 0) u 1 = -(w * u.2 * (ε * κ (s, 0) 2)) := fun u => by
    have h3 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).const_mul w).mul
      ((hi 2).const_mul ε)
    have h4 := DFunLike.congr_fun ((hi 1).unique (h3.neg.congr_of_eventuallyEq
      (hfan.mono fun q hq => hq.2.1))) u
    rw [mul_comm (w * u.2)]
    simpa using h4
  -- the core is immersed
  have hinj : Injective (fderiv ℝ κ (s, 0)) := by
    have h3 := injective_fderiv_of_lift (k := φ e ∘ κ) (hb.2.2.1 i s 0 (by simp))
      ((hφ.differentiable (by simp) _).comp (s, 0) (hκ.differentiableAt (by simp))) hev
    rw [fderiv_comp (s, 0) (hφ.differentiable (by simp) _) (hκ.differentiableAt (by simp))] at h3
    exact Injective.of_comp h3
  have hτ : fderiv ℝ κ (s, 0) (1, 0) 2 ≠ 0 := fun h3 => by
    have h4 : fderiv ℝ κ (s, 0) (1, 0) = fderiv ℝ κ (s, 0) 0 := by
      rw [map_zero]
      ext i
      fin_cases i
      · simp [hd0, h3]
      · simp [hd1]
      · exact h3
    simpa using hinj h4
  refine ⟨by simpa using h1, h0, ⟨j, hj⟩, fderiv ℝ κ (s, 0) (0, 1) 2 / fderiv ℝ κ (s, 0) (1, 0) 2,
    w * (ε * κ (s, 0) 2), mul_pos hw h0, ?_⟩
  ext i
  fin_cases i
  · simp [hd0]
    field_simp
  · simp [hd1]
  · simp
    field_simp

end FurtherNotions.KirbyFullness

end
