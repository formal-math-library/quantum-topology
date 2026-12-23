/-
Fans of a framing turned about the normal of a surface, up to lengths.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanNormal
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseUnit
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceChart

/-!
# Fans and turns about the normal

Near a point of the Heegaard surface a fan is close to the normal of the surface. So a framing with
a fan may be turned there by the unit quaternions of `phaseUnit`, which turn the first vector away
from the normal, and keeps its fan. Nothing can be turned near the zeros of the combing.

## Main definitions

* `turnRegion F h σ γ Θ`: the points near which the framing may be turned.

## Main results

* `mem_turnRegion`: it contains the points of the surface off the zeros of the combing.
* `isFan_phaseUnit`: the turned framing has the same fan.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ e Θ : EuclideanSpace ℝ (Fin 3) → M} {p : M}

/-- The points near which the first vector of the framing `F` stays away from the opposite of the
fan `Θ` when it is turned away from the normal of the surface `h = 0`. -/
def turnRegion (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ)
    (σ : ℝ) (γ : Fin g → Circle → M) (Θ : EuclideanSpace ℝ (Fin 3) → M) : Set M :=
  {p | (∀ j, p ≠ γ j 1) ∧ ∃ κ < 1, ∀ᶠ x in 𝓝 p, (gradVec F h x ≠ 0 ∧ σ * unitNormal F h x 0 < 1) ∧
    ∀ v, 0 < σ * v 2 → Θ v = x → ∀ c : ℂ, ‖c‖ ≤ 1 → σ * inner ℝ (fanVelocity F Θ v)
      (rotor (phaseUnit c (σ • unitNormal F h x)) (EuclideanSpace.single 0 1)) ≤
        κ * ‖fanVelocity F Θ v‖}

/-- This set is open. -/
theorem isOpen_turnRegion [T2Space M] : IsOpen (turnRegion F h σ γ Θ) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨h1, κ, hκ, h2⟩ := hp
  filter_upwards [eventually_all.2 fun j => isOpen_ne.mem_nhds (h1 j), h2.eventually_nhds]
    with x hx1 hx2 using ⟨hx1, κ, hκ, hx2⟩

/-- The first coordinate of the unit normal off the zeros of the combing. -/
theorem mul_unitNormal_lt_one (hσ : σ = 1 ∨ σ = -1) (hN : gradVec F h p ≠ 0)
    (hz : ¬IsCombingZero F h p) : σ * unitNormal F h p 0 < 1 := by
  have h1 := norm_sq_three (unitNormal F h p)
  rw [norm_unitNormal hN, one_pow] at h1
  by_contra! h2
  have h3 : unitNormal F h p 1 ^ 2 + unitNormal F h p 2 ^ 2 ≤ 0 := by
    rcases hσ with rfl | rfl <;> nlinarith
  have h4 : ∀ i, frameGradient F h p i = ‖gradVec F h p‖ * unitNormal F h p i := fun i => by
    rw [← gradVec_apply, ← norm_smul_unitNormal hN]
    simp [norm_smul, norm_unitNormal hN]
  have h5 : unitNormal F h p 1 = 0 := by
    nlinarith [sq_nonneg (unitNormal F h p 1), sq_nonneg (unitNormal F h p 2)]
  have h6 : unitNormal F h p 2 = 0 := by
    nlinarith [sq_nonneg (unitNormal F h p 1), sq_nonneg (unitNormal F h p 2)]
  exact hz ⟨by rw [h4, h5, mul_zero], by rw [h4, h6, mul_zero]⟩

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The unit normal depends continuously on the point. -/
theorem continuousAt_unitNormal (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hN : gradVec F h p ≠ 0) : ContinuousAt (unitNormal F h) p := by
  have h1 := (continuous_gradVec hF hh).continuousAt (x := p)
  exact (h1.norm.inv₀ (norm_ne_zero_iff.2 hN)).smul h1

/-- **The framing may be turned near the points of the surface** at which the combing does not
vanish. -/
theorem mem_turnRegion [T2Space M] (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hσ : σ = 1 ∨ σ = -1) (hχ : Continuous χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hp : h p = 0) (hN : gradVec F h p ≠ 0) (hz : ¬IsCombingZero F h p) (hγ : ∀ j, p ≠ γ j 1)
    (hball : p ∉ χ '' Metric.closedBall 0 1) :
    p ∈ turnRegion F h σ γ Θ := by
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun h0 => hN <| by
    ext i
    rw [gradVec_apply, frameGradient, h0]
    rfl
  obtain ⟨ψ, hψ, rfl⟩ := exists_isSurfaceChart o hh hp hreg
  set η := (1 - σ * unitNormal F h (ψ 0) 0) / 4 with hη
  have hη0 : 0 < η := by linarith [mul_unitNormal_lt_one hσ hN hz]
  refine ⟨hγ, σ * unitNormal F h (ψ 0) 0 + 3 * η, by linarith, ?_⟩
  filter_upwards [eventually_fanVelocity hF hh hσ hψ hχ hΘ rfl hγ hball hN hη0,
    Metric.continuousAt_iff'.1 (continuousAt_unitNormal hF hh hN) η hη0,
    (continuous_gradVec hF hh).continuousAt.eventually_ne hN] with x hx hxN hx0
  rw [dist_eq_norm] at hxN
  have hxu : ‖σ • unitNormal F h x‖ = 1 := by rw [norm_smul, hσ1, norm_unitNormal hx0, one_mul]
  have h1 : σ * unitNormal F h x 0 ≤ σ * unitNormal F h (ψ 0) 0 + η := by
    have h2 : |(σ • (unitNormal F h x - unitNormal F h (ψ 0))) 0| ≤ η := by
      refine (PiLp.norm_apply_le (σ • (unitNormal F h x - unitNormal F h (ψ 0))) 0).trans ?_
      rw [norm_smul, hσ1, one_mul]
      exact hxN.le
    have h3 := (abs_le.1 h2).2
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h3
    linarith
  have h2 : (σ • unitNormal F h x) 0 < 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    linarith
  refine ⟨⟨hx0, by linarith⟩, fun v hv hvx c hc => ?_⟩
  set w := rotor (phaseUnit c (σ • unitNormal F h x)) (EuclideanSpace.single 0 1) with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_rotor (normSq_phaseUnit hxu h2 c)]
    simp
  have h3 := inner_rotor_phaseUnit_le hxu h2 hc
  rw [← hw, inner_smul_left, PiLp.smul_apply, smul_eq_mul] at h3
  set f := fanVelocity F Θ v
  have h4 : σ * inner ℝ (‖f‖⁻¹ • f - unitNormal F h x) w ≤ 2 * η := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← Real.norm_eq_abs, hσ1, one_mul]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hw1, mul_one]
    have h5 := norm_sub_le_norm_sub_add_norm_sub (‖f‖⁻¹ • f) (unitNormal F h (ψ 0))
      (unitNormal F h x)
    rw [norm_sub_rev (unitNormal F h (ψ 0))] at h5
    linarith [hx v hv hvx]
  have h5 : σ * inner ℝ (‖f‖⁻¹ • f) w ≤ σ * unitNormal F h (ψ 0) 0 + 3 * η := by
    have h6 : σ * inner ℝ (‖f‖⁻¹ • f) w =
        σ * inner ℝ (unitNormal F h x) w + σ * inner ℝ (‖f‖⁻¹ • f - unitNormal F h x) w := by
      rw [inner_sub_left]
      ring
    have h7 : (starRingEnd ℝ) σ = σ := rfl
    rw [h7] at h3
    linarith
  rcases eq_or_ne f 0 with h0 | h0
  · simp [h0]
  · rw [real_inner_smul_left, mul_left_comm, inv_mul_le_iff₀ (norm_pos_iff.2 h0)] at h5
    linarith

/-- **The turned framing has the same fan.** -/
theorem isFan_phaseUnit [T2Space M] (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hσ : σ = 1 ∨ σ = -1) {H S : Set M} (hΘ : IsFan F H S γ σ e Θ) {c : M → ℂ} (hc : Continuous c)
    (hc1 : ∀ p, ‖c p‖ ≤ 1) (hturn : ∀ p, (∀ᶠ x in 𝓝 p, c x = 1) ∨ p ∈ turnRegion F h σ γ Θ) :
    Continuous (fun p => phaseUnit (c p) (σ • unitNormal F h p)) ∧
      (∀ p, Quaternion.normSq (phaseUnit (c p) (σ • unitNormal F h p)) = 1) ∧
      IsFan (frameMul F fun p => rotor (phaseUnit (c p) (σ • unitNormal F h p))) H S γ σ e Θ := by
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hu : ∀ {x}, gradVec F h x ≠ 0 → ‖σ • unitNormal F h x‖ = 1 := fun hx => by
    rw [norm_smul, hσ1, norm_unitNormal hx, one_mul]
  have hone : ∀ {x}, c x = 1 → phaseUnit (c x) (σ • unitNormal F h x) = 1 := fun hx => by
    rw [hx, phaseUnit_one]
  have hq : Continuous fun p => phaseUnit (c p) (σ • unitNormal F h p) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    rcases hturn p with h1 | ⟨-, κ, -, h1⟩
    · exact continuousAt_const.congr (h1.mono fun x hx => (hone hx).symm)
    · obtain ⟨⟨h2, h3⟩, -⟩ := h1.self_of_nhds
      exact continuousAt_phaseUnit hc.continuousAt
        ((continuousAt_unitNormal hF hh h2).const_smul σ) (hu h2) h3
  have hq1 : ∀ p, Quaternion.normSq (phaseUnit (c p) (σ • unitNormal F h p)) = 1 := fun p => by
    rcases hturn p with h1 | ⟨-, κ, -, h1⟩
    · rw [hone h1.self_of_nhds, map_one]
    · obtain ⟨⟨h2, h3⟩, -⟩ := h1.self_of_nhds
      exact normSq_phaseUnit (hu h2) h3 _
  refine ⟨hq, hq1, isFan_of_rotor hΘ (by rintro rfl; simp at hσ1) hq hq1 (fun p v => ?_)
    fun p _ => ?_⟩
  · refine frameMul_apply F _ (bijective_of_det_pos ?_) v
    rw [det_rotor, hq1, one_pow]
    exact one_pos
  · refine (hturn p).imp (fun h1 => h1.mono fun x hx => hone hx) ?_
    rintro ⟨h1, κ, hκ, h2⟩
    exact ⟨h1, .inr ⟨κ, hκ, h2.mono fun x hx v hv hvx => hx.2 v hv hvx _ (hc1 x)⟩⟩

end FurtherProofs.KuperbergFramed

end
