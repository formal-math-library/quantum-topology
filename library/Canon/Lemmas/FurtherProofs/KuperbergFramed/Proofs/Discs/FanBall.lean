/-
The part of a fan which is off the discs and the ball in which it starts.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CompactChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedCode
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The ball of a fan

A fan spreads an open half space over a handlebody without discs. The far part of the half space
goes to a ball in a chart around the point from which the fan starts. The other part is an open half
ball, so it is a copy of Euclidean space.

## Main results

* `exists_halfBall`: Euclidean space is an open half ball.
* `exists_fanBall`: Euclidean space is the side of the surface without the discs and the ball in
  which the fan starts.
-/

open Set Metric Function Filter
open Kuperberg.IsPresentedFraming (fanInversion)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- **Euclidean space is an open half ball.** -/
theorem exists_halfBall {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ρ ∧
      Injective ρ ∧ range ρ = {v | 0 < σ * v 2 ∧ ‖v‖ < 2} := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    v + (σ * Real.exp (v 2) - v 2) • EuclideanSpace.single 2 1
  have hP2 : ∀ v, P v 2 = σ * Real.exp (v 2) := fun v => by simp [P]
  have hPi : ∀ v, ∀ i ≠ 2, P v i = v i := fun v i hi => by simp [P, hi]
  have hp2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hPc : ContDiff ℝ ∞ P := contDiff_id.add
    (((contDiff_const.mul hp2.exp).sub hp2).smul contDiff_const)
  have hPd : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P v := fun v => by
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
      (EuclideanSpace.proj (𝕜 := ℝ) 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have h2 := (hasFDerivAt_id v).add (((h1.exp.const_mul σ).sub h1).smul_const
      (EuclideanSpace.single 2 (1 : ℝ)))
    refine isLocalDiffeomorphAt_of_injective_fderiv Filter.univ_mem hPc.contDiffOn ?_
    rw [show fderiv ℝ P v = _ from h2.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h3 : ∀ i, u i + (σ * (Real.exp (v 2) * u 2) - u 2) *
        (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) i = 0 := fun i => by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) hu
    have h4 : u 2 = 0 := by
      have := h3 2
      simp [hσ0] at this
      exact this
    ext i
    simpa [h4] using h3 i
  have hPinj : Injective P := fun v w hvw => by
    have h1 : ∀ i, P v i = P w i := fun i => by rw [hvw]
    ext i
    by_cases hi : i = 2
    · subst hi
      have := h1 2
      rw [hP2, hP2] at this
      exact Real.exp_injective (mul_left_cancel₀ hσ0 this)
    · rw [← hPi v i hi, h1, hPi w i hi]
  let Q : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univBall 0 2
  have hQs : ∀ v, v ∈ Q.source := fun v => by simp [Q]
  have hQt : Q.target = ball 0 2 := OpenPartialHomeomorph.univBall_target 0 two_pos
  have hQ2 : ∀ v, 0 < σ * Q v 2 ↔ 0 < σ * v 2 := fun v => by
    have : Q v = (2 * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹) • v := by
      simp [Q, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.unitBallBall,
        OpenPartialHomeomorph.univUnitBall, smul_smul]
    rw [this, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos_iff_of_pos_left (by positivity)
  refine ⟨Q ∘ P, fun v => (hPd v).comp _ _ (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn Q
    OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      (hQt ▸ OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn) (hQs _)),
    fun v w hvw => hPinj (Q.injOn (hQs _) (hQs _) hvw), Subset.antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(hQ2 _).2 ?_, mem_ball_zero_iff.1 (hQt ▸ Q.map_source (hQs _))⟩
    rw [hP2, ← mul_assoc, hσσ, one_mul]
    exact Real.exp_pos _
  · have h1 : v ∈ Q.target := hQt ▸ mem_ball_zero_iff.2 hv.2
    have h2 : 0 < σ * Q.symm v 2 := (hQ2 _).1 (by rw [Q.right_inv h1]; exact hv.1)
    refine ⟨Q.symm v + (Real.log (σ * Q.symm v 2) - Q.symm v 2) • EuclideanSpace.single 2 1, ?_⟩
    rw [comp_apply, show P _ = Q.symm v from ?_, Q.right_inv h1]
    ext i
    by_cases hi : i = 2
    · subst hi
      rw [hP2]
      simp [Real.exp_log h2, ← mul_assoc, hσσ]
    · rw [hPi _ i hi]
      simp [hi]

/-- The last coordinate of the inverted point. -/
theorem fanInversion_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    fanInversion v 2 = (‖v‖ ^ 2)⁻¹ * v 2 := by simp [fanInversion]

section StartBall

variable {M : Type*} {h : M → ℝ} {σ : ℝ} {χ Θ : EuclideanSpace ℝ (Fin 3) → M}

/-- A surface chart shows the sides of the surface. -/
theorem mul_pos_iff_of_sign_eq (hσ : σ = 1 ∨ σ = -1)
    (hχ : ∀ v, SignType.sign (h (χ v)) = SignType.sign (v 2)) (v : EuclideanSpace ℝ (Fin 3)) :
    0 < σ * h (χ v) ↔ 0 < σ * v 2 := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul, ← sign_eq_one_iff, hχ, sign_eq_one_iff]
  · rw [neg_one_mul, neg_one_mul, neg_pos, neg_pos, ← sign_eq_neg_one_iff, hχ,
      sign_eq_neg_one_iff]

/-- The ball in which a fan starts is filled by the far part of the half space. -/
theorem exists_apply_eq_of_mem_startBall (hσ : σ = 1 ∨ σ = -1)
    (hχ : ∀ v, SignType.sign (h (χ v)) = SignType.sign (v 2))
    (hΘχ : ∀ v, 0 ≤ σ * v 2 → 2 ≤ ‖v‖ → Θ v = χ (!₂[0, σ / 2, 0] + fanInversion v))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ startBall σ) (hpos : 0 < σ * h (χ w)) :
    ∃ v, 0 < σ * v 2 ∧ 2 ≤ ‖v‖ ∧ Θ v = χ w := by
  have hw2 : 0 < σ * w 2 := (mul_pos_iff_of_sign_eq hσ hχ w).1 hpos
  have hu2 : (w - !₂[0, σ / 2, 0]) 2 = w 2 := by simp
  have hu : w - !₂[0, σ / 2, 0] ≠ 0 := fun h0 => by
    rw [← hu2, h0] at hw2
    simp at hw2
  obtain ⟨h3, h4⟩ := fanInversion_fanInversion hu
  have h5 : 2 ≤ ‖fanInversion (w - !₂[0, σ / 2, 0])‖ := by
    rw [h3, le_inv_comm₀ two_pos (norm_pos_iff.2 hu), ← one_div]
    exact mem_closedBall_iff_norm.1 hw
  have h6 : 0 < σ * fanInversion (w - !₂[0, σ / 2, 0]) 2 := by
    rw [fanInversion_apply_two, mul_left_comm, hu2]
    have := norm_pos_iff.2 hu
    positivity
  refine ⟨_, h6, h5, ?_⟩
  rw [hΘχ _ h6.le h5, h4, add_sub_cancel]

end StartBall

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {σ : ℝ} {χ Θ : EuclideanSpace ℝ (Fin 3) → M} {D : Set M}

/-- **The ball of a fan**: Euclidean space is the side of the surface without the discs and the ball
in which the fan starts. -/
theorem exists_fanBall (hσ : σ = 1 ∨ σ = -1)
    (hχ : ∀ v, SignType.sign (h (χ v)) = SignType.sign (v 2))
    (hΘ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Θ {v | 0 < σ * v 2}) (hΘi : InjOn Θ {v | 0 < σ * v 2})
    (hΘd : ∀ v, 0 < σ * v 2 → Bijective (mfderiv (𝓡 3) (𝓡 3) Θ v))
    (hΘD : Θ '' {v | 0 < σ * v 2} = ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ D)
    (hΘχ : ∀ v, 0 ≤ σ * v 2 → 2 ≤ ‖v‖ → Θ v = χ (!₂[0, σ / 2, 0] + fanInversion v)) :
    ∃ θ : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ θ ∧ Injective θ ∧
      range θ = (({p | σ * h p ≤ 0} ∪ χ '' startBall σ) ∪ D)ᶜ := by
  obtain ⟨ρ, hρ, hρi, hρr⟩ := exists_halfBall hσ
  have hH : ∀ v, 0 < σ * ρ v 2 ∧ ‖ρ v‖ < 2 := fun v => hρr.subset (mem_range_self v)
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < σ * v 2} :=
    isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)
  have himage : ∀ {v}, 0 < σ * v 2 → 0 < σ * h (Θ v) ∧ Θ v ∉ D := fun {v} hv => by
    obtain ⟨⟨-, h1⟩, h2⟩ := hΘD.subset (mem_image_of_mem Θ hv)
    exact ⟨not_le.1 h1, h2⟩
  refine ⟨Θ ∘ ρ, fun v => (hρ v).comp _ _ (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) BoundarylessManifold.isInteriorPoint (eventually_of_mem (hopen.mem_nhds (hH v).1)
      fun w hw => hΘ.contMDiffAt (hopen.mem_nhds hw)) (hΘd _ (hH v).1)),
    fun v w hvw => hρi (hΘi (hH v).1 (hH w).1 hvw), Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨v, rfl⟩ ((h1 | ⟨w, hw, hwv⟩) | h1)
    · exact (himage (hH v).1).1.not_ge h1
    · obtain ⟨u, hu, hu2, huw⟩ := exists_apply_eq_of_mem_startBall hσ hχ hΘχ hw
        (hwv ▸ (himage (hH v).1).1)
      exact (hH v).2.not_ge (hΘi hu (hH v).1 (huw.trans hwv) ▸ hu2)
    · exact (himage (hH v).1).2 h1
  · simp only [mem_compl_iff, mem_union, not_or] at hx
    have hx1 : 0 < σ * h x := not_le.1 hx.1.1
    obtain ⟨v, hv, rfl⟩ := hΘD.superset ⟨⟨hx1.le, hx.1.1⟩, hx.2⟩
    obtain ⟨w, rfl⟩ := hρr.superset ⟨hv, not_le.1 fun h2 => hx.1.2
      ⟨_, add_fanInversion_mem_startBall h2, (hΘχ v (le_of_lt hv) h2).symm⟩⟩
    exact ⟨w, rfl⟩

end FurtherProofs.KuperbergFramed
