/-
The zeros of a complex function after half twists.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box

/-!
# The zeros after half twists

Half twists in a twist box replace the two strands `ζ = 1` and `ζ = -1` of zeros by the two curves
`ζ ^ 2 = exp (i a t)`.  After an even number of half twists the zeros are a continuous image of the
old ones, so each component of the old zeros gives a connected set.

## Main results

* `HalfTwist.IsTwist.twistModel_eq_zero_iff`: the zeros in the box.
* `HalfTwist.IsTwistBox.exists_image_eq_zeros`: the zeros after an even number of half twists.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

namespace IsTwist

variable {m : ℕ} {ε : ℝ} {χ a : ℝ → ℝ} (h : IsTwist m ε χ a)

include h

/-- Near the strands the function is `exp (i t) (ζ ^ 2 - exp (i a t))`. -/
theorem twistModel_eq {p : ℝ × ℂ} (hp : ‖p.2 ^ 2 - 1‖ ≤ 5) :
    twistModel χ a p =
      Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - Complex.exp (a p.1 * Complex.I)) := by
  rw [twistModel, h.cutoff_eq_one _ hp]
  push_cast
  ring

/-- The zeros after the half twists. -/
theorem twistModel_eq_zero_iff (p : ℝ × ℂ) :
    twistModel χ a p = 0 ↔ p.2 ^ 2 = Complex.exp (a p.1 * Complex.I) := by
  have h1 : ‖1 - Complex.exp (a p.1 * Complex.I)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have h2 : 0 ≤ χ ‖p.2 ^ 2 - 1‖ := by
    rw [← h.cutoff_eq_zero _ (le_max_right ‖p.2 ^ 2 - 1‖ 14)]
    exact h.antitone_cutoff (le_max_left _ _)
  have h3 : χ ‖p.2 ^ 2 - 1‖ ≤ 1 := by
    rw [← h.cutoff_eq_one _ (min_le_right ‖p.2 ^ 2 - 1‖ 5)]
    exact h.antitone_cutoff (min_le_left _ _)
  have key : ‖p.2 ^ 2 - 1‖ ≤ 5 → (twistModel χ a p = 0 ↔
      p.2 ^ 2 = Complex.exp (a p.1 * Complex.I)) := fun hp => by
    rw [h.twistModel_eq hp, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), sub_eq_zero]
  refine ⟨fun h0 => (key ?_).1 h0, fun h0 => (key ?_).2 h0⟩
  · have h4 : p.2 ^ 2 - 1 = -(χ ‖p.2 ^ 2 - 1‖ * (1 - Complex.exp (a p.1 * Complex.I))) := by
      rw [twistModel, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)] at h0
      linear_combination h0
    rw [h4, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
    nlinarith [norm_nonneg (1 - Complex.exp (a p.1 * Complex.I))]
  · rw [h0, norm_sub_rev]
    linarith

end IsTwist

/-- The plane at time `t` turned by half the angle. -/
def strandTurn (a : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, p.2 * Complex.exp ((a p.1 / 2 : ℝ) * Complex.I))

/-- The turned plane lies in the box. -/
theorem strandTurn_mem_box (a : ℝ → ℝ) {ε : ℝ} {p : ℝ × ℂ} (hp : p ∈ box ε) :
    strandTurn a p ∈ box ε := by
  refine ⟨hp.1, mem_ball_zero_iff.2 ?_⟩
  rw [strandTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mem_ball_zero_iff.1 hp.2

/-- Half the angle turns the strands. -/
theorem exp_half_sq (x : ℝ) : Complex.exp ((x / 2 : ℝ) * Complex.I) ^ 2 =
    Complex.exp (x * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε : ℝ} {χ a : ℝ → ℝ}

/-- The old zeros in the box. -/
theorem IsTwistBox.apply_eq_zero_iff (hΦ : IsTwistBox o s Φ ε) {p : ℝ × ℂ} (hp : p ∈ box ε) :
    s (Φ p) = 0 ↔ p.2 = 1 ∨ p.2 = -1 := by
  rw [hΦ.apply_eq p hp, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), sub_eq_zero,
    sq_eq_one_iff]

/-- **The zeros after an even number of half twists** are a continuous image of the old zeros. -/
theorem IsTwistBox.exists_image_eq_zeros [T2Space M] (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist m ε χ a) (hm : Even m) : ∃ g : M → M, ContinuousOn g {x | s x = 0} ∧
      {x | twist χ a s Φ ε x = 0} = g '' {x | s x = 0} := by
  classical
  let g : M → M := fun x =>
    if x ∈ Φ '' box ε then Φ (strandTurn a (invFunOn Φ (box ε) x)) else x
  have hg : ∀ p ∈ box ε, g (Φ p) = Φ (strandTurn a p) := fun p hp => by
    simp only [g]
    rw [if_pos (mem_image_of_mem Φ hp), hΦ.injOn.leftInvOn_invFunOn hp]
  have hg' : ∀ x ∉ Φ '' box ε, g x = x := fun x hx => if_neg hx
  -- off the compact part the zeros do not move
  have hid : ∀ y, s y = 0 → y ∉ Φ '' twistCore ε → g y = y := fun y hy hyc => by
    by_cases hyb : y ∈ Φ '' box ε
    · obtain ⟨p, hp, rfl⟩ := hyb
      have h1 : p.2 ^ 2 = 1 := sq_eq_one_iff.2 ((hΦ.apply_eq_zero_iff hp).1 hy)
      have h2 : Complex.exp ((a p.1 / 2 : ℝ) * Complex.I) = 1 := by
        rcases le_or_gt p.1 (-(ε / 2)) with h3 | h3
        · simp [h.angle_eq_zero _ h3]
        · rcases le_or_gt (ε / 2) p.1 with h4 | h4
          · obtain ⟨k, rfl⟩ := hm
            rw [h.angle_eq _ h4, Complex.exp_eq_one_iff]
            exact ⟨k, by push_cast; ring⟩
          · exact absurd (mem_image_of_mem Φ (show p ∈ twistCore ε from
              ⟨⟨h3.le, h4.le⟩, by simp [h1]⟩)) hyc
      rw [hg p hp, strandTurn, h2, mul_one]
    · exact hg' y hyb
  refine ⟨g, fun x hx => ?_, Subset.antisymm (fun x hx => ?_) ?_⟩
  · by_cases hxc : x ∈ Φ '' twistCore ε
    · obtain ⟨p, hp, rfl⟩ := hxc
      have hp' := twistCore_subset_box hΦ.pos hp
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, ← (hΦ.isLocalDiffeomorphAt p hp').map_nhds_eq', tendsto_map'_iff, hg p hp']
      have h1 : ContinuousAt (fun q => Φ (strandTurn a q)) p :=
        (hΦ.isLocalDiffeomorphAt _ (strandTurn_mem_box a hp')).contMDiffAt.continuousAt.comp
          (f := strandTurn a) (continuousAt_fst.prodMk (continuousAt_snd.mul
            (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
              ((h.contDiff_angle.continuous.continuousAt.comp continuousAt_fst).div_const 2)).mul
                continuousAt_const))))
      refine h1.tendsto.congr' ?_
      filter_upwards [(isOpen_box ε).mem_nhds hp'] with q hq
      exact (hg q hq).symm
    · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hid x hx hxc)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hΦ.isClosed_image_twistCore.isOpen_compl.mem_nhds hxc)] with y hy hyc
      exact hid y hy hyc
  · by_cases hxb : x ∈ Φ '' box ε
    · obtain ⟨p, hp, rfl⟩ := hxb
      have h1 : p.2 ^ 2 = Complex.exp (a p.1 * Complex.I) :=
        (h.twistModel_eq_zero_iff p).1 ((hΦ.twist_apply χ a hp).symm.trans hx)
      have h2 := exp_half_sq (a p.1)
      have h3 := Complex.exp_ne_zero ((a p.1 / 2 : ℝ) * Complex.I)
      have h4 : p.2 / Complex.exp ((a p.1 / 2 : ℝ) * Complex.I) = 1 ∨
          p.2 / Complex.exp ((a p.1 / 2 : ℝ) * Complex.I) = -1 := by
        rw [← sq_eq_one_iff, div_pow, h2, h1, div_self (Complex.exp_ne_zero _)]
      have h5 : ((p.1, p.2 / Complex.exp ((a p.1 / 2 : ℝ) * Complex.I)) : ℝ × ℂ) ∈ box ε :=
        ⟨hp.1, mem_ball_zero_iff.2 (by rcases h4 with h4 | h4 <;> rw [h4] <;> norm_num)⟩
      refine ⟨Φ _, (hΦ.apply_eq_zero_iff h5).2 h4, ?_⟩
      rw [hg _ h5, strandTurn, div_mul_cancel₀ _ h3]
    · have h1 : twist χ a s Φ ε x = s x := hΦ.twist_of_notMem h fun hc =>
        hxb (image_mono (twistCore_subset_box hΦ.pos) hc)
      exact ⟨x, h1.symm.trans hx, hg' x hxb⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxb : x ∈ Φ '' box ε
    · obtain ⟨p, hp, rfl⟩ := hxb
      have h1 : p.2 ^ 2 = 1 := sq_eq_one_iff.2 ((hΦ.apply_eq_zero_iff hp).1 hx)
      show twist χ a s Φ ε (g (Φ p)) = 0
      rw [hg p hp, hΦ.twist_apply χ a (strandTurn_mem_box a hp), h.twistModel_eq_zero_iff,
        strandTurn, mul_pow, h1, one_mul, exp_half_sq]
    · show twist χ a s Φ ε (g x) = 0
      rw [hg' x hxb, hΦ.twist_of_notMem h fun hc =>
        hxb (image_mono (twistCore_subset_box hΦ.pos) hc)]
      exact hx

end FurtherProofs.ContactClass.HalfTwist
