/-
Waves over the cores of the tunnels for the steps between twisted curves.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies

/-!
# The waves of the steps

Over the cores of the tunnels the step `p` has the wave of `(1 / 4 - p τ, p τ ρ)`, the step `0`
the usual translate.  For all but countably many `ρ` any two consecutive waves and the axis cross
in three different pairs of opposite angles off the lower circles.

## Main definitions

* `KnotFloer.SurgeryFormula.IsStepWaves`: two waves in this position.

## Main results

* `KnotFloer.SurgeryFormula.exists_stepWaves`: the waves.
-/

open scoped Real
open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (wave exists_phase)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- *A pair of waves in general position*: small and independent, with their zeros and common
values off the lower circles of the tunnels. -/
structure IsStepWaves (F : WindingFrame S (t + 1)) (v' v : ℝ × ℝ) : Prop where
  small' : |v'.1| + |v'.2| ≤ 1 / 4
  small : |v.1| + |v.2| ≤ 1 / 4
  det_ne : v'.1 * v.2 - v'.2 * v.1 ≠ 0
  zero_off' : ∀ j i s, j ≠ F.μ → wave v' s = 0 → s ∉ F.level j i
  zero_off : ∀ j i s, j ≠ F.μ → wave v s = 0 → s ∉ F.level j i
  meet_off : ∀ j i s, j ≠ F.μ → wave v' s = wave v s → s ∉ F.level j i

namespace IsStepWaves

variable {v' v : ℝ × ℝ} (h : IsStepWaves F v' v)

include h

/-- The two waves differ. -/
theorem ne : v' ≠ v := fun e => h.det_ne (by rw [e]; ring)

/-- Neither is the axis. -/
theorem ne_zero : v' ≠ 0 ∧ v ≠ 0 :=
  ⟨fun e => h.det_ne (by simp [e]), fun e => h.det_ne (by simp [e])⟩

/-- They have no common zero. -/
theorem wave_ne_zero {s : ℝ} (hs : wave v' s = 0) : wave v s ≠ 0 := fun hs' =>
  h.det_ne (Isotopy.det_eq_zero_of_wave_eq_zero hs hs')

end IsStepWaves

/-- The zeros of a wave that is not the axis are countable. -/
theorem countable_wave_eq_zero {v : ℝ × ℝ} (hv : v ≠ 0) : {s | wave v s = 0}.Countable := by
  obtain ⟨φ, hφ⟩ := exists_phase hv
  exact (countable_range fun k : ℤ => φ + k * π).mono fun s hs =>
    ((hφ s).1 hs).imp fun _ hk => hk.symm

/-- The wave of the step `p`. -/
private def stepWave (τ ρ : ℝ) (p : ℕ) : ℝ × ℝ :=
  (1 / 4 - p * τ, p * τ * ρ)

/-- **The waves of the steps**: the usual translate and, for `P` steps, consecutive pairs in
general position, each also in general position with the usual translate. -/
theorem exists_stepWaves (F : WindingFrame S (t + 1)) (P : ℕ) :
    ∃ v : ℕ → ℝ × ℝ, v 0 = (1 / 4, 0) ∧ (∀ p < P, IsStepWaves F (v (p + 1)) (v p)) ∧
      ∀ p, 0 < p → p ≤ P → IsStepWaves F (1 / 4, 0) (v p) := by
  classical
  set τ : ℝ := 1 / (4 * (P + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτP : ∀ p : ℕ, p ≤ P → (p : ℝ) * τ < 1 / 4 := fun p hp => by
    have : (p : ℝ) ≤ P := by exact_mod_cast hp
    rw [hτ, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- the bad parameters
  set bad : Set ℝ := ⋃ (j) (i), ⋃ s ∈ F.level j i, ⋃ p : ℕ,
    {ρ | j ≠ F.μ ∧ (wave (stepWave τ ρ p) s = 0 ∧ p ≤ P ∨
      wave (stepWave τ ρ (p + 1)) s = wave (stepWave τ ρ p) s)}
  have hbad : bad.Countable := by
    refine countable_iUnion fun j => countable_iUnion fun i => ?_
    refine (countable_level F j i).biUnion fun s hs => countable_iUnion fun p => ?_
    refine (countable_insert.2 (countable_singleton (Real.tan s)) :
      ({-((1 / 4 - p * τ) * Real.sin s) / (p * τ * Real.cos s), Real.tan s} : Set ℝ).Countable).mono
        ?_
    rintro ρ ⟨hj, ⟨h, hp⟩ | h⟩ <;> simp only [wave, stepWave] at h
    · refine Or.inl ?_
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · exfalso
        simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero] at h
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1
          ((mul_eq_zero.1 h).resolve_left (by norm_num))
        exact F.zero_notMem j i k hj (hk ▸ hs)
      have hpτ : (0 : ℝ) < p * τ := mul_pos (by exact_mod_cast hp0) hτ0
      have hc : Real.cos s ≠ 0 := fun hc => by
        rw [hc, mul_zero, add_zero] at h
        have hsin : Real.sin s = 0 := (mul_eq_zero.1 h).resolve_left (by linarith [hτP p hp])
        have := Real.sin_sq_add_cos_sq s
        rw [hsin, hc] at this
        norm_num at this
      rw [eq_div_iff (mul_ne_zero hpτ.ne' hc)]
      linarith
    · refine Or.inr ?_
      push_cast at h
      have h' : Real.sin s = ρ * Real.cos s := mul_left_cancel₀ hτ0.ne' (by linarith)
      have hc : Real.cos s ≠ 0 := fun hc => by
        rw [hc, mul_zero] at h'
        have := Real.sin_sq_add_cos_sq s
        rw [h', hc] at this
        norm_num at this
      rw [mem_singleton_iff, Real.tan_eq_sin_div_cos, eq_div_iff hc, h']
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ⟩ := (hbad.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.2 (zero_lt_one (α := ℝ)))
  simp only [bad, mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq, not_and, not_or] at hρ
  have hsmall : ∀ p ≤ P, |(stepWave τ ρ p).1| + |(stepWave τ ρ p).2| ≤ 1 / 4 := fun p hp => by
    have h0 : 0 ≤ (p : ℝ) * τ := by positivity
    have := mul_le_mul_of_nonneg_left hρ1.le h0
    simp only [stepWave]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 - p * τ by linarith [hτP p hp]),
      abs_of_nonneg (mul_nonneg h0 hρ0.le)]
    linarith
  refine ⟨stepWave τ ρ, by simp [stepWave], fun p hp =>
    ⟨hsmall _ hp, hsmall _ hp.le, ?_, fun j i s hj hs hm => ?_, fun j i s hj hs hm => ?_,
      fun j i s hj hs hm => (hρ j i s hm p hj).2 hs⟩, fun p hp0 hp => ?_⟩
  · simp only [stepWave]
    push_cast
    nlinarith [mul_pos hτ0 hρ0]
  · exact (hρ j i s hm (p + 1) hj).1 hs hp
  · exact (hρ j i s hm p hj).1 hs hp.le
  -- against the usual translate
  have hpτ : (0 : ℝ) < p * τ := mul_pos (by exact_mod_cast hp0) hτ0
  refine ⟨by norm_num, hsmall _ hp, ?_, fun j i s hj hs hm => ?_,
    fun j i s hj hs hm => (hρ j i s hm p hj).1 hs hp, fun j i s hj hs hm => ?_⟩
  · simp only [stepWave]
    nlinarith [mul_pos hpτ hρ0]
  · refine (hρ j i s hm 0 hj).1 ?_ (Nat.zero_le _)
    simpa [stepWave] using hs
  · refine (hρ j i s hm 0 hj).2 ?_
    simp only [wave, stepWave] at hs ⊢
    push_cast
    have h' : Real.sin s = ρ * Real.cos s := mul_left_cancel₀ hpτ.ne' (by linarith)
    rw [h']
    ring

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
