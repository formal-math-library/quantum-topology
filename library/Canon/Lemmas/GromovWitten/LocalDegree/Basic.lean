/-
Isolated zeros of degree one.
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Isolated zeros of degree one

A continuous map between complex vector spaces has at a point an isolated zero of degree one when
near it it deforms, without further zeros, into a complex linear isomorphism.

## Main definitions

* `GromovWitten.HasDegreeOneAt`.

## Main results

* `GromovWitten.HasDegreeOneAt.of_homotopy`, `GromovWitten.HasDegreeOneAt.of_segment`: deformations.
* `GromovWitten.hasDegreeOneAt_of_hasFDerivAt`: zeros with an invertible complex derivative.
-/

open Set Filter Topology Metric

noncomputable section

namespace GromovWitten

variable {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup W'] [NormedSpace ℂ W'] {F F' : V → W} {x : V}

/-- The map `F` has at `x` an isolated zero of degree one: on a closed ball round `x` it deforms,
with no other zero at any time, into a complex linear isomorphism. -/
def HasDegreeOneAt (F : V → W) (x : V) : Prop :=
  ∃ r > (0 : ℝ), ∃ (H : ℝ × V → W) (L : V ≃L[ℂ] W),
    ContinuousOn H (Icc 0 1 ×ˢ closedBall x r) ∧
    (∀ y ∈ closedBall x r, H (0, y) = F y ∧ H (1, y) = L (y - x)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall x r, H (t, y) = 0 → y = x

/-- The zero is isolated. -/
theorem HasDegreeOneAt.eventually_eq (h : HasDegreeOneAt F x) : ∀ᶠ y in 𝓝 x, F y = 0 → y = x := by
  obtain ⟨r, hr, H, L, -, hH, hz⟩ := h
  filter_upwards [closedBall_mem_nhds x hr] with y hy h0
  exact hz 0 (by simp) y hy ((hH y hy).1.trans h0)

/-- **Deformations keep the degree.** -/
theorem HasDegreeOneAt.of_homotopy (h : HasDegreeOneAt F' x) {H : ℝ × V → W}
    (hH : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt H (t, y) ∧ (H (t, y) = 0 → y = x))
    (h₀ : ∀ᶠ y in 𝓝 x, H (0, y) = F y) (h₁ : ∀ᶠ y in 𝓝 x, H (1, y) = F' y) :
    HasDegreeOneAt F x := by
  obtain ⟨r', hr', H', L, hc', he', hz'⟩ := h
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hH.and (h₀.and h₁))
  have hsub : closedBall x (min r r') ⊆ closedBall x r :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hsub' : closedBall x (min r r') ⊆ closedBall x r' :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨min r r', lt_min hr hr', fun q => if q.1 ≤ 1 / 2 then H (2 * q.1, q.2) else
    H' (2 * q.1 - 1, q.2), L, ?_, fun y hy => ?_, fun t ht y hy h => ?_⟩
  · rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm, union_prod]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_closedBall)
      (isClosed_Icc.prod isClosed_closedBall)
    · refine ContinuousOn.congr (f := fun q : ℝ × V => H (2 * q.1, q.2)) (fun q hq => ?_)
        fun q hq => if_pos hq.1.2
      exact (ContinuousAt.comp (g := H) (f := fun q : ℝ × V => (2 * q.1, q.2))
        ((hball (hsub hq.2)).1 _ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩).1
        (by fun_prop)).continuousWithinAt
    · refine ContinuousOn.congr (f := fun q : ℝ × V => H' (2 * q.1 - 1, q.2))
        (hc'.comp (by fun_prop) fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
          hsub' hq.2⟩) fun q hq => ?_
      by_cases h : q.1 ≤ 1 / 2
      · have h' : q.1 = 1 / 2 := le_antisymm h hq.1.1
        simp only [h']
        norm_num
        exact (hball (hsub hq.2)).2.2.trans (he' _ (hsub' hq.2)).1.symm
      · exact if_neg h
  · refine ⟨by simpa using (hball (hsub hy)).2.1, ?_⟩
    have h : ¬((1 : ℝ) ≤ 1 / 2) := by norm_num
    simpa only [if_neg h, show (2 : ℝ) * 1 - 1 = 1 by norm_num] using (he' y (hsub' hy)).2
  · dsimp only at h
    split_ifs at h with h'
    · exact ((hball (hsub hy)).1 _ ⟨by linarith [ht.1], by linarith⟩).2 h
    · exact hz' _ ⟨by linarith, by linarith [ht.2]⟩ y (hsub' hy) h

/-- **Deformations along segments keep the degree.** -/
theorem HasDegreeOneAt.of_segment (h : HasDegreeOneAt F' x) (hF : ∀ᶠ y in 𝓝 x, ContinuousAt F y)
    (hF' : ∀ᶠ y in 𝓝 x, ContinuousAt F' y)
    (hz : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t : ℂ) • F y + (t : ℂ) • F' y = 0 → y = x) :
    HasDegreeOneAt F x := by
  refine h.of_homotopy (H := fun q => (1 - q.1 : ℂ) • F q.2 + (q.1 : ℂ) • F' q.2) ?_ (by simp)
    (by simp)
  filter_upwards [hF, hF', hz] with y h₁ h₂ h₃ t ht
  refine ⟨?_, h₃ t ht⟩
  have h₁' : ContinuousAt (fun q : ℝ × V => F q.2) (t, y) := h₁.comp continuousAt_snd
  have h₂' : ContinuousAt (fun q : ℝ × V => F' q.2) (t, y) := h₂.comp continuousAt_snd
  exact (ContinuousAt.smul (by fun_prop) h₁').add (ContinuousAt.smul (by fun_prop) h₂')

/-- A linear isomorphism of the values does not matter. -/
theorem HasDegreeOneAt.of_comp (M : W ≃L[ℂ] W') (h : HasDegreeOneAt (fun y => M (F y)) x) :
    HasDegreeOneAt F x := by
  obtain ⟨r, hr, H, L, hc, he, hz⟩ := h
  refine ⟨r, hr, fun q => M.symm (H q), L.trans M.symm, M.symm.continuous.comp_continuousOn hc,
    fun y hy => ?_, fun t ht y hy h => hz t ht y hy (M.symm.map_eq_zero_iff.1 h)⟩
  simp [(he y hy).1, (he y hy).2]

/-- Near a zero with invertible derivative the segments to the derivative have no other zero. -/
theorem eventually_segment_ne_zero {L : V ≃L[ℂ] W} (hL : HasFDerivAt F (L : V →L[ℂ] W) x)
    (h₀ : F x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t : ℂ) • F y + (t : ℂ) • L (y - x) = 0 → y = x := by
  set N := ‖(L.symm : W →L[ℂ] V)‖
  have hN : 0 < N + 1 := by positivity
  filter_upwards [hL.isLittleO.def (show 0 < 1 / (N + 1) by positivity)] with y hy t ht h
  by_contra hne
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [h₀, sub_zero] at hy
  have h₁ : L (y - x) = -((1 - t : ℂ) • (F y - L (y - x))) := by
    rw [smul_sub, neg_sub, eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
    module
  have h₂ : ‖L (y - x)‖ ≤ 1 / (N + 1) * ‖y - x‖ := by
    rw [h₁, norm_neg, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hy
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have h₃ : ‖y - x‖ ≤ N * ‖L (y - x)‖ := by
    simpa using (L.symm : W →L[ℂ] V).le_opNorm (L (y - x))
  have h₄ : N * (1 / (N + 1)) < 1 := by
    rw [mul_one_div, div_lt_one hN]
    linarith
  have h₅ : ‖y - x‖ ≤ N * (1 / (N + 1)) * ‖y - x‖ := by
    rw [mul_assoc]
    exact h₃.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  nlinarith

/-- A linear isomorphism has degree one. -/
theorem hasDegreeOneAt_linear (L : V ≃L[ℂ] W) (x : V) : HasDegreeOneAt (fun y => L (y - x)) x :=
  ⟨1, one_pos, fun q => L (q.2 - x), L, (by fun_prop), fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ h => sub_eq_zero.1 (L.map_eq_zero_iff.1 h)⟩

/-- **A zero with invertible complex derivative has degree one.** -/
theorem hasDegreeOneAt_of_hasFDerivAt {L : V ≃L[ℂ] W} (hL : HasFDerivAt F (L : V →L[ℂ] W) x)
    (h₀ : F x = 0) (hF : ∀ᶠ y in 𝓝 x, ContinuousAt F y) : HasDegreeOneAt F x :=
  (hasDegreeOneAt_linear L x).of_segment hF (Eventually.of_forall fun _ => by fun_prop)
    (eventually_segment_ne_zero hL h₀)

end GromovWitten
