/-
Two steps whose paired strands pass each other only slightly on one side.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepBandPlaces
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepFamilies
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepSymm
import Canon.Lemmas.FloerAnalysis.Diagram.ReparamFamilies

/-!
# The slight side of two steps

Pair the strand `k` of the second curve of two steps with the strand `k + d` of the first.  On one
side, given by a sign, let the strand of the second curve never be further than `δ` from its
partner, let the next strand on that side be beyond the partner, and let it be on the other side
where the first zone begins.  Then the two strands of the residue of the pair bound a thin lens on
that side, and this does not depend on which of the two curves comes first.

## Main definitions

* `KnotFloer.SurgeryFormula.IsStepSide`: the side.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSide.symm`: it is kept when the two curves are interchanged.
* `KnotFloer.SurgeryFormula.IsStepSide.exists_window`: the heights of the lens.
* `KnotFloer.SurgeryFormula.IsBandWidth.side_angle`: its width in angles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Diag

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- The next index on the side of `r`. -/
def turnStep (r : Bool) : ℤ :=
  cond r (-1) 1

/-- The next index is one further on the side of the sign. -/
theorem cast_turnStep (r : Bool) : (turnStep r : ℝ) = turnSign r := by
  cases r <;> simp [turnStep, turnSign]

/-- The other side. -/
theorem turnStep_not (r : Bool) : turnStep (!r) = -turnStep r := by
  cases r <;> simp [turnStep]

/-- The other sign. -/
theorem turnSign_not (r : Bool) : turnSign (!r) = -turnSign r := by
  cases r <;> simp [turnSign]

/-- *A slight side*: on the side of `r` the strand `k` of `L` is at most `δ` from the strand
`k + d` of `L'` and the next one is beyond it; at `l₁` the strand `r₀` is on the other side. -/
structure IsStepSide (L' L : ℤ → ℝ → ℝ) (d r₀ : ℤ) (l₁ δ : ℝ) (r : Bool) : Prop where
  side : ∀ k θ, turnSign r * (L k θ - L' (k + d) θ) ≤ δ
  next : ∀ k θ, 0 < turnSign r * (L (k + turnStep r) θ - L' (k + d) θ)
  start : turnSign r * (L r₀ l₁ - L' (r₀ + d) l₁) < 0

namespace IsStepSide

variable {L' L : ℤ → ℝ → ℝ} {d r₀ : ℤ} {l₁ δ : ℝ} {r : Bool}
  (H : IsStepSide L' L d r₀ l₁ δ r)

include H

/-- The side of the curves in the other order is the other one. -/
theorem symm : IsStepSide L L' (-d) (r₀ + d) l₁ δ (!r) where
  side k θ := by
    have h := H.side (k + -d) θ
    rw [neg_add_cancel_right] at h
    rw [turnSign_not]
    linarith
  next k θ := by
    have h := H.next (k + -d - turnStep r) θ
    rw [sub_add_cancel, show k + -d - turnStep r + d = k + turnStep (!r) by
      rw [turnStep_not]; ring] at h
    rw [turnSign_not]
    linarith
  start := by
    rw [add_neg_cancel_right, turnSign_not]
    linarith [H.start]

/-- A larger bound does as well. -/
theorem mono {δ' : ℝ} (h : δ ≤ δ') : IsStepSide L' L d r₀ l₁ δ' r :=
  ⟨fun k θ => (H.side k θ).trans h, H.next, H.start⟩

/-- **The heights of the lens**: between two crossings the strands are on the side of `r`, just
outside on the other, and all along no further apart than `δ`. -/
theorem exists_window {q : ℕ} {h₁ l₂ h₂ : ℝ} (hp : IsStepPair q d r₀ L' L l₁ h₁ l₂ h₂)
    (hzone : ∀ θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂, θ ≠ 0 ∧ |θ| < 3 / 4) (hle : h₁ ≤ l₂)
    (hL' : Differentiable ℝ (L' (r₀ + d))) (hL : Differentiable ℝ (L r₀)) (hδ : 0 < δ) :
    ∃ θlo θ₁ θ₂ θhi, θ₁ ∈ Ioo l₁ h₁ ∧ θ₂ ∈ Ioo l₂ h₂ ∧
      (-(3 / 4) < θlo ∧ θlo < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < θhi ∧ θhi < 3 / 4) ∧
      (∀ θ ∈ Icc θlo θhi, |L r₀ θ - L' (r₀ + d) θ| ≤ δ) ∧
      (∀ θ ∈ ({θ₁, θ₂} : Set ℝ), L r₀ θ = L' (r₀ + d) θ) ∧
      (∀ θ ∈ Ioo θ₁ θ₂, 0 < turnSign r * (L r₀ θ - L' (r₀ + d) θ)) ∧
      ∀ θ ∈ Ioo θlo θ₁ ∪ Ioo θ₂ θhi, turnSign r * (L r₀ θ - L' (r₀ + d) θ) < 0 := by
  obtain ⟨θ₁, ⟨hm₁, he₁⟩, hu₁⟩ := hp.existsUnique_first r₀ (by simp)
  obtain ⟨θ₂, ⟨hm₂, he₂⟩, hu₂⟩ := hp.existsUnique_second r₀ (by simp)
  set f : ℝ → ℝ := fun θ => turnSign r * (L r₀ θ - L' (r₀ + d) θ) with hf
  have hfd : Differentiable ℝ f := (hL.sub hL').const_mul _
  have hf₁ : f θ₁ = 0 := by simp [hf, he₁]
  have hf₂ : f θ₂ = 0 := by simp [hf, he₂]
  have hzero : ∀ θ, f θ = 0 → θ = θ₁ ∨ θ = θ₂ := fun θ h => by
    have e : L' (r₀ + d) θ = L r₀ θ := by
      cases r <;> simp only [hf, turnSign, cond_true, cond_false] at h <;> linarith
    rcases (hp.meet r₀ (r₀ + d) θ e).2.2 with hθ | hθ
    exacts [Or.inl (hu₁ θ ⟨hθ, e⟩), Or.inr (hu₂ θ ⟨hθ, e⟩)]
  have hmul : f l₁ * f h₁ < 0 := by
    have := hp.order r₀ (by simp)
    have e : turnSign r * turnSign r = 1 := by cases r <;> simp [turnSign]
    have e' : f l₁ * f h₁ = turnSign r * turnSign r *
        ((L' (r₀ + d) l₁ - L r₀ l₁) * (L' (r₀ + d) h₁ - L r₀ h₁)) := by simp [hf]; ring
    rw [e', e, one_mul]
    exact this
  have hh₁ : 0 < f h₁ := (neg_iff_pos_of_mul_neg hmul).1 H.start
  have h12 : θ₁ < θ₂ := by linarith [hm₁.2, hm₂.1]
  have hmid : ∀ θ ∈ Ioo θ₁ θ₂, 0 < f θ := fun θ hθ => by
    by_contra! hle'
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hfd.continuous.continuousOn
      (show (0 : ℝ) ∈ uIcc (f θ) (f h₁) from mem_uIcc.2 (Or.inl ⟨hle', hh₁.le⟩))
    have huI : u ∈ Ioo θ₁ θ₂ := (ordConnected_Ioo).uIcc_subset hθ
      ⟨hm₁.2, hle.trans_lt hm₂.1⟩ hu
    rcases hzero u hu0 with e | e <;> linarith [huI.1, huI.2]
  have hlo : ∀ θ < θ₁, f θ < 0 := fun θ hθ => by
    by_contra! hle'
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hfd.continuous.continuousOn
      (show (0 : ℝ) ∈ uIcc (f l₁) (f θ) from mem_uIcc.2 (Or.inl ⟨H.start.le, hle'⟩))
    have huI : u < θ₁ := (ordConnected_Iio (a := θ₁)).uIcc_subset hm₁.1 hθ hu
    rcases hzero u hu0 with e | e <;> linarith
  have hd₂ : deriv f θ₂ ≠ 0 := by
    have e : deriv f θ₂ = turnSign r * (deriv (L r₀) θ₂ - deriv (L' (r₀ + d)) θ₂) :=
      (((hL θ₂).hasDerivAt.sub (hL' θ₂).hasDerivAt).const_mul _).deriv
    have := hp.deriv_ne r₀ (r₀ + d) θ₂ he₂
    rw [e]
    refine mul_ne_zero (by cases r <;> simp [turnSign]) (sub_ne_zero.2 this.symm)
  have hneg : ∃ v > θ₂, f v < 0 := by
    have hd : HasDerivAt f (deriv f θ₂) θ₂ := (hfd θ₂).hasDerivAt
    rcases lt_or_gt_of_ne hd₂ with hlt | hgt
    · have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (Iio_mem_nhds hlt)
      obtain ⟨v, hv, hv2⟩ :=
        ((hev.filter_mono (nhdsWithin_mono θ₂ (s := Ioi θ₂) fun y hy => ne_of_gt hy)).and
          (eventually_mem_nhdsWithin (s := Ioi θ₂))).exists
      refine ⟨v, hv2, ?_⟩
      rw [slope_def_field, hf₂, sub_zero,
        div_lt_iff₀ (sub_pos.2 hv2), zero_mul] at hv
      exact hv
    · exfalso
      have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (Ioi_mem_nhds hgt)
      obtain ⟨v, hv, hv2⟩ :=
        ((hev.filter_mono (nhdsWithin_mono θ₂ (s := Iio θ₂) fun y hy => ne_of_lt hy)).and
          (Ioo_mem_nhdsLT h12)).exists
      rw [slope_def_field, hf₂, sub_zero,
        lt_div_iff_of_neg (sub_neg.2 hv2.2), zero_mul] at hv
      exact (hmid v hv2).not_gt hv
  obtain ⟨v, hv, hfv⟩ := hneg
  have hhi : ∀ θ > θ₂, f θ < 0 := fun θ hθ => by
    by_contra! hle'
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hfd.continuous.continuousOn
      (show (0 : ℝ) ∈ uIcc (f v) (f θ) from mem_uIcc.2 (Or.inl ⟨hfv.le, hle'⟩))
    have huI : θ₂ < u := (ordConnected_Ioi (a := θ₂)).uIcc_subset hv hθ hu
    rcases hzero u hu0 with e | e <;> linarith
  have habs : ∀ θ, |L r₀ θ - L' (r₀ + d) θ| = |f θ| := fun θ => by
    cases r <;> simp [hf, turnSign, abs_sub_comm]
  have hb₁ := abs_lt.1 (hzone θ₁ (Or.inl hm₁)).2
  have hb₂ := abs_lt.1 (hzone θ₂ (Or.inr hm₂)).2
  have hev₁ : ∀ᶠ θ in 𝓝 θ₁, |f θ| < δ :=
    (hfd.continuous.abs.continuousAt.eventually (Iio_mem_nhds (by simpa [hf₁] using hδ)))
  have hev₂ : ∀ᶠ θ in 𝓝 θ₂, |f θ| < δ :=
    (hfd.continuous.abs.continuousAt.eventually (Iio_mem_nhds (by simpa [hf₂] using hδ)))
  obtain ⟨a, c, ⟨ha, hc⟩, hac⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev₁
  obtain ⟨a', c', ⟨ha', hc'⟩, hac'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev₂
  set lo := max ((a + θ₁) / 2) ((-(3 / 4) + θ₁) / 2) with hlo'
  set hi := min ((c' + θ₂) / 2) ((3 / 4 + θ₂) / 2) with hhi'
  have hlo1 : lo < θ₁ := max_lt (by linarith) (by linarith [hb₁.1])
  have hhi1 : θ₂ < hi := lt_min (by linarith) (by linarith [hb₂.2])
  refine ⟨lo, θ₁, θ₂, hi, hm₁, hm₂,
    ⟨lt_max_of_lt_right (by linarith [hb₁.1]), hlo1, h12, hhi1,
      min_lt_of_right_lt (by linarith [hb₂.2])⟩, fun θ hθ => ?_, ?_,
    fun θ hθ => hmid θ hθ, ?_⟩
  · rw [habs]
    rcases lt_trichotomy θ θ₁ with h | h | h
    · have hmem : θ ∈ Ioo a c :=
        ⟨by linarith [hθ.1, le_max_left ((a + θ₁) / 2) ((-(3 / 4) + θ₁) / 2)], h.trans hc⟩
      exact (hac hmem : |f θ| < δ).le
    · rw [h, hf₁, abs_zero]; exact hδ.le
    rcases lt_trichotomy θ θ₂ with h' | h' | h'
    · rw [abs_of_pos (hmid θ ⟨h, h'⟩)]
      exact H.side r₀ θ
    · rw [h', hf₂, abs_zero]; exact hδ.le
    · have hmem : θ ∈ Ioo a' c' := ⟨ha'.trans h',
        by linarith [hθ.2, min_le_left ((c' + θ₂) / 2) ((3 / 4 + θ₂) / 2)]⟩
      exact (hac' hmem : |f θ| < δ).le
  · rintro θ (rfl | rfl)
    exacts [he₁.symm, he₂.symm]
  · rintro θ (hθ | hθ)
    exacts [hlo θ hθ.2, hhi θ hθ.1]

end IsStepSide

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

/-- **On the slight side the angles are at most half a width apart.** -/
theorem IsBandWidth.side_angle {γ₀ ρ δ : ℝ} (hW : IsBandWidth σ γ₀ ρ δ) (hδ : δ ≤ ρ / 2)
    (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι) {L' L : ℤ → ℝ → ℝ} {i j : ℤ} {θ : ℝ}
    {r : Bool} (h : turnSign r * (L j θ - L' i θ) ≤ δ) :
    turnSign r * (angleStrands σ L j θ - angleStrands σ L' i θ) ≤ ρ / 2 := by
  obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
  have hm := strictMono_angle W hι (abs_clampedHeight_lt θ)
  have hσ : turnSign r * (σ (L j θ, clampedHeight θ) - σ (L' i θ, clampedHeight θ)) ≤ ρ / 2 := by
    rcases le_or_gt (turnSign r * (L j θ - L' i θ)) 0 with h0 | h0
    · refine le_trans ?_ (half_pos hW.pos).le
      cases r <;> simp only [turnSign, cond_true, cond_false] at h0 ⊢
      · linarith [hm.monotone (show L j θ ≤ L' i θ by linarith)]
      · linarith [hm.monotone (show L' i θ ≤ L j θ by linarith)]
    · have habs : |L j θ - L' i θ| ≤ δ := by
        cases r <;> simp only [turnSign, cond_true, cond_false] at h h0 <;> rw [abs_le] <;>
          constructor <;> linarith
      have := abs_le.1 (hW.near _ _ _ (abs_clampedHeight_le θ) habs)
      cases r <;> simp only [turnSign, cond_true, cond_false] <;> linarith [this.1, this.2]
  have key := mul_le_mul_of_nonneg_left hσ hw0
  have key' := mul_le_mul_of_nonneg_left (h.trans hδ) (sub_nonneg.2 hw1)
  simp only [angleStrands]
  linarith

/-- The order of levels is the order of their glued angles. -/
theorem angleStrands_pos_side (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    {L' L : ℤ → ℝ → ℝ} {i j : ℤ} {θ : ℝ} {r : Bool}
    (h : 0 < turnSign r * (L j θ - L' i θ)) :
    0 < turnSign r * (angleStrands σ L j θ - angleStrands σ L' i θ) := by
  obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
  have hm := strictMono_angle W hι (abs_clampedHeight_lt θ)
  set w := heightCutoff (13 / 16) (7 / 8) θ
  have hσ : 0 < turnSign r * (σ (L j θ, clampedHeight θ) - σ (L' i θ, clampedHeight θ)) := by
    cases r <;> simp only [turnSign, cond_true, cond_false] at h ⊢
    · linarith [hm (show L' i θ < L j θ by linarith)]
    · linarith [hm (show L j θ < L' i θ by linarith)]
  have e : turnSign r * (angleStrands σ L j θ - angleStrands σ L' i θ) =
      w * (turnSign r * (σ (L j θ, clampedHeight θ) - σ (L' i θ, clampedHeight θ))) +
        (1 - w) * (turnSign r * (L j θ - L' i θ)) := by
    simp only [angleStrands, w]
    ring
  rw [e]
  rcases hw0.eq_or_lt with hw | hw
  · rw [← hw]; simpa using h
  · exact add_pos_of_pos_of_nonneg (mul_pos hw hσ) (mul_nonneg (sub_nonneg.2 hw1) h.le)

/-- Strands with their indices shifted are strands. -/
theorem IsAngleStrands.shift {q : ℕ} {N : ℤ} {A : ℤ → ℝ → ℝ} (h : IsAngleStrands q N A) (e : ℤ) :
    IsAngleStrands q N fun j => A (j + e) where
  pos := h.pos
  coprime := h.coprime
  contDiff j := h.contDiff _
  add_q j θ := by rw [add_right_comm]; exact h.add_q _ θ
  strictMono θ _ _ hij := h.strictMono θ (add_lt_add_left hij e)
  left j θ hθ := h.left _ θ hθ
  right j θ hθ := (h.right _ θ hθ).trans (by rw [show j + e - N = j - N + e by ring])

end KnotFloer.SurgeryFormula

end
