import Canon.Lemmas.FurtherProofs.SplitCircles.Discs
import Canon.Lemmas.FurtherProofs.SplitCircles.Extension
import Canon.Lemmas.FurtherProofs.SplitCircles.HalfTurn
import Canon.Lemmas.FurtherProofs.SplitCircles.RowBump
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Weights of half turns

A half turn in split coordinates needs a weight which is constant near every disc.  This file finds
one which singles out a set of discs, for rotations about `j`, and one which singles out a disc and
its repetitions, for rotations about `k`.

## Main results

* `FurtherProofs.SplitCircles.IsRow.exists_isTurnWeight_unitJ`: weights for `j`.
* `FurtherProofs.SplitCircles.IsRow.exists_isTurnWeight_unitK`: weights for `k`.
-/

open scoped ContDiff Quaternion Topology
open Set Filter

namespace FurtherProofs.SplitCircles

variable {K L : Set ℝ} {r R : ℝ}

/-- Some of the discs in a row have a smooth function that is one near them, and zero near the other
discs. -/
theorem IsRow.exists_plateau (hK : IsRow K r R) (hL : L ⊆ K)
    (hL' : ∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) : ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ y z, f (y + 2 * Real.pi, z) = f (y, z)) ∧ (∀ x : ℝ × ℝ, R ≤ |x.2| → f x = 0) ∧
      ∀ c ∈ K, ∀ x : ℝ × ℝ, (x.1 - c) ^ 2 + x.2 ^ 2 ≤ r ^ 2 →
        (c ∈ L → ∀ᶠ y in 𝓝 x, f y = 1) ∧ (c ∉ L → ∀ᶠ y in 𝓝 x, f y = 0) := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_between hK.lt
  have h₀ := hK.pos
  obtain ⟨g, hg⟩ := IsRow.exists_isRowBump (K := L) (r := ρ) (R := R)
    ⟨h₀.trans h₁, h₂, fun hc hc' => hK.le (hL hc) (hL hc'), fun {c} => hL' c⟩
  refine ⟨fun x => Real.smoothTransition (g x), Real.smoothTransition.contDiff.comp hg.contDiff,
    fun y z => congrArg _ (hg.add y z), fun x hx => ?_,
    fun c hc x hx => ⟨fun hcL => ?_, fun hcL => ?_⟩⟩
  · show Real.smoothTransition (g x) = 0
    rw [hg.eq_zero x fun _ _ => .inr hx, Real.smoothTransition.zero]
  · have h : x ∈ discs L ρ := mem_iUnion₂.2 ⟨c, hcL, hx.trans_lt (by nlinarith)⟩
    filter_upwards [(isOpen_discs L ρ).mem_nhds h] with y hy
    exact Real.smoothTransition.one_of_one_le ((hg.one_lt_iff y).2 hy).le
  · have h : |x.1 - c| < R :=
      (abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg x.2)).trans hx) h₀.le).trans_lt hK.lt
    have h' : Continuous fun y : ℝ × ℝ => |y.1 - c| := by fun_prop
    filter_upwards [h'.continuousAt.eventually_lt_const h] with y hy
    refine (congrArg _ (hg.eq_zero y fun c' hc' => .inl ?_)).trans Real.smoothTransition.zero
    have h₃ := hK.le (hL hc') hc fun h => hcL (h ▸ hc')
    have h₄ := abs_sub_le c' y.1 c
    rw [abs_sub_comm c' y.1] at h₄
    linarith

/-- **Weights for rotations about `j`** exist for every set of discs which repeats after a turn. -/
theorem IsRow.exists_isTurnWeight_unitJ (hK : IsRow K r R) (hL : L ⊆ K)
    (hL' : ∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) : ∃ χ, IsTurnWeight (discs K r) unitJ χ ∧
      EqOn χ 1 (discs L r) ∧ EqOn χ 0 (discs (K \ L) r) := by
  obtain ⟨f, hf, h₁, h₂, h₃⟩ := hK.exists_plateau hL hL'
  refine ⟨f, ⟨.inl rfl, hf, fun y z => ?_, fun {x} hx => ?_, R, h₂⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [h₁]
    change f (y, z) • unitJ = star unitJ * (f (y, z) • unitJ) * unitJ
    ext <;> simp
  · obtain ⟨c, hc, hx⟩ := (mem_closure_discs hK.pos hK.isClosed).1 hx
    by_cases h : c ∈ L
    · exact ⟨1, by simp, (h₃ c hc x hx).1 h⟩
    · exact ⟨0, by simp, (h₃ c hc x hx).2 h⟩
  · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    exact ((h₃ c (hL hc) x (le_of_lt hx)).1 hc).self_of_nhds
  · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    exact ((h₃ c hc.1 x (le_of_lt hx)).2 hc.2).self_of_nhds

/-- **Weights for rotations about `k`** exist for a disc and its repetitions. -/
theorem IsRow.exists_isTurnWeight_unitK (hK : IsRow K r R) {c : ℝ} (hc : c ∈ K) :
    ∃ χ, IsTurnWeight (discs K r) ⟨0, 0, 0, 1⟩ χ ∧ EqOn χ 1 (disc c r) ∧
      ∀ c' ∈ K, (∀ k : ℤ, c' ≠ c + k * (2 * Real.pi)) → EqOn χ 0 (disc c' r) := by
  let L : Set ℝ := {c' | ∃ k : ℤ, c' = c + k * (2 * Real.pi)}
  have hL : L ⊆ K := by
    rintro _ ⟨k, rfl⟩
    have h : Function.Periodic (· ∈ K) (2 * Real.pi) := fun c => propext hK.add_mem_iff
    exact (h.int_mul k c).mpr hc
  have hL' (c' : ℝ) : c' + 2 * Real.pi ∈ L ↔ c' ∈ L := by
    refine ⟨fun ⟨k, hk⟩ => ⟨k - 1, ?_⟩, fun ⟨k, hk⟩ => ⟨k + 1, ?_⟩⟩ <;> push_cast <;> linarith
  obtain ⟨f, hf, h₁, h₂, h₃⟩ := hK.exists_plateau hL hL'
  have hR : r < Real.pi := by
    have := hK.le (hK.add_mem_iff.2 hc) hc
        ((lt_add_of_pos_right _ (mul_pos zero_lt_two Real.pi_pos)).ne')
    rw [add_sub_cancel_left, abs_of_pos Real.two_pi_pos] at this
    linarith [hK.lt]
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between hR
  have hr := hK.pos
  have hδ : 0 < Real.cos (ρ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, div_lt_div_of_pos_right
      hρ' zero_lt_two⟩
  -- a smooth sign of the cosine
  let σ (u : ℝ) : ℝ := Real.smoothTransition u - Real.smoothTransition (-u)
  let s (y : ℝ) : ℝ := σ (Real.cos ((y - c) / 2) / Real.cos (ρ / 2))
  have hs : Function.Antiperiodic s (2 * Real.pi) := fun y => by
    have h : (y + 2 * Real.pi - c) / 2 = (y - c) / 2 + Real.pi := by ring
    simp only [s, σ, h, Real.cos_add_pi, neg_div, neg_neg, neg_sub]
  have hs₁ {y : ℝ} (h : |y - c| < ρ) : s y = 1 := by
    have h' : Real.cos (ρ / 2) ≤ Real.cos ((y - c) / 2) := by
      rw [← Real.cos_abs ((y - c) / 2), abs_div, abs_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          ((half_le_self (hr.le.trans hρ.le)).trans hρ'.le)
          (div_le_div_of_nonneg_right h.le zero_le_two)
    have h₄ := (one_le_div hδ).2 h'
    simp [s, σ, Real.smoothTransition.one_of_one_le h₄,
      Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 (zero_le_one.trans h₄))]
  have hs₂ (k : ℤ) {x : ℝ × ℝ} (h : (x.1 - (c + k * (2 * Real.pi))) ^ 2 + x.2 ^ 2 ≤ r ^ 2) :
      ∀ᶠ y : ℝ × ℝ in 𝓝 x, s y.1 = (k.negOnePow : ℤ) := by
    have h' : |x.1 - (c + k * (2 * Real.pi))| < ρ :=
      (abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg x.2)).trans h) hr.le).trans_lt hρ
    have h₄ : Continuous fun y : ℝ × ℝ => |y.1 - (c + k * (2 * Real.pi))| := by fun_prop
    filter_upwards [h₄.continuousAt.eventually_lt_const h'] with y hy
    have h₅ := hs.add_int_mul_eq (x := y.1 - k * (2 * Real.pi)) k
    rwa [sub_add_cancel, hs₁ (y := y.1 - k * (2 * Real.pi)) (by rwa [sub_sub, add_comm (_ * _)]),
      mul_one] at h₅
  have hsc : ContDiff ℝ ∞ s := by
    have h : ContDiff ℝ ∞ fun y => Real.cos ((y - c) / 2) / Real.cos (ρ / 2) :=
      (Real.contDiff_cos.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _
    exact (Real.smoothTransition.contDiff.comp h).sub (Real.smoothTransition.contDiff.comp h.neg)
  refine ⟨fun x => f x * s x.1, ⟨.inr rfl, hf.mul (hsc.comp contDiff_fst), fun y z => ?_,
    fun {x} hx => ?_, R, fun x hx => ?_⟩, fun x hx => ?_, fun c' hc' h x hx => ?_⟩
  · have h (a : ℝ) {e : ℍ[ℝ]} (h₁ : e.re = 0) (h₂ : e.imJ = 0) :
        (-a) • e = star unitJ * (a • e) * unitJ := by
      ext <;> simp [h₁, h₂]
    change (f (y + 2 * Real.pi, z) * s (y + 2 * Real.pi)) • _ = _
    rw [h₁, hs, mul_neg]
    exact h _ rfl rfl
  · obtain ⟨c', hc', hx⟩ := (mem_closure_discs hK.pos hK.isClosed).1 hx
    by_cases h : c' ∈ L
    · have h₄ := (h₃ c' hc' x hx).1 h
      obtain ⟨k, rfl⟩ := h
      refine ⟨(k.negOnePow : ℤ), ?_, (h₄.and (hs₂ k hx)).mono fun y hy => ?_⟩
      · rcases k.even_or_odd with hk | hk
        · simp [Int.negOnePow_even _ hk]
        · simp [Int.negOnePow_odd _ hk]
      · rw [hy.1, hy.2, one_mul]
    · exact ⟨0, by simp, ((h₃ c' hc' x hx).2 h).mono fun y hy => by rw [hy, zero_mul]⟩
  · rw [h₂ x hx, zero_mul]
  · have h₄ := ((h₃ c hc x (le_of_lt hx)).1 ⟨0, by simp⟩).self_of_nhds
    have h₅ := (hs₂ 0 (x := x) (by simpa using le_of_lt hx)).self_of_nhds
    simp [h₄, h₅]
  · change f x * s x.1 = 0
    rw [((h₃ c' hc' x (le_of_lt hx)).2 fun ⟨k, hk⟩ => h k hk).self_of_nhds, zero_mul]

end FurtherProofs.SplitCircles
