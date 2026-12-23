/-
Levels of the lines of an arch.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Levels of the lines of an arch

Let `θ` and `σ` be increasing smooth functions with `θ 0 = 0` and `σ 4 = 0`.  A line of an arch
turns from the levels `θ` to the levels `-σ`: the level at which `θ` has a given value of `-σ`
depends smoothly on it, and it falls.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_archLevel`: the levels of `θ`.
* `FurtherTheorems.GraphLikeBasis.exists_archPlace`: the places of `σ`.
-/

open Set Function
open scoped ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {θ σ : ℝ → ℝ}

/-- The levels at which `θ` takes the values of `-σ ∘ f`, where `f` stays below `4`. -/
theorem exists_archLevel {f : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ u, 0 < deriv θ u)
    (hθ0 : θ 0 = 0) (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ y, 0 < deriv σ y) (hσ4 : σ 4 = 0)
    (hσθ : ∀ y, |σ y| < θ 1) (hf : ContDiff ℝ ∞ f) (hf' : ∀ v, 0 < deriv f v) {a b : ℝ}
    (hb : b < 4) (hfI : ∀ v, f v ∈ Ioo a b) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ StrictAnti τ ∧ (∃ a b, 0 < a ∧ b < 1 ∧ range τ = Ioo a b) ∧
      ∀ v, θ (τ v) = -σ (f v) := by
  have hθm := strictMono_of_deriv_pos hθ'
  have hσm := strictMono_of_deriv_pos hσ'
  have hfm := strictMono_of_deriv_pos hf'
  -- the levels of the values
  have hval : ∀ y, y < 4 → ∃ t, 0 < t ∧ t < 1 ∧ θ t = -σ y := fun y hy => by
    have h0 : 0 < -σ y := neg_pos.2 (hσ4 ▸ hσm hy)
    have h1 := (neg_le_abs (σ y)).trans_lt (hσθ y)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hθ.continuous.continuousOn
      (show -σ y ∈ Icc (θ 0) (θ 1) from ⟨hθ0.trans_le h0.le, h1.le⟩)
    exact ⟨t, hθm.lt_iff_lt.1 (by rwa [hθ0, ht]), hθm.lt_iff_lt.1 (by rwa [ht]), ht⟩
  have hab : a < b := (hfI 0).1.trans (hfI 0).2
  obtain ⟨t₀, ht₀, -, h₀⟩ := hval b hb
  obtain ⟨t₁, -, ht₁, h₁⟩ := hval a (hab.trans hb)
  have hr : ∀ v, -σ (f v) ∈ range θ := fun v =>
    let ⟨t, _, _, ht⟩ := hval (f v) ((hfI v).2.trans hb)
    ⟨t, ht⟩
  let τ : ℝ → ℝ := fun v => invFun θ (-σ (f v))
  have hτ : ∀ v, θ (τ v) = -σ (f v) := fun v => invFun_eq (hr v)
  have hτs : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun v =>
    (MonotoneInterpolation.contDiffAt_invFun hθ hθ' (hr v)).comp (f := fun v => -σ (f v)) v
      (hσ.comp hf).neg.contDiffAt
  have hτa : StrictAnti τ := fun v w h => hθm.lt_iff_lt.1 <| by
    rw [hτ, hτ]
    exact neg_lt_neg (hσm (hfm h))
  have hτ0 : ∀ v, t₀ ≤ τ v := fun v => hθm.le_iff_le.1 <| by
    rw [hτ, h₀]
    exact neg_le_neg (hσm (hfI v).2).le
  have hτ1 : ∀ v, τ v ≤ t₁ := fun v => hθm.le_iff_le.1 <| by
    rw [hτ, h₁]
    exact neg_le_neg (hσm (hfI v).1).le
  have hB : BddBelow (range τ) := ⟨t₀, by rintro _ ⟨v, rfl⟩; exact hτ0 v⟩
  have hA : BddAbove (range τ) := ⟨t₁, by rintro _ ⟨v, rfl⟩; exact hτ1 v⟩
  refine ⟨τ, hτs, hτa, ⟨sInf (range τ), sSup (range τ), ?_, ?_, Subset.antisymm ?_ ?_⟩, hτ⟩
  · exact ht₀.trans_le (le_csInf (range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact hτ0 v))
  · exact (csSup_le (range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact hτ1 v)).trans_lt ht₁
  · rintro _ ⟨v, rfl⟩
    exact ⟨(csInf_le hB (mem_range_self (v + 1))).trans_lt (hτa (lt_add_one v)),
      (hτa (sub_one_lt v)).trans_le (le_csSup hA (mem_range_self (v - 1)))⟩
  · exact (isConnected_range hτs.continuous).Ioo_csInf_csSup_subset hB hA

/-- The places at which `σ` takes the values of `-θ` on an interval, continued to all levels. -/
theorem exists_archPlace (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ u, 0 < deriv θ u) (hθ0 : θ 0 = 0)
    (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ y, 0 < deriv σ y) (hσ4 : σ 4 = 0) {u b : ℝ} (hu : 0 < u)
    (hb : θ u = -σ b) :
    ∃ y : ℝ → ℝ, ContDiff ℝ ∞ y ∧ (∀ s, deriv y s < 0) ∧ ∀ s ∈ Icc 0 u, σ (y s) = -θ s := by
  have hθm := strictMono_of_deriv_pos hθ'
  -- the levels with a place form an open set, which holds the interval
  have hU : IsOpen {s | -θ s ∈ range σ} :=
    (MonotoneInterpolation.isOpen_range_of_deriv_pos hσ hσ').preimage hθ.continuous.neg
  have hI : ∀ s ∈ Icc 0 u, -θ s ∈ range σ := fun s hs =>
    (MonotoneInterpolation.ordConnected_range hσ).out (mem_range_self b) (mem_range_self 4)
      ⟨le_neg.1 (hb ▸ hθm.monotone hs.2), by
        rw [hσ4, neg_nonpos, ← hθ0]
        exact hθm.monotone hs.1⟩
  obtain ⟨p, hp, hpU⟩ := exists_Ioc_subset_of_mem_nhds
    (hU.mem_nhds (hI 0 (left_mem_Icc.2 hu.le))) (exists_lt 0)
  obtain ⟨q, hq, hqU⟩ := exists_Ico_subset_of_mem_nhds
    (hU.mem_nhds (hI u (right_mem_Icc.2 hu.le))) (exists_gt u)
  have hpq : ∀ s ∈ Ioo p q, -θ s ∈ range σ := fun s hs => by
    rcases le_or_gt s 0 with h0 | h0
    · exact hpU ⟨hs.1, h0⟩
    · rcases le_or_gt u s with h1 | h1
      · exact hqU ⟨h1, hs.2⟩
      · exact hI s ⟨h0.le, h1.le⟩
  have hd : ∀ s ∈ Ioo p q, 0 < deriv (fun s => -invFun σ (-θ s)) s := fun s hs => by
    obtain ⟨t, ht⟩ := hpq s hs
    have h := ((ht ▸ MonotoneInterpolation.hasDerivAt_invFun hσ hσ' t).comp s
      (MonotoneInterpolation.hasDerivAt_of_contDiff hθ s).fun_neg).fun_neg
    refine (mul_pos (inv_pos.2 (hσ' t)) (hθ' s)).trans_eq ?_
    rw [← neg_neg ((deriv σ t)⁻¹ * deriv θ s), ← mul_neg]
    exact h.deriv.symm
  obtain ⟨h, hh, hh', he⟩ := Real.exists_increasing_extend (fun s hs =>
    ((MonotoneInterpolation.contDiffAt_invFun hσ hσ' (hpq s hs)).comp (f := fun s => -θ s) s
      hθ.neg.contDiffAt).neg.contDiffWithinAt) hd hp hu.le hq
  refine ⟨fun s => -h s, hh.neg, fun s => ?_, fun s hs => ?_⟩
  · rw [deriv.fun_neg]
    exact neg_neg_of_pos (hh' s)
  · simp only [he s hs, Function.comp_apply, neg_neg]
    exact invFun_eq (hI s hs)

end FurtherTheorems.GraphLikeBasis
