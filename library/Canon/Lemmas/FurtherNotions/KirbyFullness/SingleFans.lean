/-
Relative 2-handlebodies that run singly over the handles below them have one leg there.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Single
import Canon.Lemmas.FurtherNotions.KirbyFullness.StandardFans
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Transport

/-!
# Single legs

The cores of a relative 2-handlebody that runs singly over the handles of `M_{s,t}` cross every
sphere in the tubes of these handles once.  So one leg stands on each of their feet after the bands
are straightened.

## Main results

* `FurtherNotions.KirbyFullness.ncard_sphereCrossings_baseFoot`: the number of crossings is one.
* `FurtherNotions.KirbyFullness.exists_runsStraight_of_isSingle`: fans with single legs at the feet of
  `M_{s,t}`.
-/

open Set Function Skein FurtherNotions.RelativeHandlebody FurtherNotions.KirbyIsotopy
open scoped Manifold

noncomputable section

namespace FurtherNotions.KirbyFullness

variable {s t n m : ℕ} {W : Handlebody s t} {b : Fin n → ℝ × ℝ → W.region.Front}
  {i : Fin s ⊕ Fin t → Fin n}

/-- The cores of a relative 2-handlebody that runs singly over the handles of `M_{s,t}` cross every
sphere in the tubes of these handles once. -/
theorem ncard_sphereCrossings_baseFoot (hW : W.IsSingle b i) (x : Fin s ⊕ Fin t) {r : ℝ}
    (hr : r ∈ Ioo (1 / 2 : ℝ) 2) :
    (sphereCrossings W.region (W.baseFoot x) b r).ncard = 1 := by
  obtain ⟨c, γ, hγ, hc⟩ := hW.runsOnce x
  have hper := hW.isBandFamily.2.1
  have hr0 : 0 < r := by linarith [hr.1]
  have h2 : (2 : ℝ) ^ Real.logb 2 r = r := Real.rpow_logb two_pos (by norm_num) hr0
  have hu : Real.logb 2 r ∈ Ioo (-1 : ℝ) 1 := two_rpow_mem_Ioo_iff.1 (by rwa [h2])
  have hnorm : ∀ σ : ℝ, ‖(2 : ℝ) ^ (4 * σ) • γ 0‖ = 2 ^ (4 * σ) := fun σ => by
    rw [norm_smul, hγ, mul_one, Real.norm_of_nonneg (two_rpow_pos _).le]
  refine ncard_eq_one.2 ⟨(i x, Int.fract (Real.logb 2 r / 4 + c)), ?_⟩
  ext ⟨j, σ'⟩
  simp only [sphereCrossings, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hσ', v, hv, h⟩
    have hvs : v ∈ shell := by
      rw [← hv] at hr
      exact hr
    obtain rfl := hW.eq_of_mem x j (σ', 0) (by simp) v hvs h
    refine ⟨rfl, ?_⟩
    set z := round (σ' - c)
    have hσ : σ' = (σ' - c - z) + c + z := by ring
    rw [hσ, apply_add_int_of_periodic (hper (i x)) z] at h
    obtain ⟨-, h⟩ := (hc _ 0 (abs_sub_round (σ' - c)) (by simp) v hvs).1 h
    rw [← hv, h, hnorm, Real.logb_rpow two_pos (by norm_num), mul_div_cancel_left₀ _ four_ne_zero,
      show σ' - c - z + c = σ' - z by ring, Int.fract_sub_intCast, Int.fract_eq_self.2 hσ']
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (2 : ℝ) ^ (4 * (Real.logb 2 r / 4)) • γ 0,
      ?_, ?_⟩
    · rw [hnorm, mul_div_cancel₀ _ four_ne_zero, h2]
    · have hvs : (2 : ℝ) ^ (4 * (Real.logb 2 r / 4)) • γ 0 ∈ shell := by
        rw [shell, mem_ofPred_eq, hnorm, mul_div_cancel₀ _ four_ne_zero, h2]
        exact hr
      have h4 : |Real.logb 2 r / 4| < 1 / 4 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h := (hc _ 0 (h4.le.trans (by norm_num)) (by simp) _ hvs).2 ⟨h4, rfl⟩
      have e : b (i x) (Real.logb 2 r / 4 + c, 0) =
          b (i x) (Int.fract (Real.logb 2 r / 4 + c), 0) := by
        rw [← apply_add_int_of_periodic (hper (i x)) ⌊Real.logb 2 r / 4 + c⌋ (Int.fract _),
          Int.fract_add_floor]
      rwa [← e]

open Classical in
/-- **Fans with single legs.**  A relative 2-handlebody with standard 1-handles runs singly over the
handles of `M_{s,t}`.  Then an isotopy carries its thin bands to bands that run straight through the
tubes of all 1-handles, with the slopes of the legs of the standard form, and only one ray lies in
the tube of each handle of `M_{s,t}`.  It belongs to the band that ran over this handle before. -/
theorem exists_runsStraight_of_isSingle (hS : W.IsSingle b i)
    (hW : W.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)}) (hh : 3 / 2 ≤ W.height) :
    ∃ (w : ℝ) (g : W.region.Front → W.region.Front) (k : AttachingMap → ℕ)
      (L : FramedLink (𝓡 3) W.region.Front), 0 < w ∧ IsIsotopyEnd (𝓡 3) univ g ∧
      IsBandFamily (𝓡 3) (fun j q => g (thinBand w b j q)) ∧
      (L : Set W.region.Front) = bandSet (fun j q => g (thinBand w b j q)) ∧ W.link.IsotopicB L ∧
      (∀ φ ∈ W.region.feet, RunsStraight W.region φ (fun j q => g (thinBand w b j q))
          (if φ ∈ standardFeet t W.height then -1 else 1)
          (fun j : Fin (k φ) => 8 / 3 * offset (k φ) j) w (7 / 2)) ∧
      (∀ x, k (W.baseFoot x) = 1) ∧ ∀ x j q, |q.2| ≤ 1 → ∀ v ∈ shell,
        W.baseFoot x false v ∈ W.region.trace {g (thinBand w b j q)} → j = i x := by
  obtain ⟨w, g, k, L, hw, hw1, hg, hb, hL, hLL, h⟩ :=
    exists_runsStraight_standard hW hh hS.isBandFamily hS.link_eq
  have hx : ∀ x, W.baseFoot x ∈ W.region.feet := by
    rintro (x | x)
    · exact Or.inl (Or.inl ⟨x, x.2, rfl⟩)
    · exact Or.inr ⟨x, x.2, rfl⟩
  refine ⟨w, g, k, L, hw, hg, hb, hL, hLL, fun φ hφ => (h φ hφ).1, fun x => ?_,
    fun x j q hq v hv ⟨hv', e⟩ => ?_⟩
  · obtain ⟨r, hr, e⟩ := (h _ (hx x)).2.1
    rw [e, ncard_sphereCrossings_baseFoot hS x hr]
  obtain ⟨e', v', hv2, h', e₁⟩ := (h _ (hx x)).2.2 _ ⟨j, q.1, q.2, hq, rfl⟩ ⟨false, v,
    Metric.closedBall_subset_closedBall (by norm_num) (mem_closedBall_of_mem_shell hv), hv', e⟩
  have hvs : v' ∈ shell := ⟨half_lt_norm (hx x) h', mem_ball_zero_iff.1 hv2⟩
  have hmem : W.baseFoot x e' v' ∈ W.region.trace {b j (q.1, w * q.2)} :=
    ⟨h', e₁.trans (thinBand_apply w b j q.1 q.2)⟩
  have hq' : |w * q.2| ≤ 1 := by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_one₀ hw1 (abs_nonneg _) hq
  cases e'
  · exact hS.eq_of_mem x j (q.1, w * q.2) hq' v' hvs hmem
  · have hi := invert_mem_shell hvs
    exact hS.eq_of_mem x j (q.1, w * q.2) hq' _ hi (Region.mem_trace_of_rel hmem
      (Region.apply_mem_outside (hx x) hi
        (W.toOneHandlebody.apply_invert_mem_carrier (hx x) true hvs h'.1))
      (Or.inr ⟨_, hx x, true, v', hvs, rfl, rfl⟩))

end FurtherNotions.KirbyFullness

end
