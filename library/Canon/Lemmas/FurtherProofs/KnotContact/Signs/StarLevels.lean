/-
The two levels of a building of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Overlap
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarScales
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Levels

/-!
# The levels of a building of two levels

Discs that converge to a building of two levels converge to the upper disc outside the half circles
that separate the levels, and to the lower discs inside.  There is room on both sides of the half
circles.

## Main results

* `KnotContact.Compactness.TendstoStar.tendstoLevel_top`
* `KnotContact.Gluing.tendstoLevel_lower`

Role: lemma.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact

open Compactness

variable {F G : FramedTarget} {L : Set Phase}

namespace Compactness.TendstoStar

variable {κ : Type*} {K k : ℕ} {f : κ → Fin k} {A : Set (Fin k)} {a : ℕ → κ → ℝ}
  {u : ℕ → ℂ → Phase} {b : Fin k → ℝ} {w : ℂ → Phase} {b' : κ → ℝ} {w' : Fin k → ℂ → Phase}
  {q t s r : ℕ → Fin k → ℝ} {σ : ℕ → ℝ} {x : ℕ → Fin K → ℝ}

/-- The punctures of a lower disc lie in small half discs. -/
theorem eventually_abs_sub_lt [Finite κ] (h : TendstoStar f A a u b w b' w' q t s r) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ j, f j ∈ A → |a n j - q n (f j)| < δ * r n (f j) := by
  refine eventually_all.2 fun j => ?_
  by_cases hj : f j ∈ A
  · filter_upwards [((h.lower _ hj).tendsto_point ⟨j, rfl⟩).abs.eventually_lt_const
      (lt_add_one |b' j|), ((h.tendsto_radius _ hj).2.const_mul_atTop hδ).eventually_ge_atTop
        (|b' j| + 1)] with n h1 h2 _
    have ht := (h.pos n _ hj).1
    have h3 := h1.trans_le h2
    rw [abs_div, abs_of_pos ht, ← mul_div_assoc] at h3
    exact (div_lt_div_iff_of_pos_right ht).1 h3
  · exact .of_forall fun n h => (hj h).elim

/-- **The upper level.** -/
theorem tendstoLevel_top [Finite κ]
    (h : TendstoStar f A a (fun n z => scaleFibre (σ n) (u n z)) b w b' w' q t s
      fun n i => 1 / 2 * r n i) (hσ : ∀ n, 0 < σ n) (hx : ∀ n l, ∃ j, x n l = a n j)
    (hm : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, (∀ j, z ≠ a n j) →
      (∀ i ∈ A, 1 / 2 * r n i ≤ ‖z - q n i‖) → F.MatchesAt L G (σ n) (u n z)) :
    F.TendstoLevel G L x u (fun _ => 1) (fun _ => 0) σ
      (fun n => {z | ∀ i ∈ A, r n i ≤ ‖z - q n i‖}) q b w := by
  refine ⟨fun n => ⟨one_pos, hσ n⟩, _, by
    simpa only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add] using h.top,
    1 / 2, by norm_num, ?_⟩
  filter_upwards [hm, h.eventually_abs_sub_lt one_pos] with n h1 h2 z hz ρ hρ _ hρ' y hy
  have h3 : ∀ i, 1 / 2 * ‖z - q n i‖ ≤ ‖y - q n i‖ := fun i => by
    have h4 := norm_sub_le_norm_sub_add_norm_sub z y (q n i)
    have h5 := mem_ball_iff_norm'.1 hy.1
    linarith [hρ' i]
  have h4 : ∀ i, y ≠ q n i ∧ 1 / 2 * r n i ≤ ‖y - q n i‖ := fun i => by
    have h5 := h3 i
    refine ⟨sub_ne_zero.1 (norm_pos_iff.1 (by linarith [hρ' i])), ?_⟩
    by_cases hi : i ∈ A
    · linarith [hz.1 i hi]
    · obtain ⟨j, rfl, -⟩ := h.existsUnique i hi
      rw [(h.free j hi n).2]
      exact norm_nonneg _
  have h5 : ∀ j, y ≠ a n j := fun j hj => by
    by_cases hi : f j ∈ A
    · have h6 := (h4 (f j)).2
      rw [hj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h6
      exact h6.not_gt (by simpa using h2 j hi)
    · exact (h4 (f j)).1 (hj.trans (congrArg _ (h.free j hi n).1.symm))
  simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add]
  exact ⟨⟨hy.2, h4⟩, fun l => by
    obtain ⟨j, hj⟩ := hx n l
    exact hj ▸ h5 j, h1 y hy.2 h5 fun i _ => (h4 i).2⟩

end Compactness.TendstoStar

namespace Gluing

variable {ι : Type*} [Finite ι] {K k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {a : ℕ → StarIndex p k' → ℝ}
  {u : ℕ → ℂ → Phase} {q t r : ℕ → Fin k → ℝ} {s σ : ℕ → ℝ} {x : ℕ → Fin K → ℝ}

/-- **The lower levels.** -/
theorem tendstoLevel_lower (hp : Function.Injective p) (hD : Function.Injective D.point)
    (h : TendstoStar (source p k') (range p) a (fun m z => scaleFibre (σ m) (u m z)) D.point D.map
      (starPoint p E) (lowerMap p E) q t (fun m _ => Real.exp (s m)) fun m i => 2 * r m i)
    (hσ : ∀ m, 0 < σ m) (hx : ∀ m l, ∃ j, x m l = a m j) (i : ι)
    (hm : ∀ᶠ m in atTop, ∀ z ∈ upperHalf, (∀ j, z ≠ a m j) → ‖z - q m (p i)‖ ≤ 2 * r m (p i) →
      F.MatchesAt L G (Real.exp (s m) * σ m) (u m z)) :
    F.TendstoLevel G L x u (fun m => t m (p i)) (fun m => q m (p i)) (fun m => Real.exp (s m) * σ m)
      (fun m => {z | t m (p i) * ‖z‖ ≤ r m (p i)})
      (fun m l => (a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i)) (E i).point (E i).map := by
  have h0 := tendstoDisc_lower hp h i
  simp only [scaleFibre_scaleFibre] at h0
  have hi : p i ∈ range p := mem_range_self i
  have h1 : ∀ᶠ m in atTop, ∀ j, source p k' j ≠ p i → 2 * r m (p i) < |a m j - q m (p i)| :=
    eventually_all.2 fun j => by
      by_cases hj : source p k' j = p i
      · exact .of_forall fun n h => (h hj).elim
      · exact ((h.tendsto_radius_zero (p i)).eventually_lt
          ((h.tendsto_puncture j).sub (h.top.tendsto_point (p i))).abs
          (abs_pos.2 (sub_ne_zero.2 (hD.ne hj)))).mono fun n h _ => h
  refine ⟨fun m => ⟨(h.pos m _ hi).1, mul_pos (Real.exp_pos _) (hσ m)⟩, _, h0, 1 / 2,
    by norm_num, ?_⟩
  filter_upwards [hm, h1, (h.tendsto_radius _ hi).2.eventually_ge_atTop 2]
    with m h1 h2 h3 z hz ρ hρ hρ1 hρ' y hy
  have ht := (h.pos m _ hi).1
  have h4 : t m (p i) ≤ r m (p i) := by
    have h4 := (le_div_iff₀ ht).1 h3
    linarith
  have h5 : t m (p i) * ‖y‖ ≤ 2 * r m (p i) := by
    have h5 := norm_sub_norm_le y z
    have h6 := mem_ball_iff_norm.1 hy.1
    have h7 : ‖y‖ ≤ 3 / 2 * ‖z‖ + 1 / 2 := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 ht.le
    linarith [hz.1.out]
  have h6 : ∀ j, (q m (p i) + t m (p i) * y : ℂ) ≠ a m j := fun j hj => by
    by_cases hij : source p k' j = p i
    · obtain j | ⟨i', l⟩ := j
      · exact j.2 ⟨i, hij.symm⟩
      obtain rfl := hp hij
      have h6 : y = ((a m (.inr ⟨i', l⟩) - q m (p i')) / t m (p i') : ℝ) := by
        have : (t m (p i') : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
        push_cast
        field_simp
        linear_combination hj
      have h7 := hρ' l
      rw [← h6] at h7
      linarith [mem_ball_iff_norm'.1 hy.1]
    · have h6 := h2 j hij
      have h7 : ((a m j - q m (p i) : ℝ) : ℂ) = t m (p i) * y := by
        push_cast
        linear_combination -hj
      rw [← Real.norm_eq_abs, ← Complex.norm_real, h7, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le] at h6
      exact h6.not_ge h5
  refine ⟨⟨hy.2, h5, fun l => h6 _⟩, fun l => ?_, h1 _ ?_ h6 ?_⟩
  · obtain ⟨j, hj⟩ := hx m l
    exact hj ▸ h6 j
  · have := mul_nonneg ht.le hy.2
    simpa [upperHalf] using this
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact h5

end Gluing

end KnotContact

end
