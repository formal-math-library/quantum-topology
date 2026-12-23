/-
Framed links are isotoped to links that run through all 1-handles as fans.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.FootFans
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet

/-!
# Fans at all feet

The framed link of a relative 2-handlebody with standard 1-handles is isotopic to one that runs
straight through the tubes of all 1-handles, those of `M_{s,t} × [0, 1]` included, with the slopes
of the legs of the standard form.

## Main results

* `FurtherNotions.KirbyFullness.exists_runsStraight_feet`: fans at all feet of a region.
* `FurtherNotions.KirbyFullness.exists_runsStraight_standard`: the same for standard 1-handles.
-/

open Set Function Filter Topology Skein FurtherNotions.RelativeHandlebody FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

/-- **Fans at all feet.**  Let every foot of the region `R` be contained in it, or have its part in
the half-space `0 < ε φ z` in it.  Then an isotopy in the tubes of the handles carries thin bands to
bands that run straight through all tubes, with given slopes.  The number of rays in the tube of `φ`
is the number of crossings of the cores with a sphere in this tube, and the parts of the bands there
come from the tube of radius `2`. -/
theorem exists_runsStraight_feet {R : Region} {m : ℝ} (hR : HasWideFeet R m) {ε : AttachingMap → ℝ}
    (hε : ∀ φ ∈ R.feet, ε φ ^ 2 = 1)
    (hfoot : ∀ φ ∈ R.feet, (∀ e v, ‖v‖ < 2 ^ m → (φ e v ∈ R.carrier ↔ 0 < ε φ * v 2)) ∨
      ∀ e v, ‖v‖ < 2 ^ m → φ e v ∈ R.carrier) {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front}
    (hb : IsBandFamily (𝓡 3) b) {ρ : ℝ} (hρ : 2 ≤ ρ) (hρm : ρ < 2 ^ m) {a : ∀ k, Fin k → ℝ}
    (ha : ∀ k, Injective (a k)) :
    ∃ (w : ℝ) (g : R.Front → R.Front), 0 < w ∧ w ≤ 1 ∧
      IsIsotopyEnd (𝓡 3) (⋃ φ ∈ R.feet, tube R φ (Metric.ball 0 (2 ^ m))) g ∧
      ∀ φ ∈ R.feet, (∀ y ∈ bandSet (thinBand w b), g y ∈ tube R φ (Metric.closedBall 0 ρ) →
          y ∈ tube R φ (Metric.ball 0 2)) ∧
        ∃ r ∈ Ioo (1 / 2 : ℝ) 2, RunsStraight R φ (fun i q => g (thinBand w b i q)) (ε φ)
          (a (sphereCrossings R φ b r).ncard) w ρ := by
  have : Nonempty (R.Front → R.Front) := ⟨id⟩
  choose! W G hW0 hW1 hG hGb r hr h using fun φ hφ =>
    exists_runsStraight hR hφ (hε φ hφ) (hfoot φ hφ) hb hρ hρm ha
  have hd : R.feet.PairwiseDisjoint fun φ => tube R φ (Metric.ball 0 (2 ^ m)) :=
    fun φ hφ ψ hψ hne => disjoint_left.2 fun y hy hy' => hne (eq_of_mem_tube hR hφ hψ hy hy')
  obtain ⟨F, hF, hFG⟩ := exists_isIsotopyEnd_biUnion R.isFeet.finite hd hG
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), (∀ φ ∈ R.feet, w ∈ Ioc 0 (W φ)) ∧ w ∈ Ioc (0 : ℝ) 1 :=
    ((eventually_all_finite R.isFeet.finite).2 fun φ hφ => Ioc_mem_nhdsGT (hW0 φ hφ)).and
      (Ioc_mem_nhdsGT one_pos)
  obtain ⟨w, hwW, hw, hw1⟩ := hev.exists
  have hFy : ∀ φ ∈ R.feet, ∀ y ∈ tube R φ (Metric.ball 0 (2 ^ m)), ∀ x, F x = y ↔ G φ x = y := by
    intro φ hφ y hy x
    constructor <;> intro hx
    · rw [← hFG φ hφ (((hG φ hφ).mem_iff_of_eqOn hF.injective (hFG φ hφ)).1 (hx ▸ hy)), hx]
    · rw [hFG φ hφ ((hG φ hφ).mem_iff.1 (hx ▸ hy)), hx]
  have ht' : ∀ φ ∈ R.feet, ∀ t : ℝ, |t| ≤ 1 → |w / W φ * t| ≤ 1 := fun φ hφ t ht => by
    rw [abs_mul, abs_of_pos (div_pos hw (hW0 φ hφ))]
    exact mul_le_one₀ ((div_le_one (hW0 φ hφ)).2 (hwW φ hφ).2) (abs_nonneg t) ht
  have e1 : ∀ φ ∈ R.feet, ∀ t : ℝ, W φ * (w / W φ * t) = w * t := fun φ hφ t => by
    rw [← mul_assoc, mul_div_cancel₀ _ (hW0 φ hφ).ne']
  refine ⟨w, F, hw, hw1, hF, fun φ hφ => ⟨?_, r φ, hr φ hφ, fun e v hv1 hv h' t ht => ?_⟩⟩
  · rintro _ ⟨i, s, t, ht, rfl⟩ hy
    refine hGb φ hφ _ ⟨i, s, w / W φ * t, ht' φ hφ t ht, ?_⟩ ?_
    · rw [thinBand_apply, thinBand_apply, e1 φ hφ]
    · obtain ⟨e, v, hv, h', e'⟩ := hy
      exact ⟨e, v, hv, h', ((hFy φ hφ _ ⟨e, v,
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans_lt hρm), h', rfl⟩ _).1
          e'.symm).symm⟩
  have h2 := h φ hφ e v hv1 hv h' _ (ht' φ hφ t ht)
  simp only [thinBand_apply, e1 φ hφ] at h2
  simp only [hFy φ hφ _ ⟨e, v, mem_ball_zero_iff.2 (hv.trans hρm), h', rfl⟩, thinBand_apply]
  exact h2

variable {s t m : ℕ} {W : Handlebody s t}

/-- The handles of a relative 2-handlebody with standard 1-handles. -/
theorem exists_eq_standardFoot
    (hW : W.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)}) {φ : AttachingMap}
    (hφ : φ ∈ W.region.feet) : ∃ i z, φ = standardFoot i z ∧
      (i < s ∧ z = 0 ∨ s ≤ i ∧ z = 1 / 2 ∨ i < t ∧ z = W.height) := by
  obtain (⟨i, hi, rfl⟩ | hφ) | ⟨i, hi, rfl⟩ := hφ
  · exact ⟨i, 0, rfl, Or.inl ⟨hi, rfl⟩⟩
  · rw [hW] at hφ
    obtain ⟨i, -, rfl⟩ := hφ
    exact ⟨s + i, 1 / 2, rfl, Or.inr (Or.inl ⟨Nat.le_add_right s i, rfl⟩)⟩
  · exact ⟨i, _, rfl, Or.inr (Or.inr ⟨hi, rfl⟩)⟩

/-- The balls of radius `4` in standard feet are disjoint and embedded. -/
theorem hasWideFeet_standard (hW : W.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)})
    (hh : 3 / 2 ≤ W.height) : HasWideFeet W.region 2 := by
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  refine ⟨one_le_two, fun φ hφ ψ hψ b c v w hv hw e => ?_, fun φ hφ b v _ => ?_⟩
  · rw [h4] at hv hw
    obtain ⟨i, z, rfl, hz⟩ := exists_eq_standardFoot hW hφ
    obtain ⟨j, z', rfl, hz'⟩ := exists_eq_standardFoot hW hψ
    have hv' : ∀ l, |v l| < 4 := fun l => (PiLp.norm_apply_le v l).trans_lt hv
    have hw' : ∀ l, |w l| < 4 := fun l => (PiLp.norm_apply_le w l).trans_lt hw
    obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (hv' 0).le (hw' 0)
      (congrArg (fun p : Space => p 0) e)
    have h2 : z + v 2 / 8 = z' + w 2 / 8 := by
      rw [← standardFoot_apply_two i z b, e, standardFoot_apply_two]
    have h3 := abs_lt.1 (hv' 2)
    have h4 := abs_lt.1 (hw' 2)
    have hzz : z = z' := by
      rcases hz with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        rcases hz' with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> first | rfl | omega | linarith
    subst hzz
    exact ⟨rfl, rfl, standardFoot_injective i z b e⟩
  · obtain ⟨i, z, rfl, -⟩ := exists_eq_standardFoot hW hφ
    rw [fderiv_standardFoot]
    refine (((footLinear b).toContinuousLinearMap).toContinuousLinearEquivOfDetNeZero ?_).bijective
    rw [LinearMap.det_toContinuousLinearMap, det_footLinear]
    cases b <;> norm_num

open Classical in
/-- **Fans at standard feet.**  Let the framed link of a relative 2-handlebody with standard
1-handles consist of the bands `b`.  An isotopy carries thin bands to bands that run straight
through the tubes of all 1-handles, with the slopes of the legs of the standard form.  The number of
rays in the tube of `φ` is the number of crossings of the cores of `b` with a sphere in this tube,
and the parts of the bands there come from the tube of radius `2`. -/
theorem exists_runsStraight_standard
    (hW : W.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)}) (hh : 3 / 2 ≤ W.height)
    {n : ℕ} {b : Fin n → ℝ × ℝ → W.region.Front} (hb : IsBandFamily (𝓡 3) b)
    (hL : (W.link : Set W.region.Front) = bandSet b) :
    ∃ (w : ℝ) (g : W.region.Front → W.region.Front) (k : AttachingMap → ℕ)
      (L : FramedLink (𝓡 3) W.region.Front), 0 < w ∧ w ≤ 1 ∧ IsIsotopyEnd (𝓡 3) univ g ∧
      IsBandFamily (𝓡 3) (fun i q => g (thinBand w b i q)) ∧
      (L : Set W.region.Front) = bandSet (fun i q => g (thinBand w b i q)) ∧ W.link.IsotopicB L ∧
      ∀ φ ∈ W.region.feet, RunsStraight W.region φ (fun i q => g (thinBand w b i q))
          (if φ ∈ standardFeet t W.height then -1 else 1)
          (fun j : Fin (k φ) => 8 / 3 * offset (k φ) j) w (7 / 2) ∧
        (∃ r ∈ Ioo (1 / 2 : ℝ) 2, k φ = (sphereCrossings W.region φ b r).ncard) ∧
        ∀ y ∈ bandSet (thinBand w b), g y ∈ tube W.region φ (Metric.closedBall 0 (7 / 2)) →
          y ∈ tube W.region φ (Metric.ball 0 2) := by
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  have ha : ∀ k, Injective fun j : Fin k => 8 / 3 * offset k j := fun k i j e => by
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [offset] at e
    field_simp at e
    have h2 : (i : ℝ) = j := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  have hfoot : ∀ φ ∈ W.region.feet, (∀ e v, ‖v‖ < 2 ^ (2 : ℝ) → (φ e v ∈ W.region.carrier ↔
      0 < (if φ ∈ standardFeet t W.height then -1 else 1) * v 2)) ∨
        ∀ e v, ‖v‖ < 2 ^ (2 : ℝ) → φ e v ∈ W.region.carrier := fun φ hφ => by
    have hmem : ∀ i z e v, standardFoot i z e v ∈ W.region.carrier ↔
        0 < z + v 2 / 8 ∧ z + v 2 / 8 < W.height := fun i z e v => by
      rw [← standardFoot_apply_two i z e v]
      rfl
    have hv' : ∀ v : Space, ‖v‖ < 2 ^ (2 : ℝ) → -4 < v 2 ∧ v 2 < 4 := fun v hv =>
      abs_lt.1 ((PiLp.norm_apply_le v 2).trans_lt (hv.trans_eq h4))
    by_cases hc : φ ∈ standardFeet t W.height
    · obtain ⟨i, hi, rfl⟩ := id hc
      refine Or.inl fun e v hv => ?_
      obtain ⟨h1, h2⟩ := hv' v hv
      rw [hmem, if_pos hc]
      constructor <;> intro h
      · linarith [h.2]
      · constructor <;> linarith
    · obtain ⟨i, z, rfl, ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := exists_eq_standardFoot hW hφ
      · refine Or.inl fun e v hv => ?_
        obtain ⟨h1, h2⟩ := hv' v hv
        rw [hmem, if_neg hc]
        constructor <;> intro h
        · linarith [h.1]
        · constructor <;> linarith
      · refine Or.inr fun e v hv => ?_
        obtain ⟨h1, h2⟩ := hv' v hv
        rw [hmem]
        constructor <;> linarith
      · exact (hc ⟨i, h, rfl⟩).elim
  obtain ⟨w, g, hw, hw1, hg, h⟩ := exists_runsStraight_feet (hasWideFeet_standard hW hh)
    (ε := fun φ => if φ ∈ standardFeet t W.height then -1 else 1)
    (fun φ _ => by split_ifs <;> norm_num) hfoot hb (ρ := 7 / 2) (by norm_num)
    (by rw [h4]; norm_num) ha
  obtain ⟨hb', L, hL', hLL'⟩ := exists_isotopicB_thinBand hg hb hL hw hw1
  choose! hgb r hr h using h
  exact ⟨w, g, fun φ => (sphereCrossings W.region φ b (r φ)).ncard, L, hw, hw1,
    hg.mono (subset_univ _), hb', hL', hLL',
    fun φ hφ => ⟨h φ hφ, ⟨r φ, hr φ hφ, rfl⟩, hgb φ hφ⟩⟩

end FurtherNotions.KirbyFullness

end
