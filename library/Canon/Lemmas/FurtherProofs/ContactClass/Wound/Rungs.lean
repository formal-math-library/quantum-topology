/-
Lemmas only: the values of a function along a radius that the wound longitude crosses.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Bump
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Radius

/-!
# The rungs of a radius

Just below the angle `s₀` of the longitude there is a radius of the band of the meridian without
lower circles.  The longitude that winds `n` times forth and back passes it `n` times falling and
`n` times returning.  So a function that is constant on the regions has `n + 1` values there beside
either part of the longitude, which change by its jumps, with the last ones equal.  Those beside
the returning part are the values on the radius of the longitude.

## Main definitions

* `FloerAnalysis.Surgery.rung`: turns between the passages.
* `FloerAnalysis.Surgery.WindingFrame.IsGap`: the radius.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsGap.fall_step`, `return_step`: the changes.
* `FloerAnalysis.Surgery.WindingFrame.IsGap.top_eq`: the last values.
* `FloerAnalysis.Surgery.WindingFrame.IsGap.bumpPoint_eq`: the radius of the longitude.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- Turns between the passages of a radius: `ε / 2` before the first one, `m - 1 / 2` after `m`. -/
def rung (ε : ℝ) : ℕ → ℝ
  | 0 => ε / 2
  | m + 1 => m + 1 / 2

section Rungs

variable {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
include hε

/-- The rungs lie between the passages. -/
theorem rung_mem (m : ℕ) : rung ε m ∈ Ioo (m - 1 + ε) (m + ε) := by
  obtain ⟨h0, h1⟩ := hε
  cases m <;> constructor <;> simp only [rung] <;> push_cast <;> linarith

/-- Both heights have them. -/
theorem rung_mem_Ioo {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) : rung ε m ∈ Ioo (0 : ℝ) n := by
  obtain ⟨h0, h1⟩ := hε
  cases m with
  | zero =>
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    constructor <;> simp only [rung] <;> linarith
  | succ m =>
    have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    constructor <;> simp only [rung] <;> linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Both heights have the passages. -/
theorem add_mem_Ioo {n m : ℕ} (hm : m < n) : m + ε ∈ Ioo (0 : ℝ) n := by
  have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m, hε.1, hε.2]

end Rungs

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- A part `ε` of a turn, less than a half, such that no lower circle is in the band of the
meridian at the angles between `s₀ - 2 π ε` and `s₀`. -/
def IsGap (ε : ℝ) : Prop :=
  ε ∈ Ioo 0 (1 / 2) ∧ ∀ i, ∀ s ∈ Icc (F.s₀ - 2 * π * ε) F.s₀, s ∉ F.level F.μ i

/-- Small parts of a turn have no lower circle. -/
theorem exists_isGap [RiemannSurface S] : ∃ ε, F.IsGap ε := by
  have hAc : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hc : Continuous fun ε : ℝ => F.band F.μ (F.s₀ - 2 * π * ε, 0) :=
    (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually
    (hAc.isOpen_compl.mem_nhds (show F.band F.μ (F.s₀ - 2 * π * 0, 0) ∉ circleSet F.lower by
      rw [mul_zero, sub_zero]; exact F.notMem_lower (by simp))))
  refine ⟨min (η / 2) (1 / 4), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun i s hs hi => ?_⟩
  have hπ := Real.two_pi_pos
  have he : s = F.s₀ - 2 * π * ((F.s₀ - s) / (2 * π)) := by field_simp; ring
  refine h (y := (F.s₀ - s) / (2 * π)) ?_ (mem_iUnion.2 ⟨i, ?_⟩)
  · rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hs.2]) hπ.le),
      div_lt_iff₀ hπ]
    have := min_le_left (η / 2) (1 / 4)
    nlinarith [hs.1]
  · rw [← he]
    exact ((F.isRadial F.μ).mem_iff i (s, 0) (by simp)).2 hi

variable {F} [RiemannSurface S] {δ : ℝ} {f : ℝ → ℝ}

/-- **Across the shifted longitude on a piece of a radius** that meets the three families there
only. -/
theorem sub_eq_of_radius_piece (hf : IsShift δ f) {g : S → ℤ}
    (hg : ContinuousOn g (circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core)ᶜ)
    {q t t₁ t₂ : ℝ} (h₁ : t₁ < t) (h₂ : t < t₂) (h0 : 0 < t₁) (h1 : t₂ < 1) {k : ℤ}
    (hq : q = F.s₀ + f t + k * (2 * π)) (hlow : ∀ i, q ∉ F.level F.μ i)
    (hoff : ∀ x ∈ Icc t₁ t₂, x ≠ t → F.band F.μ (q, x) ∉ circleSet (F.wound f)) {N : ℤ}
    (hN : HasJump g (F.wound f F.μ) t N) :
    (0 < deriv f t → g (F.band F.μ (q, t₂)) - g (F.band F.μ (q, t₁)) = N) ∧
      (deriv f t < 0 → g (F.band F.μ (q, t₂)) - g (F.band F.μ (q, t₁)) = -N) := by
  set C := circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core with hC
  have hw := F.isCurveFamily_wound hf
  have hAc : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hBc : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite F.isCurveFamily_core.isClosed_range
  have hWc : IsClosed (circleSet (F.wound f)) := isClosed_iUnion_of_finite hw.isClosed_range
  have habs : ∀ {x}, x ∈ Icc t₁ t₂ → |x| < 1 := fun hx =>
    abs_lt.2 ⟨(lt_of_le_of_lt (by norm_num) h0).trans_le hx.1, by linarith [hx.2]⟩
  have hoth : ∀ x ∈ Icc t₁ t₂, F.band F.μ (q, x) ∉ circleSet F.lower ∪ circleSet F.core := by
    rintro x hx (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hlow i (((F.isRadial F.μ).mem_iff i (q, x) (habs hx)).1 hi)
    · exact F.band_notMem_core (p := (q, x)) (habs hx) (by dsimp only; exact (h0.trans_le hx.1).ne')
        h
  have hoff' : ∀ x ∈ Icc t₁ t₂, x ≠ t → F.band F.μ (q, x) ∉ C := by
    rintro x hx hxt ((h | h) | h)
    exacts [hoth x hx (Or.inl h), hoff x hx hxt h, hoth x hx (Or.inr h)]
  have hconst : ∀ a b : ℝ, t ∉ uIcc a b → uIcc a b ⊆ Icc t₁ t₂ →
      g (F.band F.μ (q, a)) = g (F.band F.μ (q, b)) := fun a b hab hs =>
    eq_of_continuousOn_of_isPreconnected hg (isPreconnected_uIcc.image _
      (((F.isBand F.μ).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn))
      (by rintro _ ⟨x, hx, rfl⟩; exact hoff' x (hs hx) fun h => hab (h ▸ hx))
      ⟨a, left_mem_uIcc, rfl⟩ ⟨b, right_mem_uIcc, rfl⟩
  set τ := min (t - t₁) (t₂ - t)
  have hτ : 0 < τ := lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)
  have hτ₁ : τ ≤ t - t₁ := min_le_left _ _
  have hτ₂ : τ ≤ t₂ - t := min_le_right _ _
  have hper : ∀ x, F.band F.μ (F.s₀ + f t, x) = F.band F.μ (q, x) := fun x => by
    rw [hq, (F.isBand _).periodic_int]
  have ht : t ∈ Icc t₁ t₂ := ⟨h₁.le, h₂.le⟩
  have key := F.sub_eq_of_radius hf (C := C)
    (C' := (⋃ j ∈ {j | j ≠ F.μ}, range (F.wound f j)) ∪ (circleSet F.lower ∪ circleSet F.core))
    ((hAc.union hWc).union hBc)
    (((Set.toFinite _).isClosed_biUnion fun j _ => hw.isClosed_range j).union (hAc.union hBc))
    (by
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        rcases eq_or_ne j F.μ with rfl | hjk
        exacts [Or.inl hj, Or.inr (Or.inl (mem_biUnion hjk hj))]
      · exact Or.inr (Or.inr (Or.inr hx)))
    (fun u hu v hv => eq_of_continuousOn_of_isPreconnected hg
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hv
      (mem_connectedComponentIn hu)) (habs ht) hN (by
      rintro (h | h)
      · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
        rw [← F.wound_self_exp f (habs ht)] at h
        exact disjoint_left.1 (hw.disjoint hj) h (mem_range_self _)
      · exact hoth t ht (hper t ▸ h)) hτ fun u hu hu0 => by
      rw [hper]
      exact hoff' _ ⟨by linarith [hu.1], le_sub_iff_add_le'.1 (hu.2.trans hτ₂)⟩ (by simpa using hu0)
  rw [hper, hper] at key
  have e₁ : g (F.band F.μ (q, t₁)) = g (F.band F.μ (q, t - τ)) :=
    hconst _ _ (fun h => by
      rw [uIcc_of_le (le_sub_comm.1 hτ₁)] at h
      exact h.2.not_gt (sub_lt_self _ hτ)) (by
      rw [uIcc_of_le (le_sub_comm.1 hτ₁)]
      exact Icc_subset_Icc le_rfl (by linarith))
  have e₂ : g (F.band F.μ (q, t₂)) = g (F.band F.μ (q, t + τ)) :=
    hconst _ _ (fun h => by
      rw [uIcc_of_ge (le_sub_iff_add_le'.1 hτ₂)] at h
      exact h.1.not_gt (lt_add_of_pos_right _ hτ)) (by
      rw [uIcc_of_ge (le_sub_iff_add_le'.1 hτ₂)]
      exact Icc_subset_Icc (le_add_of_le_of_nonneg h₁.le hτ.le) le_rfl)
  rwa [e₁, e₂]

section Ladder

omit [RiemannSurface S] in
/-- The turns at a point of the strip on the wound family. -/
theorem exists_turns_of_mem_wound {n : ℕ} {ε t : ℝ} (ht : |t| < 1)
    (h : F.band F.μ (F.s₀ - 2 * π * ε, t) ∈ circleSet (F.wound (bumpShift n))) :
    ∃ m : ℤ, bumpTurns n t = m + ε := by
  obtain ⟨k, hk⟩ := (F.band_mem_wound_iff (isShift_bumpShift n)
    (p := (F.s₀ - 2 * π * ε, t)) ht).1 h
  simp only [bumpShift] at hk
  exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩

variable {n : ℕ} {ε : ℝ} (hε : F.IsGap ε)
include hε

omit [RiemannSurface S] in
/-- Above the core the radius is off the lower circles and the cores. -/
theorem IsGap.notMem {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    F.band F.μ (F.s₀ - 2 * π * ε, t) ∉ circleSet F.lower ∪ circleSet F.core := by
  have ht : |t| < 1 := abs_lt.2 ⟨by linarith, h1⟩
  rintro (h | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hε.2 i _ ⟨le_rfl, sub_le_self _
        (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε.1.1.le)⟩
      (((F.isRadial F.μ).mem_iff i (_, t) ht).1 hi)
  · exact F.band_notMem_core (p := (_, t)) ht h0.ne' h

omit [RiemannSurface S] in
/-- Between two rungs the turns of such a point are those of the passage. -/
theorem IsGap.turns_eq {t : ℝ} (ht : |t| < 1) {m : ℕ}
    (h : F.band F.μ (F.s₀ - 2 * π * ε, t) ∈ circleSet (F.wound (bumpShift n)))
    (h' : bumpTurns n t ∈ Icc (rung ε m) (rung ε (m + 1))) : bumpTurns n t = m + ε := by
  obtain ⟨k, hk⟩ := exists_turns_of_mem_wound ht h
  obtain ⟨h1, -⟩ := rung_mem hε.1 m
  obtain ⟨-, h2⟩ := rung_mem hε.1 (m + 1)
  rw [hk] at h' ⊢
  push_cast at h2
  have h3 : ((m : ℤ) : ℝ) - 1 < k := by push_cast; linarith [h'.1]
  have h4 : (k : ℝ) < (m : ℤ) + 1 := by push_cast; linarith [h'.2]
  have h3' : (m : ℤ) - 1 < k := by exact_mod_cast h3
  have h4' : k < (m : ℤ) + 1 := by exact_mod_cast h4
  rw [show k = m by omega, Int.cast_natCast]

variable {g : S → ℤ} (hg : ContinuousOn g
  (circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)ᶜ)
include hg

/-- **A passage of the falling longitude.** -/
theorem IsGap.fall_step {m : ℕ} (hm : m < n) {N : ℤ}
    (hN : HasJump g (F.wound (bumpShift n) F.μ) (fallHeight n (m + ε)) N) :
    g (F.band F.μ (F.s₀ - 2 * π * ε, fallHeight n (rung ε (m + 1)))) =
      g (F.band F.μ (F.s₀ - 2 * π * ε, fallHeight n (rung ε m))) - N := by
  have hn : 0 < n := by omega
  obtain ⟨ht₁, hv₁⟩ := fallHeight_spec (rung_mem_Ioo hε.1 hn hm.le)
  obtain ⟨ht₂, hv₂⟩ := fallHeight_spec (rung_mem_Ioo hε.1 hn hm)
  obtain ⟨ht, hv⟩ := fallHeight_spec (add_mem_Ioo hε.1 hm)
  have hmono := strictMonoOn_bumpTurns hn
  have hI : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) (1 / 2) → x ∈ Icc (0 : ℝ) (1 / 2) :=
    fun hx => Ioo_subset_Icc_self hx
  have h1 := (rung_mem hε.1 m).2
  have h2 := (rung_mem hε.1 (m + 1)).1
  push_cast at h2
  have key := (F.sub_eq_of_radius_piece (isShift_bumpShift n) hg (q := F.s₀ - 2 * π * ε)
    (t := fallHeight n (m + ε)) (t₁ := fallHeight n (rung ε m))
    (t₂ := fallHeight n (rung ε (m + 1)))
    ((hmono.lt_iff_lt (hI ht₁) (hI ht)).1 (by rw [hv, hv₁]; exact h1))
    ((hmono.lt_iff_lt (hI ht) (hI ht₂)).1 (by rw [hv, hv₂]; linarith)) ht₁.1
    (ht₂.2.trans_le (by norm_num)) (k := m) (by rw [bumpShift, hv]; push_cast; ring)
    (fun i => hε.2 i _ ⟨le_rfl, sub_le_self _
        (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε.1.1.le)⟩) (fun x hx hxt h => hxt ?_)
    hN).2 ?_
  · linarith
  · have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht₁.1.le.trans hx.1, by linarith [hx.2, ht₂.2]⟩
    refine hmono.injOn hx' (hI ht) ((hε.turns_eq (abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hx'.1,
      by linarith [hx'.2]⟩) h ⟨?_, ?_⟩).trans hv.symm)
    · rw [← hv₁]
      exact (hmono.le_iff_le (hI ht₁) hx').2 hx.1
    · rw [← hv₂]
      exact (hmono.le_iff_le hx' (hI ht₂)).2 hx.2
  · rw [deriv_bumpShift]
    nlinarith [deriv_bumpTurns_pos hn ht, Real.two_pi_pos]

/-- **A passage of the returning longitude.** -/
theorem IsGap.return_step {m : ℕ} (hm : m < n) {N : ℤ}
    (hN : HasJump g (F.wound (bumpShift n) F.μ) (returnHeight n (m + ε)) N) :
    g (F.band F.μ (F.s₀ - 2 * π * ε, returnHeight n (rung ε (m + 1)))) =
      g (F.band F.μ (F.s₀ - 2 * π * ε, returnHeight n (rung ε m))) - N := by
  have hn : 0 < n := by omega
  obtain ⟨ht₁, hv₁⟩ := returnHeight_spec (rung_mem_Ioo hε.1 hn hm.le)
  obtain ⟨ht₂, hv₂⟩ := returnHeight_spec (rung_mem_Ioo hε.1 hn hm)
  obtain ⟨ht, hv⟩ := returnHeight_spec (add_mem_Ioo hε.1 hm)
  have hanti := strictAntiOn_bumpTurns hn
  have hI : ∀ {x : ℝ}, x ∈ Ioo (1 / 2 : ℝ) (7 / 8) → x ∈ Icc (1 / 2 : ℝ) (7 / 8) :=
    fun hx => Ioo_subset_Icc_self hx
  have h1 := (rung_mem hε.1 m).2
  have h2 := (rung_mem hε.1 (m + 1)).1
  push_cast at h2
  have key := (F.sub_eq_of_radius_piece (isShift_bumpShift n) hg (q := F.s₀ - 2 * π * ε)
    (t := returnHeight n (m + ε)) (t₁ := returnHeight n (rung ε (m + 1)))
    (t₂ := returnHeight n (rung ε m))
    ((hanti.lt_iff_gt (hI ht) (hI ht₂)).1 (by rw [hv, hv₂]; linarith))
    ((hanti.lt_iff_gt (hI ht₁) (hI ht)).1 (by rw [hv, hv₁]; linarith)) (by linarith [ht₂.1])
    (ht₁.2.trans_le (by norm_num)) (k := m) (by rw [bumpShift, hv]; push_cast; ring)
    (fun i => hε.2 i _ ⟨le_rfl, by nlinarith [hε.1.1, Real.pi_pos]⟩) (fun x hx hxt h => hxt ?_)
    hN).1 ?_
  · linarith
  · have hx' : x ∈ Icc (1 / 2 : ℝ) (7 / 8) := ⟨ht₂.1.le.trans hx.1, hx.2.trans ht₁.2.le⟩
    refine hanti.injOn hx' (hI ht) ((hε.turns_eq (abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hx'.1,
      by linarith [hx'.2]⟩) h ⟨?_, ?_⟩).trans hv.symm)
    · rw [← hv₁]
      exact (hanti.le_iff_ge (hI ht₁) hx').2 hx.2
    · rw [← hv₂]
      exact (hanti.le_iff_ge hx' (hI ht₂)).2 hx.1
  · rw [deriv_bumpShift]
    nlinarith [deriv_bumpTurns_neg hn ht, Real.two_pi_pos]

omit [RiemannSurface S] in
/-- **The turning point.**  The last rungs of the two parts are in one region. -/
theorem IsGap.top_eq (hn : 0 < n) :
    g (F.band F.μ (F.s₀ - 2 * π * ε, fallHeight n (rung ε n))) =
      g (F.band F.μ (F.s₀ - 2 * π * ε, returnHeight n (rung ε n))) := by
  obtain ⟨ht₁, hv₁⟩ := fallHeight_spec (rung_mem_Ioo hε.1 hn le_rfl)
  obtain ⟨ht₂, hv₂⟩ := returnHeight_spec (rung_mem_Ioo hε.1 hn le_rfl)
  refine eq_of_continuousOn_of_isPreconnected hg (isPreconnected_Icc.image
    (fun x => F.band F.μ (F.s₀ - 2 * π * ε, x)) (((F.isBand F.μ).contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn)) ?_
    ⟨_, left_mem_Icc.2 (ht₁.2.trans ht₂.1).le, rfl⟩ ⟨_, right_mem_Icc.2 (ht₁.2.trans ht₂.1).le, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 < x := ht₁.1.trans_le hx.1
  have hx1 : x < 1 := by linarith [hx.2, ht₂.2]
  rintro ((h | h) | h)
  · exact hε.notMem hx0 hx1 (Or.inl h)
  · obtain ⟨k, hk⟩ := exists_turns_of_mem_wound (abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hx0, hx1⟩) h
    have h1 : rung ε n ≤ bumpTurns n x := by
      rcases le_total x (1 / 2) with hx2 | hx2
      · rw [← hv₁]
        exact (strictMonoOn_bumpTurns hn).monotoneOn (Ioo_subset_Icc_self ht₁)
          ⟨by linarith [hx.1, ht₁.1], hx2⟩ hx.1
      · rw [← hv₂]
        exact (strictAntiOn_bumpTurns hn).antitoneOn ⟨hx2, by linarith [hx.2, ht₂.2]⟩
          (Ioo_subset_Icc_self ht₂) hx.2
    have h2 := (rung_mem hε.1 n).1
    have h3 := (bumpTurns_mem n x).2
    rw [hk] at h1 h3
    have h4 : ((n : ℤ) : ℝ) - 1 < k := by push_cast; linarith
    have h5 : (k : ℝ) < (n : ℤ) := by push_cast; exact (lt_add_of_pos_right _ hε.1.1).trans_le h3
    have h4' : (n : ℤ) - 1 < k := by exact_mod_cast h4
    have h5' : k < (n : ℤ) := by exact_mod_cast h5
    omega
  · exact hε.notMem hx0 hx1 (Or.inr h)

omit [RiemannSurface S] in
/-- **The rungs and the points on the radius of the longitude** are in one region. -/
theorem IsGap.bumpPoint_eq {m : ℕ} (hm : m < n) :
    g (F.bumpPoint n m) =
      g (F.band F.μ (F.s₀ - 2 * π * ε, returnHeight n (rung ε (m + 1)))) := by
  obtain ⟨ht, hv⟩ := bumpPoint_height hm
  have hπ := Real.pi_pos
  have hle : F.s₀ - 2 * π * ε ≤ F.s₀ := by nlinarith [hε.1.1]
  refine eq_of_continuousOn_of_isPreconnected hg (isPreconnected_Icc.image
    (fun s => F.band F.μ (s, returnHeight n (m + 1 / 2)))
      (((F.isBand F.μ).contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn)) ?_
    ⟨_, right_mem_Icc.2 hle, rfl⟩ ⟨_, left_mem_Icc.2 hle, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  have ht1 : |returnHeight n (m + 1 / 2)| < 1 := abs_lt.2
      ⟨lt_of_le_of_lt (by norm_num) ht.1, by linarith [ht.2]⟩
  rintro ((h | h) | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hε.2 i _ hs (((F.isRadial F.μ).mem_iff i (s, _) ht1).1 hi)
  · obtain ⟨k, hk⟩ := (F.band_mem_wound_iff (isShift_bumpShift n)
      (p := (s, returnHeight n (m + 1 / 2))) ht1).1 h
    simp only [bumpShift, hv] at hk
    have h1 : (k : ℝ) < m + 1 := by nlinarith [hs.2]
    have h2 : (m : ℝ) < k := by nlinarith [hs.1, hε.1.2]
    have h1' : k < (m : ℤ) + 1 := by exact_mod_cast h1
    have h2' : (m : ℤ) < k := by exact_mod_cast h2
    omega
  · exact F.band_notMem_core (p := (s, _)) ht1 (one_half_pos.trans ht.1).ne' h

end Ladder

end WindingFrame

end FloerAnalysis.Surgery

end
