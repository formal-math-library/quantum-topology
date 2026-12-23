/-
The part of a cylinder between two graphs.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parts of cylinders between graphs

The product of the line with a space may be read as the part of itself between the graphs of two
functions, in such a way that the ends are those of necks along the graphs.

## Main results

* `FurtherProofs.InstantonKnot.Join.isOpenEmbedding_time`: maps which change only the time.
* `FurtherProofs.InstantonKnot.Join.exists_time_between`: the times between two graphs.
-/

open scoped ContDiff Topology
open Set Filter Topology

namespace FurtherProofs.InstantonKnot.Join

open Real (smoothTransition)

/-- An increasing function which is one increasing function up to `a` and another one from `a + 1`
on. -/
private theorem exists_glue {f g : ℝ → ℝ} {a : ℝ} (hf : ∀ t ≤ a + 1, ContDiffAt ℝ ∞ f t)
    (hg : ∀ t ≥ a, ContDiffAt ℝ ∞ g t) (hf' : ∀ t ≤ a + 1, 0 < deriv f t)
    (hg' : ∀ t ≥ a, 0 < deriv g t) (hfg : ∀ t ∈ Icc a (a + 1), f t ≤ g t) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, 0 < deriv u t) ∧ (∀ t ≤ a, u t = f t) ∧
      ∀ t ≥ a + 1, u t = g t := by
  let u (t : ℝ) : ℝ := f t + smoothTransition (t - a) * (g t - f t)
  have h0 (t : ℝ) (ht : t ≤ a) : u t = f t := by
    simp [u, smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
  have h1 (t : ℝ) (ht : a + 1 ≤ t) : u t = g t := by
    simp [u, smoothTransition.one_of_one_le (le_sub_iff_add_le'.2 ht)]
  have h2 {t : ℝ} (ht : t < a) : u =ᶠ[𝓝 t] f := by
    filter_upwards [Iio_mem_nhds ht] with s hs using h0 s (mem_Iio.1 hs).le
  have h3 {t : ℝ} (ht : a + 1 < t) : u =ᶠ[𝓝 t] g := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using h1 s (mem_Ioi.1 hs).le
  have h4 : ContDiff ℝ ∞ fun t => smoothTransition (t - a) :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨u, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, h0, h1⟩
  · rcases lt_or_ge t a with ht | ht
    · exact (hf t (by linarith)).congr_of_eventuallyEq (h2 ht)
    rcases le_or_gt t (a + 1) with ht' | ht'
    · exact (hf t ht').add (h4.contDiffAt.mul ((hg t ht).sub (hf t ht')))
    · exact (hg t ht).congr_of_eventuallyEq (h3 ht')
  · rcases lt_or_ge t a with ht | ht
    · rw [(h2 ht).deriv_eq]
      exact hf' t (by linarith)
    rcases le_or_gt t (a + 1) with ht' | ht'
    · have h5 := ((hf t ht').differentiableAt (by simp)).hasDerivAt
      have h6 := ((hg t ht).differentiableAt (by simp)).hasDerivAt
      have h7 := (h4.differentiable (by simp) t).hasDerivAt
      have h8 : deriv u t = _ := (h5.add (h7.mul (h6.sub h5))).deriv
      rw [h8, Pi.sub_apply]
      have h9 : 0 ≤ deriv (fun t => smoothTransition (t - a)) t :=
        (smoothTransition.monotone.comp fun _ _ h => sub_le_sub_right h a).deriv_nonneg
      have h10 := mul_nonneg h9 (sub_nonneg.2 (hfg t ⟨ht, ht'⟩))
      have h11 := smoothTransition.nonneg (t - a)
      have h12 := smoothTransition.le_one (t - a)
      have h13 := hf' t ht'
      have h14 := hg' t ht
      rcases h12.eq_or_lt with h15 | h15
      · rw [h15]
        linarith
      · nlinarith [mul_pos (sub_pos.2 h15) h13, mul_nonneg h11 h14.le]
    · rw [(h3 ht').deriv_eq]
      exact hg' t ht

/-- The line as an interval of length `w`, with ends which are given far out. -/
private theorem exists_interval {w ε ε' : ℝ} (hw : 0 < w) (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ (u : ℝ → ℝ) (r : ℝ), 1 ≤ r ∧ ContDiff ℝ ∞ u ∧ (∀ t, 0 < deriv u t) ∧
      (∀ t ≤ -r, u t = ε * (1 - t)⁻¹) ∧ ∀ t ≥ r, u t = w - ε' * (1 + t)⁻¹ := by
  obtain ⟨r, hr1, hwr⟩ : ∃ r : ℝ, 1 ≤ r ∧ 4 * (ε + ε') ≤ w * r :=
    ⟨max 1 (4 * (ε + ε') / w), le_max_left _ _, by
      rw [← div_le_iff₀' hw]
      exact le_max_right _ _⟩
  have hd1 {t : ℝ} (ht : t < 1) : HasDerivAt (fun t => ε * (1 - t)⁻¹) (ε * ((1 - t) ^ 2)⁻¹) t := by
    have h1 := (((hasDerivAt_id t).const_sub 1).inv (sub_pos.2 ht).ne').const_mul ε
    simpa using h1
  have hd2 {t : ℝ} (ht : -1 < t) :
      HasDerivAt (fun t => w - ε' * (1 + t)⁻¹) (ε' * ((1 + t) ^ 2)⁻¹) t := by
    have h0 : id t + 1 ≠ 0 := by
      show t + 1 ≠ 0
      linarith
    have h1 := ((((hasDerivAt_id t).add_const 1).inv h0).const_mul ε').const_sub w
    simpa [neg_div, add_comm] using h1
  have hd3 (t : ℝ) : HasDerivAt (fun t => w / 2 + w / (4 * (r + 1)) * t) (w / (4 * (r + 1))) t := by
    simpa using ((hasDerivAt_id t).const_mul (w / (4 * (r + 1)))).const_add (w / 2)
  have hη : 0 < w / (4 * (r + 1)) := by positivity
  have hηr : w / (4 * (r + 1)) * (r + 1) = w / 4 := by field_simp
  have hv := exists_glue (f := fun t => ε * (1 - t)⁻¹) (g := fun t => w / 2 + w / (4 * (r + 1)) * t)
    (a := -(r + 1)) (fun t ht => ?_) (fun t _ => ?_) (fun t ht => ?_) (fun t _ => ?_) fun t ht => ?_
  · obtain ⟨v, hv, hv', hv1, hv2⟩ := hv
    have hu := exists_glue (f := v) (g := fun t => w - ε' * (1 + t)⁻¹) (a := r)
      (fun t _ => hv.contDiffAt) (fun t ht => ?_) (fun t _ => hv' t) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨u, hu, hu', hu1, hu2⟩ := hu
      exact ⟨u, r + 1, by linarith, hu, hu', fun t ht => (hu1 t (by linarith)).trans (hv1 t ht),
        hu2⟩
    · exact contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_fun_id).inv
        (by linarith [show t ≥ r from ht])))
    · rw [(hd2 (by linarith)).deriv]
      have : 0 < 1 + t := by linarith
      positivity
    · rw [hv2 t (by linarith [ht.1])]
      have h1 : ε' * (1 + t)⁻¹ ≤ w / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [ht.1])]
        nlinarith [ht.1]
      linarith [mul_le_mul_of_nonneg_left ht.2 hη.le]
  · exact contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_fun_id).inv
      (by linarith [show t ≤ -(r + 1) + 1 from ht]))
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
  · rw [(hd1 (by linarith)).deriv]
    have : 0 < 1 - t := by linarith
    positivity
  · rwa [(hd3 t).deriv]
  · have h1 : ε * (1 - t)⁻¹ ≤ w / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [ht.2])]
      nlinarith [ht.2]
    linarith [mul_le_mul_of_nonneg_left ht.1 hη.le]

variable {Y : Type*} [TopologicalSpace Y]

/-- **A map which changes only the time**, and increases with it, is a homeomorphism onto an open
set. -/
theorem isOpenEmbedding_time {u : ℝ × Y → ℝ} (hu : Continuous u)
    (hm : ∀ y, StrictMono fun t => u (t, y)) : IsOpenEmbedding fun p : ℝ × Y => (u p, p.2) := by
  refine .of_continuous_injective_isOpenMap (hu.prodMk continuous_snd) ?_ ?_
  · rintro ⟨t, y⟩ ⟨s, z⟩ h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    exact Prod.ext ((hm y).injective h1) rfl
  refine isOpenMap_iff_nhds_le.2 fun ⟨t, y⟩ s hs => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := mem_nhds_prod_iff.1 (mem_map.1 hs)
  obtain ⟨δ, hδ, hδa⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ha
  have h0 (a : ℝ) : Continuous fun q : ℝ × Y => u (a, q.2) :=
    hu.comp (continuous_const.prodMk continuous_snd)
  filter_upwards [continuous_snd.tendsto (u (t, y), y) hb,
    (h0 (t - δ)).continuousAt.eventually_lt continuousAt_fst (hm y (sub_lt_self t hδ)),
    continuousAt_fst.eventually_lt (h0 (t + δ)).continuousAt (hm y (lt_add_of_pos_right t hδ))]
    with q hq h1 h2
  obtain ⟨v, hv, hvq⟩ := intermediate_value_Icc (by linarith)
    ((hu.comp (continuous_id.prodMk continuous_const)).continuousOn (s := Icc (t - δ) (t + δ)))
      ⟨h1.le, h2.le⟩
  have h3 := hab (mk_mem_prod (hδa (Real.closedBall_eq_Icc ▸ hv)) hq)
  rwa [mem_preimage, show u (v, q.2) = q.1 from hvq] at h3

/-- **The part between two graphs.**  The product of the line with a compact space is the part of
itself between the graphs of `h` and `h'`.  Far out the times are those of necks along the
graphs. -/
theorem exists_time_between [CompactSpace Y] {h h' : Y → ℝ} (hh : Continuous h)
    (hh' : Continuous h') (hlt : ∀ y, h y < h' y) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ (f g : ℝ → ℝ) (u : ℝ × Y → ℝ) (r : ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      (∀ p, u p = h p.2 + f p.1 + (h' p.2 - h p.2) * g p.1) ∧
        (∀ p : ℝ × Y, 0 < deriv (fun t => u (t, p.2)) p.1) ∧
          range (fun p : ℝ × Y => (u p, p.2)) = {p | h p.2 < p.1 ∧ p.1 < h' p.2} ∧ 0 ≤ r ∧
            (∀ p, p.1 ≤ -r → u p = h p.2 + ε * (1 - p.1)⁻¹) ∧
              ∀ p, r ≤ p.1 → u p = h' p.2 - ε' * (1 + p.1)⁻¹ := by
  obtain ⟨w, hw, hwh⟩ := isCompact_univ.exists_forall_le' (hh'.sub hh).continuousOn (a := 0)
    fun y _ => sub_pos.2 (hlt y)
  obtain ⟨v, r, hr, hv, hv', hv1, hv2⟩ := exists_interval hw hε hε'
  have hχ : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  let u (p : ℝ × Y) : ℝ := h p.2 + (v p.1 - w * smoothTransition p.1) +
    (h' p.2 - h p.2) * smoothTransition p.1
  have h1 (p : ℝ × Y) (hp : p.1 ≤ -r) : u p = h p.2 + ε * (1 - p.1)⁻¹ := by
    simp [u, smoothTransition.zero_of_nonpos (show p.1 ≤ 0 by linarith), hv1 _ hp]
  have h2 (p : ℝ × Y) (hp : r ≤ p.1) : u p = h' p.2 - ε' * (1 + p.1)⁻¹ := by
    simp only [u, smoothTransition.one_of_one_le (hr.trans hp), hv2 _ hp]
    ring
  have h3 (p : ℝ × Y) : 0 < deriv (fun t => u (t, p.2)) p.1 := by
    have h4 := (hv.differentiable (by simp) p.1).hasDerivAt
    have h5 := (hχ.differentiable (by simp) p.1).hasDerivAt
    have h6 : deriv (fun t => u (t, p.2)) p.1 = _ := (((h4.sub (h5.const_mul w)).const_add
      (h p.2)).add (h5.const_mul (h' p.2 - h p.2))).deriv
    rw [h6]
    have h7 : 0 ≤ deriv smoothTransition p.1 := smoothTransition.monotone.deriv_nonneg
    nlinarith [hv' p.1, mul_nonneg (sub_nonneg.2 (show w ≤ h' p.2 - h p.2 from hwh p.2 trivial)) h7]
  have h4 (y : Y) : StrictMono fun t => u (t, y) := strictMono_of_deriv_pos fun t => h3 (t, y)
  refine ⟨_, _, u, r, hv.sub (contDiff_const.mul hχ), hχ, fun _ => rfl, h3, ?_, by linarith, h1,
    h2⟩
  refine subset_antisymm (range_subset_iff.2 fun ⟨t, y⟩ => ⟨?_, ?_⟩) fun ⟨s, y⟩ ⟨hs, hs'⟩ => ?_
  · have h5 := h4 y (show min t (-r) - 1 < t by linarith [min_le_left t (-r)])
    have h6 : min t (-r) - 1 ≤ -r := by linarith [min_le_right t (-r)]
    refine lt_trans ?_ h5
    show h y < u (_, y)
    rw [h1 _ h6, lt_add_iff_pos_right]
    exact mul_pos hε (inv_pos.2 (by linarith))
  · have h5 := h4 y (show t < max t r + 1 by linarith [le_max_left t r])
    have h6 : r ≤ max t r + 1 := by linarith [le_max_right t r]
    refine h5.trans ?_
    show u (_, y) < h' y
    rw [h2 _ h6, sub_lt_self_iff]
    exact mul_pos hε' (inv_pos.2 (by linarith))
  · have hu : Continuous fun t => u (t, y) := by fun_prop
    have h5 : u (-(r + ε / (s - h y)), y) ≤ s := by
      have h6 : 0 < ε / (s - h y) := div_pos hε (sub_pos.2 hs)
      rw [h1 _ (by linarith), ← le_sub_iff_add_le', ← div_eq_mul_inv, div_le_comm₀ _ (sub_pos.2 hs)]
      all_goals linarith
    have h6 : s ≤ u (r + ε' / (h' y - s), y) := by
      have h7 : 0 < ε' / (h' y - s) := div_pos hε' (sub_pos.2 hs')
      rw [h2 _ (by linarith), le_sub_comm, ← div_eq_mul_inv, div_le_comm₀ _ (sub_pos.2 hs')]
      all_goals linarith
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hu ⟨_, h5⟩ ⟨_, h6⟩
    exact ⟨(t, y), Prod.ext ht rfl⟩

end FurtherProofs.InstantonKnot.Join
