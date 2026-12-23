/-
The times between two graphs, with a part in the middle which stays.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Between

/-!
# Intervals with a fixed middle

The line is read as an interval.  Far out the times are those of necks at its ends, and in the
middle nothing changes.

## Main result

* `FurtherProofs.InstantonKnot.Join.exists_time_fixed`
-/

open scoped ContDiff Topology
open Set Filter

namespace FurtherProofs.InstantonKnot.Join

open Real (smoothTransition)

/-- The line as a short interval, with an end which is given far out. -/
private theorem exists_short {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (f : ℝ → ℝ) (r : ℝ), ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t, f t ∈ Ioo 0 δ) ∧
      ∀ t ≤ -r, f t = ε * (1 - t)⁻¹ := by
  obtain ⟨f, g, u, r, hf, hg, hu, hu0, hur, -, hr, -⟩ := exists_time_between (Y := Unit)
    (h := fun _ => 0) (h' := fun _ => δ) continuous_const continuous_const (fun _ => hδ) hε hε
  refine ⟨fun t => u (t, ()), r, ?_, fun t => hu0 (t, ()), fun t => hur.le ⟨(t, ()), rfl⟩,
    fun t ht => (hr (t, ()) ht).trans (zero_add _)⟩
  simp only [hu]
  exact (contDiff_const.add hf).add (contDiff_const.mul hg)

/-- **The line as an interval** from `a` to `b`.  Far out the times are those of necks at the ends,
and off the ends nothing changes. -/
theorem exists_time_fixed {δ ε ε' : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε' : 0 < ε') (β β' c : ℝ) :
    ∃ (u : ℝ × ℝ × ℝ → ℝ) (r : ℝ), ContDiff ℝ ∞ u ∧ 0 ≤ r ∧
      ∀ a b, -c ≤ a → b ≤ c → a + 2 * δ ≤ b → (∀ t, 0 < deriv (fun t => u (t, a, b)) t) ∧
        range (fun t => u (t, a, b)) = Ioo a b ∧ (∀ t ∈ Icc (a + δ) (b - δ), u (t, a, b) = t) ∧
        (∀ t ≤ -r, u (t - β, a, b) = a + ε * (1 - t)⁻¹) ∧
          ∀ t ≥ r, u (t + β', a, b) = b - ε' * (1 + t)⁻¹ := by
  obtain ⟨f, r, hf, hf', hfδ, hfr⟩ := exists_short (half_pos hδ) hε
  obtain ⟨g, s, hg, hg', hgδ, hgs⟩ := exists_short (half_pos hδ) hε'
  let ρ (t : ℝ) : ℝ := smoothTransition (2 * t / δ - 1)
  have hρ : ContDiff ℝ ∞ ρ := smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)
  have hρ0 {t : ℝ} (ht : t ≤ δ / 2) : ρ t = 0 := smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hδ]
    linarith)
  have hρ1 {t : ℝ} (ht : δ ≤ t) : ρ t = 1 := smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]
    linarith)
  have hρm : Monotone ρ := fun t t' ht => smoothTransition.monotone (by gcongr)
  have hρ' (t x : ℝ) (hx : x < δ / 2) : 0 ≤ deriv ρ t * (t - x) := by
    rcases lt_or_ge t (δ / 2) with ht | ht
    · have h1 : ρ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with t ht using hρ0 (mem_Iio.1 ht).le
      rw [h1.deriv_eq, deriv_const, zero_mul]
    · exact mul_nonneg hρm.deriv_nonneg (by linarith)
  have hρI (t : ℝ) : ρ t ∈ Icc 0 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  let u (p : ℝ × ℝ × ℝ) : ℝ := p.1 + (1 - ρ (p.1 - p.2.1)) * (p.2.1 + f (p.1 + β) - p.1) +
    (1 - ρ (p.2.2 - p.1)) * (p.2.2 - g (β' - p.1) - p.1)
  have hu : ContDiff ℝ ∞ u := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact (h1.add ((contDiff_const.sub (hρ.comp (h1.sub h2))).mul
      ((h2.add (hf.comp (h1.add contDiff_const))).sub h1))).add
        ((contDiff_const.sub (hρ.comp (h3.sub h1))).mul
          ((h3.sub (hg.comp (contDiff_const.sub h1))).sub h1))
  let R : ℝ := max (max r s) 0 + |c| + |β| + |β'|
  have hR : r ≤ R ∧ s ≤ R ∧ 0 ≤ R ∧ c + |β| ≤ R ∧ c + |β'| ≤ R := by
    have h1 := le_max_left (max r s) 0
    have h2 := le_max_right (max r s) 0
    have h3 := le_max_left r s
    have h4 := le_max_right r s
    have h5 := le_abs_self c
    have h6 := abs_nonneg c
    have h7 := abs_nonneg β
    have h8 := abs_nonneg β'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [R] <;> linarith
  obtain ⟨hRr, hRs, hR0, hRβ, hRβ'⟩ := hR
  refine ⟨u, R, hu, hR0, fun a b ha hb hab => ?_⟩
  have hpos {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : 0 < y) : 0 < 1 + (1 - x) * (y - 1) := by
    rcases hx.2.eq_or_lt with rfl | h1
    · norm_num
    · nlinarith [mul_pos (sub_pos.2 h1) hy, hx.1]
  have h0 (t : ℝ) : 0 < deriv (fun t => u (t, a, b)) t := by
    have hd (x : ℝ) : HasDerivAt ρ (deriv ρ x) x := (hρ.differentiable (by simp) x).hasDerivAt
    have h1 := (hd (t - a)).comp_sub_const t a
    have h2 := (hd (b - t)).comp_const_sub b t
    have h3 := (hf.differentiable (by simp) (t + β)).hasDerivAt.comp_add_const t β
    have h4 := (hg.differentiable (by simp) (β' - t)).hasDerivAt.comp_const_sub β' t
    have h5 : deriv (fun t => u (t, a, b)) t = _ := (((hasDerivAt_id t).add
      ((h1.const_sub 1).mul ((h3.const_add a).sub (hasDerivAt_id t)))).add
        ((h2.const_sub 1).mul ((h4.const_sub b).sub (hasDerivAt_id t)))).deriv
    rw [h5]
    have h6 := hρ' (t - a) (f (t + β)) (hfδ _).2
    have h7 := hρ' (b - t) (g (β' - t)) (hgδ _).2
    simp only [id, neg_neg, Pi.sub_apply]
    rcases le_total δ (t - a) with h8 | h8
    · rw [hρ1 h8]
      linarith [hpos (hρI (b - t)) (hg' (β' - t))]
    · rw [hρ1 (show δ ≤ b - t by linarith)]
      linarith [hpos (hρI (t - a)) (hf' (t + β))]
  have hu1 (t : ℝ) (ht : t - a ≤ δ / 2) : u (t, a, b) = a + f (t + β) := by
    simp only [u, hρ0 ht, hρ1 (show δ ≤ b - t by linarith)]
    ring
  have hu2 (t : ℝ) (ht : b - t ≤ δ / 2) : u (t, a, b) = b - g (β' - t) := by
    simp only [u, hρ0 ht, hρ1 (show δ ≤ t - a by linarith)]
    ring
  have hm : StrictMono fun t => u (t, a, b) := strictMono_of_deriv_pos h0
  have hu3 (t : ℝ) (ht : t ≤ -R) : u (t - β, a, b) = a + ε * (1 - t)⁻¹ := by
    rw [hu1 _ (by linarith [neg_abs_le β]), sub_add_cancel, hfr t (by linarith)]
  have hu4 (t : ℝ) (ht : R ≤ t) : u (t + β', a, b) = b - ε' * (1 + t)⁻¹ := by
    rw [hu2 _ (by linarith [neg_abs_le β']), sub_add_cancel_right, hgs (-t) (by linarith),
      sub_neg_eq_add]
  refine ⟨h0, subset_antisymm (range_subset_iff.2 fun t => ⟨?_, ?_⟩) fun x hx => ?_, fun t ht => ?_,
    hu3, hu4⟩
  · refine lt_of_lt_of_le ?_ (hm.monotone (min_le_left t a))
    show a < u (_, a, b)
    rw [hu1 _ (by linarith [min_le_right t a])]
    exact lt_add_of_pos_right a (hfδ _).1
  · refine (hm.monotone (le_max_left t b)).trans_lt ?_
    show u (_, a, b) < b
    rw [hu2 _ (by linarith [le_max_right t b])]
    exact sub_lt_self b (hgδ _).1
  · refine mem_range_of_exists_le_of_exists_ge (f := fun t => u (t, a, b)) (by fun_prop)
      ⟨-(R + ε / (x - a)) - β, ?_⟩ ⟨R + ε' / (b - x) + β', ?_⟩
    · have h2 : 0 < ε / (x - a) := div_pos hε (sub_pos.2 hx.1)
      show u (_, a, b) ≤ x
      rw [hu3 _ (by linarith), ← le_sub_iff_add_le', ← div_eq_mul_inv,
        div_le_comm₀ _ (sub_pos.2 hx.1)]
      all_goals linarith
    · have h2 : 0 < ε' / (b - x) := div_pos hε' (sub_pos.2 hx.2)
      show x ≤ u (_, a, b)
      rw [hu4 _ (by linarith), le_sub_comm, ← div_eq_mul_inv, div_le_comm₀ _ (sub_pos.2 hx.2)]
      all_goals linarith
  · simp [u, hρ1 (show δ ≤ t - a by linarith [ht.1]), hρ1 (show δ ≤ b - t by linarith [ht.2])]

end FurtherProofs.InstantonKnot.Join
