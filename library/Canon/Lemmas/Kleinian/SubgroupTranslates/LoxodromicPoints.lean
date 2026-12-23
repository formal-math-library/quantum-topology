/-
Limit points are accumulation points of loxodromic fixed points.
-/
import Canon.Lemmas.Kleinian.SubgroupTranslates.Translates

/-!
# Loxodromic fixed points are dense in the limit set

A sequence of a group that collapses the sphere to a point `a` from another point has loxodromic
elements with fixed points tending to `a`.  Hence in a group preserving no set of one or two
points every attracting point is an accumulation point of loxodromic fixed points.

## Main results

* `Kleinian.SubgroupTranslates.eventually_exists_loxodromic`: the loxodromic elements.
* `Kleinian.SubgroupTranslates.accPt_loxodromicPoints_of_collapsesTo`: accumulation.
* `Kleinian.SubgroupTranslates.accPt_loxodromicPoints_of_tendsto`: limits of orbits.
-/

open Filter Topology Set
open Hyperbolic Kleinian.Deformation Kleinian.Uniformisation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.SubgroupTranslates

/-- A collapse to `0` from `∞` in coordinates: the rescaled entries tend to those of a projection
and the trace tends to infinity. -/
theorem tendsto_entries_of_collapsesTo_zero_infty {g : ℕ → SL(2, ℂ)}
    (hg : CollapsesTo g ((0 : ℂ) : OnePoint ℂ) ∞) :
    (∀ᶠ n in atTop, g n 1 1 ≠ 0) ∧ Tendsto (fun n => g n 0 1 / g n 1 1) atTop (𝓝 0) ∧
      Tendsto (fun n => g n 1 0 / g n 1 1) atTop (𝓝 0) ∧
      Tendsto (fun n => g n 0 0 / g n 1 1) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖(g n).val.trace‖) atTop atTop := by
  -- finite points tend to `0`, uniformly on compact sets
  have hfin : ∀ z : ℂ, ∀ ε > 0, ∀ᶠ n in atTop, g n 1 0 * z + g n 1 1 ≠ 0 ∧
      ‖moebiusMap (g n) z‖ < ε := fun z ε hε => by
    filter_upwards [(hg.tendsto_apply (OnePoint.coe_ne_infty z)).eventually_mem
      (OnePoint.isOpenEmbedding_coe.image_mem_nhds.2 (Metric.ball_mem_nhds (0 : ℂ) hε))]
      with n hn
    obtain ⟨w, hw, he⟩ := hn
    have hd := denom_ne_zero_of_ne_infty (g := g n) (he ▸ OnePoint.coe_ne_infty w)
    rw [moebiusAtInfinity_coe_of_ne hd, OnePoint.coe_eq_coe] at he
    exact ⟨hd, he ▸ mem_ball_zero_iff.1 hw⟩
  have h11 : ∀ᶠ n in atTop, g n 1 1 ≠ 0 := (hfin 0 1 one_pos).mono fun n hn => by
    simpa using hn.1
  have h01 : Tendsto (fun n => g n 0 1 / g n 1 1) atTop (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε => (hfin 0 ε hε).mono fun n hn => by
      simpa [moebiusMap] using hn.2
  -- the pole leaves every disc
  have h10 : Tendsto (fun n => g n 1 0 / g n 1 1) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hK : IsCompact (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) ε⁻¹) :=
      (isCompact_closedBall _ _).image OnePoint.continuous_coe
    filter_upwards [h11, hg.eventually_forall_mem hK OnePoint.infty_notMem_image_coe
      (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty (0 : ℂ)))] with n hn hmem
    rw [dist_zero_right]
    by_contra hle
    rw [not_lt] at hle
    have h10 : g n 1 0 ≠ 0 := fun e => by simp [e] at hle; linarith
    refine hmem ((-(g n 1 1 / g n 1 0) : ℂ) : OnePoint ℂ) ⟨_, ?_, rfl⟩ ?_
    · rw [mem_closedBall_zero_iff, norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.2 h10)]
      rw [norm_div, le_div_iff₀ (norm_pos_iff.2 hn)] at hle
      rw [inv_mul_eq_div, le_div_iff₀ hε]
      linarith
    · rw [Deformation.moebiusAtInfinity_coe, if_pos]
      · rfl
      · field_simp
        ring
  have h00 : Tendsto (fun n => g n 0 0 / g n 1 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => moebiusMap (g n) 1) atTop (𝓝 0) :=
      Metric.tendsto_nhds.2 fun ε hε => (hfin 1 ε hε).mono fun n hn => by
        simpa [dist_zero_right] using hn.2
    have h := (h1.mul (h10.add_const 1)).sub h01
    rw [zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [h11, hfin 1 1 one_pos] with n hn hd
    have hd1 : g n 1 0 + g n 1 1 ≠ 0 := by simpa using hd.1
    simp only [moebiusMap, mul_one]
    field_simp
    ring
  refine ⟨h11, h01, h10, h00, ?_⟩
  -- `g₁₁ ^ 2 (g₀₀ / g₁₁ - (g₀₁ / g₁₁) (g₁₀ / g₁₁)) = 1`
  have hsmall : Tendsto (fun n => ‖g n 0 0 / g n 1 1 - g n 0 1 / g n 1 1 * (g n 1 0 / g n 1 1)‖)
      atTop (𝓝 0) := by simpa using (h00.sub (h01.mul h10)).norm
  refine tendsto_atTop.2 fun R => ?_
  set M := 2 * (|R| + 1)
  have hM : 0 < M := by positivity
  have hhalf : ∀ᶠ n in atTop, ‖g n 0 0 / g n 1 1‖ < 1 / 2 := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 h00 (1 / 2) one_half_pos
  filter_upwards [h11, hsmall.eventually_lt_const (show (0 : ℝ) < 1 / M ^ 2 by positivity), hhalf]
    with n hn hsm hh
  set d := ‖g n 1 1‖
  set e := ‖g n 0 0 / g n 1 1 - g n 0 1 / g n 1 1 * (g n 1 0 / g n 1 1)‖
  have hde : d ^ 2 * e = 1 := by
    rw [← norm_pow, ← norm_mul, show g n 1 1 ^ 2 *
      (g n 0 0 / g n 1 1 - g n 0 1 / g n 1 1 * (g n 1 0 / g n 1 1)) =
        g n 0 0 * g n 1 1 - g n 0 1 * g n 1 0 by field_simp, det_entries, norm_one]
  have hd : M ≤ d := by
    by_contra hlt
    rw [not_le] at hlt
    have h2 : d ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    have : d ^ 2 * e < 1 := by
      calc d ^ 2 * e ≤ M ^ 2 * e := by gcongr
        _ < M ^ 2 * (1 / M ^ 2) := by gcongr
        _ = 1 := by field_simp
    linarith
  have ha : ‖g n 0 0‖ ≤ d / 2 := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hn)] at hh
    linarith
  have htr : ‖g n 1 1‖ ≤ ‖(g n).val.trace‖ + ‖g n 0 0‖ := by
    rw [Matrix.trace_fin_two]
    simpa using norm_sub_le (g n 0 0 + g n 1 1) (g n 0 0)
  linarith [le_abs_self R]

/-- A small coefficient quadratic has a small root. -/
theorem exists_small_root {c l b : ℂ} (hl : l ≠ 0) :
    ∃ z : ℂ, c * z ^ 2 + l * z - b = 0 ∧ ‖z‖ ≤ 2 * ‖b‖ / ‖l‖ := by
  have hl' : 0 < ‖l‖ := norm_pos_iff.2 hl
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨b / l, by field_simp; ring, ?_⟩
    rw [norm_div]
    gcongr
    linarith [norm_nonneg b]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ 2 + 4 * c * b) two_pos
  set z₁ := (-l + s) / (2 * c)
  set z₂ := (-l - s) / (2 * c)
  have hsum : z₁ + z₂ = -l / c := by simp only [z₁, z₂]; field_simp; ring
  have hprod : z₁ * z₂ = -b / c := by
    simp only [z₁, z₂]; field_simp; linear_combination (-1 : ℂ) * hs
  have hroot : ∀ z, z = z₁ ∨ z = z₂ → c * z ^ 2 + l * z - b = 0 := by
    intro z hz
    have hzero : (z - z₁) * (z - z₂) = 0 := by rcases hz with h | h <;> simp [h]
    have : c * ((z - z₁) * (z - z₂)) = c * z ^ 2 + l * z - b := by
      rw [show (z - z₁) * (z - z₂) = z ^ 2 - (z₁ + z₂) * z + z₁ * z₂ by ring, hsum, hprod]
      field_simp
      ring
    rw [← this, hzero, mul_zero]
  have hbig : ‖l‖ / ‖c‖ ≤ ‖z₁‖ + ‖z₂‖ := by
    calc ‖l‖ / ‖c‖ = ‖z₁ + z₂‖ := by rw [hsum, norm_div, norm_neg]
      _ ≤ _ := norm_add_le _ _
  have hp : ‖z₁‖ * ‖z₂‖ = ‖b‖ / ‖c‖ := by rw [← norm_mul, hprod, norm_div, norm_neg]
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have key : ∀ x y : ℝ, 0 ≤ x → ‖l‖ / ‖c‖ ≤ x + y → x ≤ y → x * y = ‖b‖ / ‖c‖ →
      x ≤ 2 * ‖b‖ / ‖l‖ := by
    intro x y hx h1 h2 h3
    rw [div_le_iff₀ hc'] at h1
    rw [eq_div_iff hc'.ne'] at h3
    rw [le_div_iff₀ hl']
    nlinarith [mul_nonneg hx hc'.le]
  rcases le_total ‖z₁‖ ‖z₂‖ with h | h
  · exact ⟨z₁, hroot _ (Or.inl rfl), key _ _ (norm_nonneg _) hbig h hp⟩
  · exact ⟨z₂, hroot _ (Or.inr rfl),
      key _ _ (norm_nonneg _) (by rwa [add_comm]) h (by rwa [mul_comm])⟩

/-- **Loxodromic elements of a collapse** from another point, with fixed points near the
attracting one. -/
theorem eventually_exists_loxodromic {g : ℕ → SL(2, ℂ)} {a b : OnePoint ℂ}
    (hg : CollapsesTo g a b) (hab : a ≠ b) {V : Set (OnePoint ℂ)} (hV : V ∈ 𝓝 a) :
    ∀ᶠ n in atTop, ¬(((g n).val.trace ^ 2).im = 0 ∧ 0 ≤ ((g n).val.trace ^ 2).re ∧
      ((g n).val.trace ^ 2).re ≤ 4) ∧ ∃ x ∈ V, moebiusAtInfinity (g n) x = x := by
  obtain ⟨A, hAb, hAa⟩ := exists_moebiusAtInfinity_eq hab.symm
  set g' : ℕ → SL(2, ℂ) := fun n => A⁻¹ * g n * A with hg'_def
  have hg' : CollapsesTo g' ((0 : ℂ) : OnePoint ℂ) ∞ := by
    intro x hx
    have hx' : moebiusAtInfinity A x ≠ b := fun e => hx ((moebiusHomeomorph A).injective (by
      simpa [moebiusHomeomorph_apply] using e.trans hAb.symm))
    have h0 : moebiusAtInfinity A⁻¹ a = ((0 : ℂ) : OnePoint ℂ) := by
      rw [← hAa, moebiusAtInfinity_inv_apply]
    have hpair : Tendsto (fun q : ℕ × OnePoint ℂ => (q.1, moebiusAtInfinity A q.2))
        (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (moebiusAtInfinity A x)) :=
      tendsto_id.prodMap ((moebiusHomeomorph A).continuous.tendsto x)
    have h1 := Tendsto.comp (hg _ hx') hpair
    have h2 := Tendsto.comp ((moebiusHomeomorph A⁻¹).continuous.tendsto a) h1
    rw [moebiusHomeomorph_apply, h0] at h2
    refine h2.congr fun q => ?_
    simp only [Function.comp_apply, moebiusHomeomorph_apply, hg'_def, moebiusAtInfinity_mul]
  obtain ⟨h11, h01, -, h00, htr⟩ := tendsto_entries_of_collapsesTo_zero_infty hg'
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.tendsto (0 : ℂ)
    (show moebiusAtInfinity A ⁻¹' V ∈ 𝓝 ((0 : ℂ) : OnePoint ℂ) from
      (moebiusHomeomorph A).continuous.tendsto _ (by rwa [moebiusHomeomorph_apply, hAa])))
  have hs01 : ∀ᶠ n in atTop, ‖g' n 0 1 / g' n 1 1‖ < δ / 4 := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 h01 (δ / 4) (by positivity)
  have hs00 : ∀ᶠ n in atTop, ‖g' n 0 0 / g' n 1 1‖ < 1 / 2 := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 h00 (1 / 2) one_half_pos
  filter_upwards [h11, hs01, hs00, htr.eventually_gt_atTop 2] with n hn h1 h0 ht
  have htrace : (g' n).val.trace = (g n).val.trace := by
    simp only [hg'_def, Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  refine ⟨fun ⟨him, hre, hre4⟩ => ?_, ?_⟩
  · have h4 : ‖(g n).val.trace ^ 2‖ ≤ 4 := by
      rw [← Complex.re_add_im ((g n).val.trace ^ 2), him, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_of_nonneg hre]
      exact hre4
    rw [norm_pow, ← htrace] at h4
    nlinarith
  set l := 1 - g' n 0 0 / g' n 1 1 with hl_def
  have hl : 1 / 2 ≤ ‖l‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (g' n 0 0 / g' n 1 1)
    rw [norm_one] at h
    rw [hl_def]
    linarith
  obtain ⟨z, hz, hzle⟩ := exists_small_root (c := g' n 1 0 / g' n 1 1) (b := g' n 0 1 / g' n 1 1)
    (norm_pos_iff.1 (lt_of_lt_of_le one_half_pos hl))
  have hzδ : ‖z‖ < δ := by
    refine hzle.trans_lt ?_
    rw [div_lt_iff₀ (lt_of_lt_of_le one_half_pos hl)]
    nlinarith
  rw [hl_def] at hz
  field_simp at hz
  have hd : g' n 1 0 * z + g' n 1 1 ≠ 0 := by
    intro e
    have h2 : g' n 0 0 * z + g' n 0 1 = 0 := by linear_combination z * e - hz
    exact one_ne_zero (α := ℂ) (by
      linear_combination (-1 : ℂ) * det_entries (g' n) + g' n 0 0 * e - g' n 1 0 * h2)
  refine ⟨moebiusAtInfinity A (z : OnePoint ℂ), hδV (mem_ball_zero_iff.2 hzδ), ?_⟩
  have hfix : moebiusAtInfinity (g' n) (z : OnePoint ℂ) = z := by
    rw [moebiusAtInfinity_coe_of_ne hd, OnePoint.coe_eq_coe, moebiusMap, div_eq_iff hd]
    linear_combination -hz
  conv_rhs => rw [← hfix]
  simp only [hg'_def, moebiusAtInfinity_mul]
  rw [← moebiusAtInfinity_mul A A⁻¹, mul_inv_cancel, moebiusAtInfinity_one]

variable {H : Subgroup SL(2, ℂ)}

/-- **Accumulation.** In a group preserving no set of one or two points the attracting point of a
collapse is an accumulation point of loxodromic fixed points. -/
theorem accPt_loxodromicPoints_of_collapsesTo
    (hH : ∀ u v, ∃ h ∈ H, moebiusAtInfinity h u ∉ ({u, v} : Set (OnePoint ℂ)) ∨
      moebiusAtInfinity h v ∉ ({u, v} : Set (OnePoint ℂ)))
    {g : ℕ → SL(2, ℂ)} (hgH : ∀ n, g n ∈ H) {a b : OnePoint ℂ} (hg : CollapsesTo g a b) :
    AccPt a (𝓟 (loxodromicPoints H)) := by
  -- a loxodromic fixed point near `a`
  obtain ⟨k, hk, hka⟩ : ∃ k ∈ H, moebiusAtInfinity k a ≠ b := by
    by_cases hab : a = b
    · subst hab
      obtain ⟨h, hh, h'⟩ := hH a a
      exact ⟨h, hh, fun e => by simp [e] at h'⟩
    · exact ⟨1, one_mem H, by rwa [moebiusAtInfinity_one]⟩
  have hcol : CollapsesTo (fun n => g n * k) a (moebiusAtInfinity k⁻¹ b) := by
    intro x hx
    have hx' : moebiusAtInfinity k x ≠ b := fun e => hx (by rw [← e, moebiusAtInfinity_inv_apply])
    have hpair : Tendsto (fun q : ℕ × OnePoint ℂ => (q.1, moebiusAtInfinity k q.2))
        (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (moebiusAtInfinity k x)) :=
      tendsto_id.prodMap ((moebiusHomeomorph k).continuous.tendsto x)
    refine (Tendsto.comp (hg _ hx') hpair).congr fun q => ?_
    simp only [Function.comp_apply, moebiusAtInfinity_mul]
  have hab' : a ≠ moebiusAtInfinity k⁻¹ b := fun e => hka (by
    rw [e, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one])
  have hne : (loxodromicPoints H).Nonempty := by
    obtain ⟨n, hlox, x, -, hx⟩ := (eventually_exists_loxodromic hcol hab' univ_mem).exists
    exact ⟨x, g n * k, mul_mem (hgH n) hk, hlox, hx⟩
  have hinv : ∀ h ∈ H, ∀ x ∈ loxodromicPoints H, moebiusAtInfinity h x ∈ loxodromicPoints H := by
    rintro h hh x ⟨l, hl, hlox, hfix⟩
    refine ⟨h * l * h⁻¹, mul_mem (mul_mem hh hl) (inv_mem hh), ?_, ?_⟩
    · rwa [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    · rw [moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, moebiusAtInfinity_mul, hfix]
  -- two loxodromic fixed points other than `b`
  obtain ⟨y₁, hy₁, y₂, hy₂, h₁, h₂, h₁₂⟩ : ∃ y₁ ∈ loxodromicPoints H, ∃ y₂ ∈ loxodromicPoints H,
      y₁ ≠ b ∧ y₂ ≠ b ∧ y₁ ≠ y₂ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy⟩ : ∃ y, loxodromicPoints H ⊆ {b, y} := by
      by_cases h : ∃ y ∈ loxodromicPoints H, y ≠ b
      · obtain ⟨y, hy, hyb⟩ := h
        exact ⟨y, fun z hz => (eq_or_ne z b).imp id fun hzb => (hcon y hy z hz hyb hzb).symm⟩
      · push Not at h
        exact ⟨b, fun z hz => Or.inl (h z hz)⟩
    obtain ⟨x, hx⟩ := hne
    by_cases hboth : b ∈ loxodromicPoints H ∧ y ∈ loxodromicPoints H
    · obtain ⟨h, hh, h'⟩ := hH b y
      rcases h' with h' | h'
      · exact h' (hy (hinv h hh b hboth.1))
      · exact h' (hy (hinv h hh y hboth.2))
    · obtain ⟨h, hh, h'⟩ := hH x x
      have hsingle : ∀ z ∈ loxodromicPoints H, z = x := fun z hz => by
        rcases hy hz with h3 | h3 <;> rcases hy hx with h4 | h4
        · exact h3.trans h4.symm
        · exact absurd ⟨h3 ▸ hz, h4 ▸ hx⟩ hboth
        · exact absurd ⟨h4 ▸ hx, (mem_singleton_iff.1 h3) ▸ hz⟩ hboth
        · exact (mem_singleton_iff.1 h3).trans (mem_singleton_iff.1 h4).symm
      have he := hsingle _ (hinv h hh x hx)
      rcases h' with h' | h' <;> exact h' (Or.inl he)
  refine accPt_iff_nhds.2 fun U hU => ?_
  obtain ⟨n, hn₁, hn₂⟩ :=
    (((hg.tendsto_apply h₁).eventually_mem hU).and ((hg.tendsto_apply h₂).eventually_mem hU)).exists
  by_cases h : moebiusAtInfinity (g n) y₁ = a
  · exact ⟨_, ⟨hn₂, hinv _ (hgH n) _ hy₂⟩,
      fun e => h₁₂ ((moebiusHomeomorph (g n)).injective (h.trans e.symm))⟩
  · exact ⟨_, ⟨hn₁, hinv _ (hgH n) _ hy₁⟩, h⟩

/-- Limits of the translates of a compact part of an invariant open set by an escaping sequence
are accumulation points of loxodromic fixed points. -/
theorem accPt_loxodromicPoints_of_tendsto
    (hH : ∀ u v, ∃ h ∈ H, moebiusAtInfinity h u ∉ ({u, v} : Set (OnePoint ℂ)) ∨
      moebiusAtInfinity h v ∉ ({u, v} : Set (OnePoint ℂ)))
    {W K : Set (OnePoint ℂ)} (hW : IsOpen W) (hout : Wᶜ.Nontrivial)
    (hinv : ∀ h ∈ H, ∀ x, moebiusAtInfinity h x ∈ W ↔ x ∈ W) (hK : IsCompact K) (hKW : K ⊆ W)
    {g : ℕ → SL(2, ℂ)} (hgH : ∀ n, g n ∈ H) (hesc : Tendsto g atTop (cocompact SL(2, ℂ)))
    {k : ℕ → OnePoint ℂ} (hk : ∀ n, k n ∈ K) {x : OnePoint ℂ}
    (hx : Tendsto (fun n => moebiusAtInfinity (g n) (k n)) atTop (𝓝 x)) :
    AccPt x (𝓟 (loxodromicPoints H)) := by
  obtain ⟨φ, hφ, a, b, hcol, -⟩ := exists_collapsesTo hesc
  have hb : b ∉ K := fun h =>
    hcol.repelling_notMem hW hout (fun n => hinv _ (hgH (φ n))) (hKW h)
  have hlim := hcol.tendsto hK hb (x := fun n => k (φ n)) (Eventually.of_forall fun n => hk (φ n))
  have hxφ : Tendsto (fun n => moebiusAtInfinity (g (φ n)) (k (φ n))) atTop (𝓝 x) :=
    Tendsto.comp (g := fun n => moebiusAtInfinity (g n) (k n)) (y := atTop) hx hφ.tendsto_atTop
  rw [tendsto_nhds_unique hxφ hlim]
  exact accPt_loxodromicPoints_of_collapsesTo hH (fun n => hgH (φ n)) hcol

end Kleinian.SubgroupTranslates
