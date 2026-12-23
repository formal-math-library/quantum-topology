/-
The shift along a line grows with the distance.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Shift

/-!
# The growth of the shift

Of two elements near the line from `a` to `b` the shift is the distance up to a constant factor,
with positive sign if the second element is in front of the first.  Every real number is near the
shift from `1` to an element near the line.

## Main results

* `FurtherNotions.FlowSpace.IsWeights.exists_dist_le_abs_shift`,
  `FurtherNotions.FlowSpace.IsWeights.exists_abs_shift_le_mul`: the two bounds.
* `FurtherNotions.FlowSpace.IsWeights.exists_product_front_le`,
  `FurtherNotions.FlowSpace.IsWeights.exists_product_back_le`: the meaning of the sign.
* `FurtherNotions.FlowSpace.IsWeights.exists_shift_near`
-/

open Set Filter Topology
open Metric.FourPoint

namespace FurtherNotions.FlowSpace.IsWeights

variable {G Z : Type*} [Group G] [PseudoMetricSpace G] [MetricSpace Z] [MulAction G Z]
  {ι κ : G → Z} {ψ χ : ℝ → ℝ} {δ R₁ R₂ : ℝ} (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂)

include h𝓌

theorem exists_dist_le_shift_apply (M N : ℝ) :
    ∃ β, ∀ g g' x y : G, product g x y ≤ M → product g' x y ≤ M → product g' g y ≤ N →
      dist g g' ≤ shift ι ψ χ g g' (ι x, κ y) + β := by
  obtain ⟨n₀, hn₀⟩ := h𝓌.metric.exists_card_le (M + N + R₂ + δ)
  obtain ⟨k, hk⟩ := exists_nat_gt (M + N + R₂ + 2 * δ)
  refine ⟨2 * k + n₀, fun g g' x y hg hg' hgg' => ?_⟩
  obtain ⟨B, hB, hgB⟩ := hn₀ g
  obtain ⟨_, h1⟩ := h𝓌.metric.exists_card_le (M + dist g g' + R₂ + 2 * δ)
  obtain ⟨F, -, hF⟩ := h1 g
  obtain ⟨n, c, hc0, hcn, hc⟩ := h𝓌.metric.exists_segment g g'
  have hF' : ∀ h ∉ F, shiftTerm ι ψ χ g g' (ι x, κ y) h = 0 := fun h hh =>
    h𝓌.shiftTerm_eq_zero hg le_rfl (not_le.1 fun h' => hh (hF h h'))
  have h0 := h𝓌.delta_nonneg
  have h2 : n - (2 * k + B.card) ≤ ∑ h ∈ F, shiftTerm ι ψ χ g g' (ι x, κ y) h :=
    le_sum_count h𝓌.metric.fourPoint h𝓌.near h𝓌.front le_rfl (by linarith [h𝓌.lt_near])
      h𝓌.lt_front hg hg' hgg' hF' hgB hc0 hcn hc hk
  have h3 : dist g g' = n := by
    rw [← hc0, ← hcn, hc 0 n.zero_le n le_rfl, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
  have h4 : (B.card : ℝ) ≤ n₀ := Nat.cast_le.2 hB
  rw [shift, finsum_eq_sum_of_support_subset _ (s := F) fun k hk => by
    by_contra hk'
    exact hk (hF' k hk')]
  linarith

theorem exists_dist_le_abs_shift_apply (M : ℝ) :
    ∃ β, ∀ g g' x y : G, product g x y ≤ M → product g' x y ≤ M →
      dist g g' ≤ |shift ι ψ χ g g' (ι x, κ y)| + β := by
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_shift_apply M (2 * M + δ)
  refine ⟨β, fun g g' x y h1 h2 => ?_⟩
  rcases product_le_or_product_le h𝓌.metric.fourPoint h1 h2 with h3 | h3
  · exact (hβ g g' _ _ h1 h2 h3).trans (by gcongr; exact le_abs_self _)
  · rw [dist_comm]
    refine (hβ g' g _ _ h2 h1 h3).trans ?_
    rw [shift_comm]
    gcongr
    exact neg_le_abs _

theorem mem_endPairs (x y : G) : (ι x, κ y) ∈ endPairs ι κ := by
  refine ⟨subset_closure ⟨x, rfl⟩, subset_closure ⟨y, rfl⟩, fun h => ?_⟩
  obtain ⟨ε, hε, h1⟩ := h𝓌.twin.le_product (product 1 x y + 1)
  have := h1 x y (by rwa [show ι x = κ y from h, dist_self])
  linarith

variable [ContinuousConstSMul G Z]

theorem tendsto_shift (g g' : G) {q : Z × Z} (hq : q ∈ endPairs ι κ) :
    Tendsto (fun p : G × G => shift ι ψ χ g g' (ι p.1, κ p.2)) (toEnds ι κ q)
      (𝓝 (shift ι ψ χ g g' q)) :=
  (h𝓌.continuousOn_shift g g' q hq).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_toEnds q, Eventually.of_forall fun p => h𝓌.mem_endPairs p.1 p.2⟩)

omit h𝓌 [PseudoMetricSpace G] in
theorem _root_.FurtherNotions.FlowSpace.tendsto_dist_inv_smul (g : G) (q : Z × Z) :
    Tendsto (fun p : G × G => dist (g⁻¹ • ι p.1) (g⁻¹ • κ p.2)) (toEnds ι κ q)
      (𝓝 (dist (g⁻¹ • q.1) (g⁻¹ • q.2))) :=
  (Continuous.tendsto (f := fun q : Z × Z => dist (g⁻¹ • q.1) (g⁻¹ • q.2)) (by fun_prop) q).comp
    (tendsto_toEnds q)

/-- Near the ends of a line that passes near `g` the Gromov products at `g` are bounded. -/
theorem exists_product_le {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ g, ∀ q : Z × Z, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) →
      ∀ᶠ p in toEnds ι κ q, product g p.1 p.2 ≤ M := by
  obtain ⟨M, hM⟩ := h𝓌.twin.exists_product h𝓌.metric (half_pos hε)
  refine ⟨M, fun g q hq => ?_⟩
  filter_upwards [(tendsto_dist_inv_smul g q).eventually_const_lt (by linarith : ε / 2 < _)]
    with p hp
  by_contra! h2
  exact (hM _ _ _ h2.le).not_gt hp

/-- The shift between elements near a line is their distance, up to a constant. -/
theorem exists_dist_le_abs_shift {ε : ℝ} (hε : 0 < ε) :
    ∃ β, ∀ g g', ∀ q ∈ endPairs ι κ, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) →
      ε ≤ dist (g'⁻¹ • q.1) (g'⁻¹ • q.2) → dist g g' ≤ |shift ι ψ χ g g' q| + β := by
  obtain ⟨M, hM⟩ := h𝓌.exists_product_le hε
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_abs_shift_apply M
  refine ⟨β, fun g g' q hq hg hg' => ?_⟩
  have := toEnds_neBot hq
  refine ge_of_tendsto ((h𝓌.tendsto_shift g g' hq).abs.add_const β) ?_
  filter_upwards [hM g q hg, hM g' q hg'] with p h1 h2
  exact hβ g g' _ _ h1 h2

/-- The shift between elements near a line is at most a multiple of their distance. -/
theorem exists_abs_shift_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ g g', ∀ q ∈ endPairs ι κ, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) →
      ε ≤ dist (g'⁻¹ • q.1) (g'⁻¹ • q.2) → |shift ι ψ χ g g' q| ≤ N * dist g g' := by
  obtain ⟨M, hM⟩ := h𝓌.exists_product_le hε
  obtain ⟨ε', hε', hε'p⟩ := h𝓌.twin.exists_dist_inv_smul h𝓌.metric (2 * M + 2 * δ + 1)
  obtain ⟨N, hN⟩ := h𝓌.exists_abs_shift_le hε' 1
  refine ⟨N, fun g g' q hq hg hg' => ?_⟩
  have := toEnds_neBot hq
  refine le_of_tendsto (h𝓌.tendsto_shift g g' hq).abs ?_
  filter_upwards [hM g q hg, hM g' q hg'] with p h1 h2
  obtain ⟨n, c, hc0, hcn, hc⟩ := h𝓌.metric.exists_segment g g'
  have h0 := h𝓌.delta_nonneg
  have hM0 := (product_nonneg g p.1 p.2).trans h1
  have hd : dist g g' = n := by
    rw [← hc0, ← hcn, hc 0 n.zero_le n le_rfl, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
  have h3 : ∀ i ≤ n, product (c i) p.1 p.2 ≤ 2 * M + 2 * δ := fun i hi => by
    have hi' : (i : ℝ) ≤ n := Nat.cast_le.2 hi
    have h4 : dist g (c i) = i := by
      rw [← hc0, hc 0 n.zero_le i hi, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
    have h5 : dist (c i) g' = n - i := by
      rw [← hcn, hc i hi n le_rfl, abs_sub_comm, abs_of_nonneg (by linarith)]
    have h6 := product_le_add_dist (c i) g p.1 p.2
    have h7 := product_le_add_dist (c i) g' p.1 p.2
    rw [dist_comm] at h6
    rcases le_or_gt (dist g (c i)) (M + 2 * δ) with h8 | h8
    · linarith
    rcases le_or_gt (dist (c i) g') (M + 2 * δ) with h9 | h9
    · linarith
    · linarith [product_le_of_between h𝓌.metric.fourPoint h1 h2 (by linarith) h8 h9]
  have h4 : ∀ i ≤ n, |shift ι ψ χ g (c i) (ι p.1, κ p.2)| ≤ N * i := fun i => by
    induction i with
    | zero => intro _; simp [hc0, shift, shiftTerm]
    | succ i ih =>
      intro hi
      have h5 := hN (c i) (c (i + 1)) _ (h𝓌.mem_endPairs p.1 p.2)
        (by rw [hc i (by omega) (i + 1) hi]; simp) (by
          by_contra! h
          linarith [hε'p _ _ _ h, h3 i (by omega)])
      rw [← h𝓌.shift_add g (c i) (c (i + 1)) (h𝓌.mem_endPairs p.1 p.2)]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith [ih (by omega)]
  rw [hd, ← hcn]
  exact h4 n le_rfl

/-- An element with large shift is far from `1`. -/
theorem exists_lt_dist {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∃ T, ∀ g, ∀ q ∈ endPairs ι κ, ε ≤ dist ((1 : G)⁻¹ • q.1) ((1 : G)⁻¹ • q.2) →
      T ≤ |shift ι ψ χ 1 g q| → r < dist 1 g := by
  obtain ⟨N, hN⟩ := h𝓌.exists_abs_shift_le hε r
  refine ⟨N + 1, fun g q hq h1 hT => ?_⟩
  by_contra! h2
  linarith [hN 1 g q hq h2 h1]

/-- An element near a line with large shift lies between `1` and the front end. -/
theorem exists_product_front_le {ε : ℝ} (hε : 0 < ε) :
    ∃ T N, ∀ g, ∀ q ∈ endPairs ι κ, ε ≤ dist ((1 : G)⁻¹ • q.1) ((1 : G)⁻¹ • q.2) →
      ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) → T ≤ shift ι ψ χ 1 g q →
        ∀ᶠ p in toEnds ι κ q, product g 1 p.2 ≤ N := by
  obtain ⟨M, hM⟩ := h𝓌.exists_product_le hε
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_shift_apply M (2 * M + δ)
  refine ⟨β + 1, 2 * M + δ, fun g q hq h1 hg hT => ?_⟩
  filter_upwards [hM 1 q h1, hM g q hg,
    (h𝓌.tendsto_shift 1 g hq).eventually_const_lt (by linarith : β < _)] with p h4 h5 h6
  refine (product_le_or_product_le h𝓌.metric.fourPoint h4 h5).resolve_right fun h8 => ?_
  have h9 := hβ g 1 _ _ h5 h4 h8
  rw [shift_comm] at h9
  linarith [dist_nonneg (x := g) (y := 1)]

/-- An element near a line with small shift lies between `1` and the back end. -/
theorem exists_product_back_le {ε : ℝ} (hε : 0 < ε) :
    ∃ T N, ∀ g, ∀ q ∈ endPairs ι κ, ε ≤ dist ((1 : G)⁻¹ • q.1) ((1 : G)⁻¹ • q.2) →
      ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) → shift ι ψ χ 1 g q ≤ -T →
        ∀ᶠ p in toEnds ι κ q, product g 1 p.1 ≤ N := by
  obtain ⟨M, hM⟩ := h𝓌.exists_product_le hε
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_shift_apply M (2 * M + δ)
  obtain ⟨T, hT⟩ := h𝓌.exists_lt_dist hε (3 * M + 2 * δ)
  refine ⟨max T (β + 1), M + δ, fun g q hq h1 hg hg' => ?_⟩
  have h0 := h𝓌.delta_nonneg
  have h2 := hT g q hq h1 (by linarith [neg_le_abs (shift ι ψ χ 1 g q), le_max_left T (β + 1)])
  filter_upwards [hM 1 q h1, hM g q hg, (h𝓌.tendsto_shift 1 g hq).eventually_lt_const
    (by linarith [le_max_right T (β + 1)] : _ < -β)] with p h4 h5 h6
  have h7 := product_add_product 1 g p.2
  have h9 := (product_le_or_product_le h𝓌.metric.fourPoint h4 h5).resolve_left fun h9 => by
    linarith [hβ 1 g _ _ h4 h5 h9, dist_nonneg (x := 1) (y := g)]
  have h10 := min_product_le h𝓌.metric.fourPoint g p.1 1 p.2
  rw [product_comm g p.1 1] at h10
  rcases min_le_iff.1 h10 with h10 | h10 <;> linarith

/-- Every real number is near the shift of an element near the line. -/
theorem exists_shift_near :
    ∃ ε > 0, ∃ T, ∀ q ∈ endPairs ι κ, q.1 ∈ closure (range κ) → q.2 ∈ closure (range ι) → ∀ s : ℝ,
      ∃ g, ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) ∧ |shift ι ψ χ 1 g q - s| ≤ T := by
  obtain ⟨ε, hε, hεp⟩ := h𝓌.twin.exists_dist_inv_smul h𝓌.metric 1
  obtain ⟨T, hT⟩ := h𝓌.exists_abs_shift_le hε 1
  refine ⟨ε, hε, T, fun q hq hq1 hq2 s => ?_⟩
  have := toEnds_neBot hq
  obtain ⟨M, hM⟩ := h𝓌.exists_product_le (dist_inv_smul_pos 1 hq)
  obtain ⟨β, hβ⟩ := h𝓌.exists_dist_le_shift_apply M M
  obtain ⟨β', hβ'⟩ := h𝓌.exists_dist_le_abs_shift_apply M
  have hF := h𝓌.metric.finite (|s| + T + β')
  -- one of finitely many elements is good for pairs of elements near the ends
  have h1 : ∀ᶠ p in toEnds ι κ q, ∃ g ∈ hF.toFinset,
      ε ≤ dist (g⁻¹ • ι p.1) (g⁻¹ • κ p.2) ∧ |shift ι ψ χ 1 g (ι p.1, κ p.2) - s| ≤ T := by
    filter_upwards [hM 1 q le_rfl,
      ((h𝓌.twin.tendsto_dist_left hq1).comp tendsto_fst).eventually_ge_atTop (β - s),
      ((h𝓌.twin.tendsto_dist_right hq2).comp tendsto_snd).eventually_ge_atTop (β + s)]
      with p h1 h2 h3
    obtain ⟨x, y⟩ := p
    simp only [Function.comp_apply] at h1 h2 h3 ⊢
    have hM0 := (product_nonneg 1 x y).trans h1
    have hx := hβ x 1 x y (by simpa [product] using hM0) h1 h1
    have hy := hβ 1 y x y h1 (by simpa [product, dist_comm y] using hM0)
      (by simpa [product, dist_comm y] using hM0)
    rw [shift_comm, dist_comm] at hx
    obtain ⟨n, c, hc0, hcn, hc⟩ := h𝓌.metric.exists_segment x y
    have hc' : ∀ i ≤ n, product (c i) x y = 0 := fun i hi => by
      have hi' : (i : ℝ) ≤ n := Nat.cast_le.2 hi
      rw [product, ← hc0, ← hcn, hc i hi 0 n.zero_le, hc i hi n le_rfl, hc 0 n.zero_le n le_rfl,
        Nat.cast_zero, sub_zero, zero_sub, abs_neg, Nat.abs_cast, Nat.abs_cast, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      ring
    have hcε : ∀ i ≤ n, ε ≤ dist ((c i)⁻¹ • ι x) ((c i)⁻¹ • κ y) := fun i hi => by
      by_contra! h
      linarith [hεp _ _ _ h, hc' i hi]
    obtain ⟨i, hi, hiT⟩ : ∃ i ≤ n, |shift ι ψ χ 1 (c i) (ι x, κ y) - s| ≤ T := by
      have hex : ∃ i, s ≤ shift ι ψ χ 1 (c i) (ι x, κ y) := ⟨n, by rw [hcn]; linarith⟩
      have hle : Nat.find hex ≤ n := Nat.find_min' hex (by rw [hcn]; linarith)
      have hs := Nat.find_spec hex
      rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | h0
      · refine ⟨0, n.zero_le, ?_⟩
        have := (abs_nonneg _).trans
          (hT (c 0) (c 0) _ (h𝓌.mem_endPairs x y) (by simp) (hcε 0 n.zero_le))
        rw [h0, hc0] at hs
        rwa [hc0, show shift ι ψ χ 1 x (ι x, κ y) - s = 0 by linarith, abs_zero]
      · set j := (Nat.find hex).pred
        have hj := not_le.1 (Nat.find_min hex (m := j) (by omega))
        rw [h0] at hs
        have h3 := h𝓌.shift_add 1 (c j) (c (j + 1)) (h𝓌.mem_endPairs x y)
        have h4 := abs_le.1 (hT (c j) (c (j + 1)) _ (h𝓌.mem_endPairs x y)
          (by rw [hc j (by omega) (j + 1) (by omega)]; simp) (hcε j (by omega)))
        exact ⟨j + 1, by omega, abs_le.2 ⟨by linarith, by linarith⟩⟩
    refine ⟨c i, (Finite.mem_toFinset _).2 ?_, hcε i hi, hiT⟩
    refine (hβ' 1 (c i) x y h1 ((hc' i hi).trans_le hM0)).trans ?_
    gcongr
    linarith [abs_sub_abs_le_abs_sub (shift ι ψ χ 1 (c i) (ι x, κ y)) s]
  by_contra! h2
  have h3 : ∀ g ∈ hF.toFinset, ∀ᶠ p in toEnds ι κ q,
      ¬(ε ≤ dist (g⁻¹ • ι p.1) (g⁻¹ • κ p.2) ∧ |shift ι ψ χ 1 g (ι p.1, κ p.2) - s| ≤ T) := by
    intro g _
    rcases lt_or_ge (dist (g⁻¹ • q.1) (g⁻¹ • q.2)) ε with h | h
    · filter_upwards [(tendsto_dist_inv_smul g q).eventually_lt_const h] with p hp h4
      exact hp.not_ge h4.1
    · filter_upwards [((h𝓌.tendsto_shift 1 g hq).sub_const s).abs.eventually_const_lt (h2 g h)]
        with p hp h4
      exact hp.not_ge h4.2
  obtain ⟨p, ⟨g, hg, h4⟩, h5⟩ := (h1.and ((Filter.eventually_all_finset _).2 h3)).exists
  exact h5 g hg h4

end FurtherNotions.FlowSpace.IsWeights
