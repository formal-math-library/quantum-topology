/-
The signed distance of two group elements along a line between boundary points.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Boundary

/-!
# The shift along a line

For two elements `g` and `g'` of a hyperbolic group and two different boundary points `a` and `b`,
`shift g g' (a, b)` is the weighted number of elements near the line from `a` to `b` that lie
between `g` and `g'`.  It is continuous in `a` and `b`, additive in `g` and `g'` and invariant, and
it is the distance from `g` to `g'` up to a bounded factor, with a sign.
-/

open Set Filter Topology
open Metric.FourPoint

namespace FurtherNotions.FlowSpace

variable {G Z : Type*} [Group G] [MetricSpace Z]

/-- The pairs of different limit points or elements. -/
def endPairs (ι κ : G → Z) : Set (Z × Z) :=
  {q | q.1 ∈ closure (range ι) ∧ q.2 ∈ closure (range κ) ∧ q.1 ≠ q.2}

/-- The filter of pairs of elements that tend to two given limit points. -/
def toEnds (ι κ : G → Z) (q : Z × Z) : Filter (G × G) :=
  comap ι (𝓝 q.1) ×ˢ comap κ (𝓝 q.2)

variable {ι κ : G → Z} {ψ χ : ℝ → ℝ} {δ R₁ R₂ : ℝ}

omit [Group G] in
theorem comap_nhds_neBot {f : G → Z} {z : Z} (h : z ∈ closure (range f)) : (comap f (𝓝 z)).NeBot :=
  comap_neBot_iff.2 fun t ht => by
    obtain ⟨_, h1, ⟨g, rfl⟩⟩ := mem_closure_iff_nhds.1 h t ht
    exact ⟨g, h1⟩

omit [Group G] in
theorem toEnds_neBot {q : Z × Z} (hq : q ∈ endPairs ι κ) : (toEnds ι κ q).NeBot := by
  have := comap_nhds_neBot hq.1
  have := comap_nhds_neBot hq.2.1
  exact inferInstanceAs (comap ι (𝓝 q.1) ×ˢ comap κ (𝓝 q.2)).NeBot

omit [Group G] in
theorem eventually_fst {q : Z × Z} (hq : q ∈ endPairs ι κ) {P : G → Prop}
    (h : ∀ᶠ p in toEnds ι κ q, P p.1) : ∀ᶠ x in comap ι (𝓝 q.1), P x := by
  have := comap_nhds_neBot hq.2.1
  rwa [← map_fst_prod (comap ι (𝓝 q.1)) (comap κ (𝓝 q.2)), eventually_map]

omit [Group G] in
theorem eventually_snd {q : Z × Z} (hq : q ∈ endPairs ι κ) {P : G → Prop}
    (h : ∀ᶠ p in toEnds ι κ q, P p.2) : ∀ᶠ y in comap κ (𝓝 q.2), P y := by
  have := comap_nhds_neBot hq.1
  rwa [← map_snd_prod (comap ι (𝓝 q.1)) (comap κ (𝓝 q.2)), eventually_map]

omit [Group G] in
theorem tendsto_toEnds (q : Z × Z) :
    Tendsto (fun p : G × G => (ι p.1, κ p.2)) (toEnds ι κ q) (𝓝 q) := by
  rw [nhds_prod_eq]
  exact tendsto_comap.prodMap tendsto_comap

variable [MulAction G Z]

theorem dist_inv_smul_pos (g : G) {q : Z × Z} (hq : q ∈ endPairs ι κ) :
    0 < dist (g⁻¹ • q.1) (g⁻¹ • q.2) :=
  dist_pos.2 fun h => hq.2.2 (MulAction.injective _ h)

/-- The weight of `h` as a point of the line from `a` to `b` that lies between `g` and `g'`. -/
noncomputable def shiftTerm (ι : G → Z) (ψ χ : ℝ → ℝ) (g g' : G) (q : Z × Z) (h : G) : ℝ :=
  ψ (dist (h⁻¹ • q.1) (h⁻¹ • q.2)) *
    (χ (dist (h⁻¹ • ι g) (h⁻¹ • q.2)) - χ (dist (h⁻¹ • ι g') (h⁻¹ • q.2)))

/-- The signed number of elements near the line from `a` to `b` that lie between `g` and `g'`. -/
noncomputable def shift (ι : G → Z) (ψ χ : ℝ → ℝ) (g g' : G) (q : Z × Z) : ℝ :=
  ∑ᶠ h, shiftTerm ι ψ χ g g' q h

theorem shift_comm (g g' : G) (q : Z × Z) : shift ι ψ χ g' g q = -shift ι ψ χ g g' q := by
  rw [shift, shift, ← finsum_neg_distrib]
  refine finsum_congr fun h => ?_
  simp only [shiftTerm]
  ring

theorem shift_mul (hι : ∀ g h, ι (g * h) = g • ι h) (γ g g' : G) (q : Z × Z) :
    shift ι ψ χ (γ * g) (γ * g') (γ • q) = shift ι ψ χ g g' q := by
  rw [shift, ← finsum_comp_equiv (Equiv.mulLeft γ)]
  refine finsum_congr fun h => ?_
  simp [shiftTerm, smul_smul, hι, mul_assoc]

variable [PseudoMetricSpace G]

/-- Continuous weights that recognise the elements near a line and those in front of others. -/
structure IsWeights (ι κ : G → Z) (ψ χ : ℝ → ℝ) (δ R₁ R₂ : ℝ) : Prop where
  metric : IsHyperbolicMetric G δ
  twin : IsTwinCompactification ι κ
  continuous_near : Continuous ψ
  continuous_front : Continuous χ
  mem_near (t : ℝ) : ψ t ∈ Icc 0 1
  mem_front (t : ℝ) : χ t ∈ Icc 0 1
  near : IsCutoff (fun h x y => ψ (dist (h⁻¹ • ι x) (h⁻¹ • κ y))) (2 * δ) R₁
  front : IsCutoff (fun h x y => χ (dist (h⁻¹ • ι x) (h⁻¹ • κ y))) (R₁ + δ) R₂
  lt_near : 2 * δ < R₁
  lt_front : R₁ + δ < R₂

theorem IsTwinCompactification.exists_weights (hZ : IsTwinCompactification ι κ)
    (hG : IsHyperbolicMetric G δ) : ∃ ψ χ R₁ R₂, IsWeights ι κ ψ χ δ R₁ R₂ := by
  obtain ⟨R₁, ψ, h1, h2, hψ, h3⟩ := hZ.exists_cutoff hG (2 * δ)
  obtain ⟨R₂, χ, h4, h5, hχ, h6⟩ := hZ.exists_cutoff hG (R₁ + δ)
  exact ⟨ψ, χ, R₁, R₂, hG, hZ, h2, h5, hψ, hχ, h3, h6, h1, h4⟩

/-- Boundedly many elements are near another. -/
theorem IsHyperbolicMetric.exists_card_le (hG : IsHyperbolicMetric G δ) (r : ℝ) :
    ∃ N : ℕ, ∀ g : G, ∃ F : Finset G, F.card ≤ N ∧ ∀ h, dist g h ≤ r → h ∈ F := by
  classical
  refine ⟨(hG.finite r).toFinset.card, fun g => ⟨(hG.finite r).toFinset.image (g * ·),
    Finset.card_image_le, fun h hh => Finset.mem_image.2 ⟨g⁻¹ * h, ?_, mul_inv_cancel_left g h⟩⟩⟩
  rw [Finite.mem_toFinset, mem_ofPred_eq, ← hG.dist_mul g, mul_one, mul_inv_cancel_left]
  exact hh

namespace IsWeights

variable (h𝓌 : IsWeights ι κ ψ χ δ R₁ R₂)

include h𝓌

theorem delta_nonneg : 0 ≤ δ :=
  Metric.FourPoint.delta_nonneg h𝓌.metric.fourPoint 1

theorem shiftTerm_eq_zero {M r : ℝ} {g g' x y h : G} (hg : product g x y ≤ M)
    (hgg' : dist g g' ≤ r) (hh : M + r + R₂ + 2 * δ < dist g h) :
    shiftTerm ι ψ χ g g' (ι x, κ y) h = 0 :=
  count_eq_zero h𝓌.metric.fourPoint h𝓌.near h𝓌.front
    (by linarith [h𝓌.lt_front, h𝓌.delta_nonneg]) hg hgg' hh

theorem continuous_shiftTerm [ContinuousConstSMul G Z] (g g' h : G) :
    Continuous fun q : Z × Z => shiftTerm ι ψ χ g g' q h := by
  have := h𝓌.continuous_near
  have := h𝓌.continuous_front
  unfold shiftTerm
  fun_prop

theorem abs_shiftTerm_le (g g' h : G) (q : Z × Z) : |shiftTerm ι ψ χ g g' q h| ≤ 1 := by
  have h1 := h𝓌.mem_near (dist (h⁻¹ • q.1) (h⁻¹ • q.2))
  have h2 := h𝓌.mem_front (dist (h⁻¹ • ι g) (h⁻¹ • q.2))
  have h3 := h𝓌.mem_front (dist (h⁻¹ • ι g') (h⁻¹ • q.2))
  simp only [shiftTerm, abs_le, mem_Icc] at *
  constructor <;> nlinarith

variable [ContinuousConstSMul G Z]

/-- Only boundedly many elements, all near `g`, count. -/
theorem exists_support {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∃ N : ℕ, ∀ g, ∃ F : Finset G, F.card ≤ N ∧ ∀ g', dist g g' ≤ r → ∀ q ∈ endPairs ι κ,
      ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) → ∀ h ∉ F, shiftTerm ι ψ χ g g' q h = 0 := by
  obtain ⟨M, hM⟩ := h𝓌.twin.exists_product h𝓌.metric (half_pos hε)
  obtain ⟨N, hN⟩ := h𝓌.metric.exists_card_le (M + r + R₂ + 2 * δ)
  refine ⟨N, fun g => ?_⟩
  obtain ⟨F, hF, hgF⟩ := hN g
  refine ⟨F, hF, fun g' hg' q hq hqε h hh => ?_⟩
  have := toEnds_neBot hq
  have h1 : Tendsto (fun p : G × G => dist (g⁻¹ • ι p.1) (g⁻¹ • κ p.2)) (toEnds ι κ q)
      (𝓝 (dist (g⁻¹ • q.1) (g⁻¹ • q.2))) :=
    (Continuous.tendsto (f := fun q : Z × Z => dist (g⁻¹ • q.1) (g⁻¹ • q.2)) (by fun_prop) q).comp
      (tendsto_toEnds q)
  refine tendsto_nhds_unique (((h𝓌.continuous_shiftTerm g g' h).tendsto q).comp
    (tendsto_toEnds (ι := ι) (κ := κ) q)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h1.eventually_const_lt (by linarith : ε / 2 < _)] with p hp
  have h2 : product g p.1 p.2 ≤ M := by
    by_contra! h2
    exact (hM _ _ _ h2.le).not_gt hp
  exact (h𝓌.shiftTerm_eq_zero h2 hg' (not_le.1 fun h3 => hh (hgF h h3))).symm

theorem exists_abs_shift_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∃ N : ℝ, ∀ g g', ∀ q ∈ endPairs ι κ, dist g g' ≤ r → ε ≤ dist (g⁻¹ • q.1) (g⁻¹ • q.2) →
      |shift ι ψ χ g g' q| ≤ N := by
  obtain ⟨N, hN⟩ := h𝓌.exists_support hε r
  refine ⟨N, fun g g' q hq hr hqε => ?_⟩
  obtain ⟨F, hF, h⟩ := hN g
  rw [shift, finsum_eq_sum_of_support_subset _ (s := F) fun k hk => by
    by_contra hk'
    exact hk (h g' hr q hq hqε k hk')]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun k _ =>
    h𝓌.abs_shiftTerm_le g g' k q).trans ?_)
  rw [nsmul_eq_mul, mul_one]
  exact Nat.cast_le.2 hF

theorem finite_support (g g' : G) {q : Z × Z} (hq : q ∈ endPairs ι κ) :
    (Function.support (shiftTerm ι ψ χ g g' q)).Finite := by
  obtain ⟨N, hN⟩ := h𝓌.exists_support (dist_inv_smul_pos g hq) (dist g g')
  obtain ⟨F, -, h⟩ := hN g
  refine F.finite_toSet.subset fun k hk => ?_
  by_contra hk'
  exact hk (h g' le_rfl q hq le_rfl k hk')

theorem shift_add (g g' g'' : G) {q : Z × Z} (hq : q ∈ endPairs ι κ) :
    shift ι ψ χ g g' q + shift ι ψ χ g' g'' q = shift ι ψ χ g g'' q := by
  rw [shift, shift, ← finsum_add_distrib (h𝓌.finite_support g g' hq) (h𝓌.finite_support g' g'' hq)]
  refine finsum_congr fun h => ?_
  simp only [shiftTerm]
  ring

theorem continuousOn_shift (g g' : G) : ContinuousOn (shift ι ψ χ g g') (endPairs ι κ) := by
  intro q hq
  have h0 := dist_inv_smul_pos g hq
  obtain ⟨N, hN⟩ := h𝓌.exists_support (half_pos h0) (dist g g')
  obtain ⟨F, -, h⟩ := hN g
  have h1 : ∀ᶠ p in 𝓝 q, dist (g⁻¹ • q.1) (g⁻¹ • q.2) / 2 < dist (g⁻¹ • p.1) (g⁻¹ • p.2) :=
    (Continuous.tendsto (f := fun q : Z × Z => dist (g⁻¹ • q.1) (g⁻¹ • q.2)) (by fun_prop)
      q).eventually_const_lt (by linarith)
  refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem (f := fun p => ∑ k ∈ F,
    shiftTerm ι ψ χ g g' p k) (Continuous.continuousWithinAt ?_) ?_ hq
  · exact continuous_finsetSum _ fun k _ => h𝓌.continuous_shiftTerm g g' k
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with p hp hp1
    exact finsum_eq_sum_of_support_subset _ fun k hk => by
      by_contra hk'
      exact hk (h g' le_rfl p hp hp1.le k hk')

end IsWeights

end FurtherNotions.FlowSpace
