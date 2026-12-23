/-
A proper invariant metric for a proper cocompact action.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Invariant proper metrics

Let a group with a proper length act on a metrizable space, so that the translates of a compact set
cover the space and only finitely many translates of a compact set meet it.  Then the space has a
proper metric that the group preserves.  In it the translates of the compact set are as far from
each other as the elements of the group, up to a constant.

## Main results

* `FurtherNotions.FlowSpace.exists_invariant_metric`
* `FurtherNotions.FlowSpace.exists_dist_eq_max`: a metric that an involution preserves.
-/

open Set Filter Topology TopologicalSpace
open scoped Pointwise

namespace FurtherNotions.FlowSpace

variable {G X : Type*} [Group G] [MulAction G X]

/-- The weight of the translate by `h` of a bump function among all translates. -/
noncomputable def weight (χ : X → ℝ) (h : G) (x : X) : ℝ :=
  χ (h⁻¹ • x) / ∑ᶠ k : G, χ (k⁻¹ • x)

/-- The mean length, seen from `g`, of the elements whose translates of the bump function do not
vanish at the point. -/
noncomputable def meanLength (ℓ : G → ℕ) (χ : X → ℝ) (g : G) (x : X) : ℝ :=
  ∑ᶠ h : G, ℓ (g⁻¹ * h) * weight χ h x

section Weights

variable {χ : X → ℝ} {F : Finset G} {x y : X} {ℓ : G → ℕ}

theorem finsum_eq_sum (hx : ∀ h ∉ F, χ (h⁻¹ • x) = 0) :
    ∑ᶠ h : G, χ (h⁻¹ • x) = ∑ h ∈ F, χ (h⁻¹ • x) :=
  finsum_eq_sum_of_support_subset _ fun h hh => by
    by_contra hF
    exact hh (hx h hF)

theorem meanLength_eq_sum (hx : ∀ h ∉ F, χ (h⁻¹ • x) = 0) (g : G) :
    meanLength ℓ χ g x = ∑ h ∈ F, ℓ (g⁻¹ * h) * weight χ h x :=
  finsum_eq_sum_of_support_subset _ fun h hh => by
    by_contra hF
    exact hh (by simp [weight, hx h hF])

theorem sum_weight (hx : ∀ h ∉ F, χ (h⁻¹ • x) = 0) (h0 : ∑ᶠ h : G, χ (h⁻¹ • x) ≠ 0) :
    ∑ h ∈ F, weight χ h x = 1 := by
  simp only [weight]
  rw [← Finset.sum_div, ← finsum_eq_sum hx, div_self h0]

theorem meanLength_smul (γ g : G) (x : X) :
    meanLength ℓ χ g (γ • x) = meanLength ℓ χ (γ⁻¹ * g) x := by
  have h1 : ∑ᶠ k : G, χ (k⁻¹ • γ • x) = ∑ᶠ k : G, χ (k⁻¹ • x) := by
    rw [← finsum_comp_equiv (Equiv.mulLeft γ)]
    simp [mul_smul]
  rw [meanLength, ← finsum_comp_equiv (Equiv.mulLeft γ)]
  refine finsum_congr fun h => ?_
  simp only [Equiv.coe_mulLeft, weight, h1]
  simp [mul_smul, mul_assoc]

theorem abs_length_sub_le (hinv : ∀ g, ℓ g⁻¹ = ℓ g) (hmul : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h)
    (g h : G) : |(ℓ (g⁻¹ * h) : ℝ) - ℓ g| ≤ ℓ h := by
  have h1 := hmul (g⁻¹ * h) h⁻¹
  have h2 := hmul g⁻¹ h
  rw [mul_inv_cancel_right, hinv, hinv] at h1
  rw [hinv] at h2
  have h1 : (ℓ g : ℝ) ≤ ℓ (g⁻¹ * h) + ℓ h := by exact_mod_cast h1
  have h2 : (ℓ (g⁻¹ * h) : ℝ) ≤ ℓ g + ℓ h := by exact_mod_cast h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The mean lengths of two points differ by a bounded amount, wherever they are seen from. -/
theorem abs_meanLength_sub_le (hinv : ∀ g, ℓ g⁻¹ = ℓ g) (hmul : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h)
    (hx : ∀ h ∉ F, χ (h⁻¹ • x) = 0) (hy : ∀ h ∉ F, χ (h⁻¹ • y) = 0)
    (hx0 : ∑ᶠ h : G, χ (h⁻¹ • x) ≠ 0) (hy0 : ∑ᶠ h : G, χ (h⁻¹ • y) ≠ 0) (g : G) :
    |meanLength ℓ χ g x - meanLength ℓ χ g y| ≤
      ∑ h ∈ F, ℓ h * |weight χ h x - weight χ h y| := by
  have h1 : meanLength ℓ χ g x - meanLength ℓ χ g y =
      ∑ h ∈ F, ((ℓ (g⁻¹ * h) : ℝ) - ℓ g) * (weight χ h x - weight χ h y) := by
    have : ∑ h ∈ F, (ℓ g : ℝ) * (weight χ h x - weight χ h y) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_weight hx hx0, sum_weight hy hy0, sub_self,
        mul_zero]
    simp only [sub_mul, Finset.sum_sub_distrib, this, sub_zero]
    rw [meanLength_eq_sum hx, meanLength_eq_sum hy, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_length_sub_le hinv hmul g h) (abs_nonneg _)

/-- The mean length of a point seen from `g` is the length of `g`, up to a bounded amount. -/
theorem abs_meanLength_sub_length_le (hinv : ∀ g, ℓ g⁻¹ = ℓ g)
    (hmul : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h) (hχ : ∀ x, 0 ≤ χ x) (hx : ∀ h ∉ F, χ (h⁻¹ • x) = 0)
    (hx0 : ∑ᶠ h : G, χ (h⁻¹ • x) ≠ 0) (g : G) :
    |meanLength ℓ χ g x - ℓ g| ≤ ∑ h ∈ F, (ℓ h : ℝ) := by
  have hw : ∀ h ∈ F, 0 ≤ weight χ h x := fun h _ => div_nonneg (hχ _) <| by
    rw [finsum_eq_sum hx]
    exact Finset.sum_nonneg fun _ _ => hχ _
  have h1 : meanLength ℓ χ g x - ℓ g = ∑ h ∈ F, ((ℓ (g⁻¹ * h) : ℝ) - ℓ g) * weight χ h x := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [meanLength_eq_sum hx, ← Finset.mul_sum, sum_weight hx hx0, mul_one]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  rw [abs_mul, abs_of_nonneg (hw h hh), ← mul_one (ℓ h : ℝ)]
  refine mul_le_mul (abs_length_sub_le hinv hmul g h) ?_ (hw h hh) (Nat.cast_nonneg _)
  rw [← sum_weight hx hx0]
  exact Finset.single_le_sum hw hh

/-- Some element whose translate of the bump function does not vanish at the point has at most the
mean length. -/
theorem exists_length_le_meanLength (hχ : ∀ x, 0 ≤ χ x) (hx : ∀ h ∉ F, χ (h⁻¹ • x) = 0)
    (hx0 : ∑ᶠ h : G, χ (h⁻¹ • x) ≠ 0) (g : G) :
    ∃ h, χ (h⁻¹ • x) ≠ 0 ∧ (ℓ (g⁻¹ * h) : ℝ) ≤ meanLength ℓ χ g x := by
  classical
  have hF : ∀ h ∉ F.filter fun h => χ (h⁻¹ • x) ≠ 0, χ (h⁻¹ • x) = 0 := fun h hh => by
    by_contra h0
    exact hh (Finset.mem_filter.2 ⟨by_contra fun h1 => h0 (hx h h1), h0⟩)
  set F' := F.filter fun h => χ (h⁻¹ • x) ≠ 0
  have h1 := sum_weight hF hx0
  have hne : F'.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨h, hh, hle⟩ := Finset.exists_le_of_sum_le hne
    (f := fun h => ℓ (g⁻¹ * h) * weight χ h x) (g := fun h => meanLength ℓ χ g x * weight χ h x)
    (by rw [← Finset.mul_sum, h1, mul_one, meanLength_eq_sum hF])
  have h0 := (Finset.mem_filter.1 hh).2
  refine ⟨h, h0, le_of_mul_le_mul_right hle (div_pos ((hχ _).lt_of_ne' h0) ?_)⟩
  refine lt_of_le_of_ne ?_ hx0.symm
  rw [finsum_eq_sum hx]
  exact Finset.sum_nonneg fun _ _ => hχ _

end Weights

/-- A bump function times a function of the distance varies little. -/
theorem abs_bump_sub_bump_le [PseudoMetricSpace X] {χ : X → ℝ} (hχ : ∀ x, 0 ≤ χ x) (x y z : X) :
    |χ x * (2 - min 1 (dist x z)) - χ y * (2 - min 1 (dist y z))| ≤
      2 * |χ x - χ y| + χ y * dist x y := by
  have h1 : χ x * (2 - min 1 (dist x z)) - χ y * (2 - min 1 (dist y z)) =
      (χ x - χ y) * (2 - min 1 (dist x z)) + χ y * (min 1 (dist y z) - min 1 (dist x z)) := by ring
  have h2 : |2 - min 1 (dist x z)| ≤ 2 := by
    have := min_le_left 1 (dist x z)
    have := le_min zero_le_one (dist_nonneg (x := x) (y := z))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |min 1 (dist y z) - min 1 (dist x z)| ≤ dist x y := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [dist_comm x y]
    exact abs_dist_sub_le y x z
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (hχ y)]
    exact mul_le_mul_of_nonneg_left h3 (hχ y)

/-- **Invariant proper metrics.** -/
theorem exists_invariant_metric [TopologicalSpace X] [MetrizableSpace X] [ContinuousConstSMul G X]
    {ℓ : G → ℕ} (hinv : ∀ g, ℓ g⁻¹ = ℓ g) (hmul : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h)
    (hball : ∀ n, {g | ℓ g ≤ n}.Finite) {K : Set X} (hK : IsCompact K)
    (hcover : ∀ x, ∃ g : G, g⁻¹ • x ∈ interior K)
    (hfin : ∀ C : Set X, IsCompact C → {g : G | ∃ x ∈ C, g • x ∈ C}.Finite) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
      @ProperSpace X m.toPseudoMetricSpace ∧
      (∀ (g : G) (x y : X), m.dist (g • x) (g • y) = m.dist x y) ∧
      ∃ c : ℝ, ∀ (g h : G) (x y : X), x ∈ K → y ∈ K →
        |m.dist (g • x) (h • y) - ℓ (g⁻¹ * h)| ≤ c := by
  classical
  let m₀ := metrizableSpaceMetric X
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨g, hg⟩ := hcover x
    refine ⟨g • K, hK.smul g, ?_⟩
    have h1 : g • interior K ∈ 𝓝 x :=
      (isOpen_interior.smul g).mem_nhds (mem_smul_set_iff_inv_smul_mem.2 hg)
    exact mem_of_superset h1 (smul_set_mono interior_subset)⟩
  obtain ⟨χ, hχK, -, hχc, hχ⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  -- the elements whose translates of the support meet a compact set
  have hsupp : ∀ C : Set X, IsCompact C → ∃ F : Finset G, ∀ x ∈ C, ∀ h ∉ F, χ (h⁻¹ • x) = 0 := by
    intro C hC
    refine ⟨(hfin _ (hC.union hχc)).inv.toFinset, fun x hx h hh => ?_⟩
    by_contra h0
    refine hh ((Set.Finite.mem_toFinset _).2 ?_)
    exact ⟨x, Or.inl hx, Or.inr (subset_tsupport _ h0)⟩
  have hsum : ∀ x : X, ∑ᶠ h : G, χ (h⁻¹ • x) ≠ 0 := fun x => by
    obtain ⟨F, hF⟩ := hsupp {x} isCompact_singleton
    obtain ⟨g, hg⟩ := hcover x
    have hg1 : χ (g⁻¹ • x) = 1 := hχK (interior_subset hg)
    have hgF : g ∈ F := by
      by_contra h
      simp [hF x rfl g h] at hg1
    rw [finsum_eq_sum (hF x rfl)]
    refine (zero_lt_one.trans_le ?_).ne'
    rw [← hg1]
    exact Finset.single_le_sum (f := fun h => χ (h⁻¹ • x)) (fun h _ => (hχ _).1) hgF
  -- the functions that give the metric
  let I : Type _ := (G × X) ⊕ G
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  let f : X → I → ℝ := fun x => Sum.elim
    (fun p => χ (p.1⁻¹ • x) * (2 - min 1 (dist (p.1⁻¹ • x) p.2)))
    fun g => meanLength ℓ χ g x - ℓ g
  have hf1 : ∀ x p, f x (Sum.inl p) ∈ Icc 0 2 := fun x p => by
    have h1 := min_le_left 1 (dist (p.1⁻¹ • x) p.2)
    have h2 := le_min zero_le_one (dist_nonneg (x := p.1⁻¹ • x) (y := p.2))
    have h3 := hχ (p.1⁻¹ • x)
    exact ⟨mul_nonneg h3.1 (by linarith), by
      change χ (p.1⁻¹ • x) * (2 - min 1 (dist (p.1⁻¹ • x) p.2)) ≤ 2
      nlinarith [h3.1, h3.2]⟩
  have hf : ∀ x, ∃ C, ∀ i, ‖f x i‖ ≤ C := by
    intro x
    obtain ⟨F, hF⟩ := hsupp {x} isCompact_singleton
    refine ⟨max 2 (∑ h ∈ F, (ℓ h : ℝ)), fun i => ?_⟩
    rcases i with p | g
    · have := hf1 x p
      exact le_max_of_le_left (abs_le.2 ⟨by linarith [this.1], this.2⟩)
    · exact le_max_of_le_right
        (abs_meanLength_sub_length_le hinv hmul (fun x => (hχ x).1) (hF x rfl) (hsum x) g)
  choose C hC using hf
  let Φ : X → BoundedContinuousFunction I ℝ := fun x =>
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (f x) (C x) (hC x)
  have hΦi : ∀ x y i, |f x i - f y i| ≤ dist (Φ x) (Φ y) := fun x y i =>
    (BoundedContinuousFunction.dist_coe_le_dist (f := Φ x) (g := Φ y) i)
  have hΦ : IsEmbedding Φ := by
    refine (isInducing_iff_nhds.2 fun x => le_antisymm (tendsto_iff_comap.1 ?_) ?_).isEmbedding
    · obtain ⟨N, hN, hNx⟩ := exists_compact_mem_nhds x
      obtain ⟨F, hF⟩ := hsupp N hN
      have hw : ∀ h : G, ContinuousAt (weight χ h) x := fun h => by
        have h1 : ContinuousAt (fun y => χ (h⁻¹ • y) / ∑ k ∈ F, χ (k⁻¹ • y)) x := by
          refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
          rw [← finsum_eq_sum (hF x (mem_of_mem_nhds hNx))]
          exact hsum x
        refine h1.congr ?_
        filter_upwards [hNx] with y hy
        rw [weight, finsum_eq_sum (hF y hy)]
      let e : X → ℝ := fun y => ∑ h ∈ F, (2 * |χ (h⁻¹ • y) - χ (h⁻¹ • x)| +
        χ (h⁻¹ • x) * dist (h⁻¹ • y) (h⁻¹ • x)) + ∑ h ∈ F, ℓ h * |weight χ h y - weight χ h x|
      have hec : ContinuousAt e x := by fun_prop
      have he0 : e x = 0 := by simp [e]
      have he1 : ∀ y, ∀ h ∈ F, 0 ≤ 2 * |χ (h⁻¹ • y) - χ (h⁻¹ • x)| +
          χ (h⁻¹ • x) * dist (h⁻¹ • y) (h⁻¹ • x) := fun y h _ =>
        add_nonneg (by positivity) (mul_nonneg (hχ _).1 dist_nonneg)
      have he2 : ∀ y, 0 ≤ ∑ h ∈ F, ℓ h * |weight χ h y - weight χ h x| := fun y =>
        Finset.sum_nonneg fun _ _ => by positivity
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
        dist_nonneg) ?_ (he0 ▸ hec.tendsto))
      filter_upwards [hNx] with y hy
      refine (BoundedContinuousFunction.dist_le
        (add_nonneg (Finset.sum_nonneg (he1 y)) (he2 y))).2 fun i => ?_
      change |f y i - f x i| ≤ _
      rcases i with ⟨g, z⟩ | g
      · refine le_add_of_le_of_nonneg ?_ (he2 y)
        by_cases hg : g ∈ F
        · exact (abs_bump_sub_bump_le (fun x => (hχ x).1) _ _ z).trans
            (Finset.single_le_sum (he1 y) hg)
        · simp only [f, Sum.elim_inl, hF y hy g hg, hF x (mem_of_mem_nhds hNx) g hg, zero_mul,
            sub_zero, abs_zero]
          exact Finset.sum_nonneg (he1 y)
      · refine le_add_of_nonneg_of_le (Finset.sum_nonneg (he1 y)) ?_
        simp only [f, Sum.elim_inr, sub_sub_sub_cancel_right]
        exact abs_meanLength_sub_le hinv hmul (hF y hy) (hF x (mem_of_mem_nhds hNx)) (hsum y)
          (hsum x) g
    · intro V hV
      obtain ⟨g, hg⟩ := hcover x
      have h1 : (g • ·) ⁻¹' V ∈ 𝓝 (g⁻¹ • x) :=
        (continuous_const_smul g).continuousAt.preimage_mem_nhds (by simpa using hV)
      obtain ⟨ε, hε, hV⟩ := Metric.mem_nhds_iff.1 h1
      refine ⟨Metric.ball (Φ x) (min 1 ε), Metric.ball_mem_nhds _ (by positivity), fun y hy => ?_⟩
      have h2 := (hΦi y x (Sum.inl (g, g⁻¹ • x))).trans_lt hy
      simp only [f, Sum.elim_inl, hχK (interior_subset hg), dist_self, Pi.one_apply] at h2
      have h3 := (abs_lt.1 h2).1
      have h4 := (hχ (g⁻¹ • y)).2
      have h5 := min_le_left 1 (dist (g⁻¹ • y) (g⁻¹ • x))
      have h6 : min 1 (dist (g⁻¹ • y) (g⁻¹ • x)) < min 1 ε := by
        rw [min_eq_right zero_le_one] at h3
        nlinarith
      have h7 := hV (a := g⁻¹ • y) (Metric.mem_ball.2 (lt_of_not_ge fun h =>
        h6.not_ge (min_le_min_left 1 h)))
      simpa using h7
  have hΦs : ∀ (g : G) (x y : X), dist (Φ (g • x)) (Φ (g • y)) ≤ dist (Φ x) (Φ y) := by
    intro g x y
    refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun i => ?_
    change |f (g • x) i - f (g • y) i| ≤ _
    rcases i with ⟨h, z⟩ | h
    · refine le_of_eq_of_le ?_ (hΦi x y (Sum.inl (g⁻¹ * h, z)))
      simp [f, mul_smul]
    · refine le_of_eq_of_le ?_ (hΦi x y (Sum.inr (g⁻¹ * h)))
      simp [f, meanLength_smul]
  refine ⟨hΦ.comapMetricSpace, rfl, @ProperSpace.mk _ hΦ.comapMetricSpace.toPseudoMetricSpace
    fun x r => ?_, fun g x y => le_antisymm (hΦs g x y) ?_, ?_⟩
  · -- a ball lies in finitely many translates of the support
    obtain ⟨F, hF⟩ := hsupp {x} isCompact_singleton
    set M := ∑ h ∈ F, (ℓ h : ℝ)
    have hfin : {h : G | (ℓ h : ℝ) ≤ r + M + ℓ 1}.Finite :=
      (hball ⌊r + M + ℓ 1⌋₊).subset fun h hh => Nat.le_floor hh
    refine (hfin.isCompact_biUnion fun h _ => hχc.smul h).of_isClosed_subset
      (@Metric.isClosed_closedBall _ hΦ.comapMetricSpace.toPseudoMetricSpace _ _) fun y hy => ?_
    obtain ⟨F', hF'⟩ := hsupp {y} isCompact_singleton
    obtain ⟨h, h0, hle⟩ := exists_length_le_meanLength (ℓ := ℓ) (fun x => (hχ x).1) (hF' y rfl)
      (hsum y) 1
    have h1 := (hΦi y x (Sum.inr 1)).trans hy
    have h2 := abs_meanLength_sub_length_le hinv hmul (fun x => (hχ x).1) (hF x rfl) (hsum x) 1
    simp only [f, Sum.elim_inr, sub_sub_sub_cancel_right] at h1
    rw [inv_one, one_mul] at hle
    refine mem_biUnion (x := h) ?_ (mem_smul_set_iff_inv_smul_mem.2 (subset_tsupport _ h0))
    change (ℓ h : ℝ) ≤ r + M + ℓ 1
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  · have := hΦs g⁻¹ (g • x) (g • y)
    rwa [inv_smul_smul, inv_smul_smul] at this
  · obtain ⟨F, hF⟩ := hsupp K hK
    set M := ∑ h ∈ F, (ℓ h : ℝ)
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hm : ∀ x ∈ K, ∀ g, |meanLength ℓ χ g x - ℓ g| ≤ M := fun x hx g =>
      abs_meanLength_sub_length_le hinv hmul (fun x => (hχ x).1) (hF x hx) (hsum x) g
    refine ⟨2 * M + 2 + ℓ 1, fun g h x y hx hy => ?_⟩
    change |dist (Φ (g • x)) (Φ (h • y)) - ℓ (g⁻¹ * h)| ≤ _
    refine abs_le.2 ⟨?_, sub_le_iff_le_add'.2 ((BoundedContinuousFunction.dist_le
      (by positivity)).2 fun i => ?_)⟩
    · have h1 := hΦi (g • x) (h • y) (Sum.inr g)
      simp only [f, Sum.elim_inr, sub_sub_sub_cancel_right, meanLength_smul, inv_mul_cancel] at h1
      have h2 := (abs_le.1 (hm x hx 1)).2
      have h3 := (abs_le.1 (hm y hy (h⁻¹ * g))).1
      have h4 : ℓ (h⁻¹ * g) = ℓ (g⁻¹ * h) := by rw [← hinv]; congr 1; group
      rw [h4] at h3
      linarith [(abs_le.1 h1).1]
    · have h0 := Nat.cast_nonneg (α := ℝ) (ℓ 1)
      change |f (g • x) i - f (h • y) i| ≤ _
      rcases i with p | k
      · have h1 := hf1 (g • x) p
        have h2 := hf1 (h • y) p
        have h3 := Nat.cast_nonneg (α := ℝ) (ℓ (g⁻¹ * h))
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      · simp only [f, Sum.elim_inr, sub_sub_sub_cancel_right, meanLength_smul]
        have h1 := abs_le.1 (hm x hx (g⁻¹ * k))
        have h2 := abs_le.1 (hm y hy (h⁻¹ * k))
        have h3 : |(ℓ (g⁻¹ * k) : ℝ) - ℓ (h⁻¹ * k)| ≤ ℓ (g⁻¹ * h) := by
          have := abs_length_sub_le hinv hmul (h⁻¹ * k) (h⁻¹ * g)
          rwa [← hinv (h⁻¹ * g), ← hinv ((h⁻¹ * k)⁻¹ * (h⁻¹ * g)),
            show ((h⁻¹ * k)⁻¹ * (h⁻¹ * g))⁻¹ = g⁻¹ * k by group,
            show (h⁻¹ * g)⁻¹ = g⁻¹ * h by group] at this
        have h3 := abs_le.1 h3
        exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The distance of two points or of their images, whichever is larger, is a proper metric for the
same topology.  An involution preserves it. -/
theorem exists_dist_eq_max {X : Type*} [t : TopologicalSpace X] {m : MetricSpace X}
    (hm : m.toUniformSpace.toTopologicalSpace = t) (hp : @ProperSpace X m.toPseudoMetricSpace)
    {R : X → X} (hR : Continuous R) :
    ∃ m' : MetricSpace X, m'.toUniformSpace.toTopologicalSpace = t ∧
      @ProperSpace X m'.toPseudoMetricSpace ∧
      ∀ x y, m'.dist x y = max (m.dist x y) (m.dist (R x) (R y)) := by
  subst hm
  let m' := (isEmbedding_graph hR).comapMetricSpace fun x => (x, R x)
  refine ⟨m', rfl, @ProperSpace.mk _ m'.toPseudoMetricSpace fun x r => ?_, fun _ _ => rfl⟩
  exact (@isCompact_closedBall _ m.toPseudoMetricSpace hp x r).of_isClosed_subset
    (@Metric.isClosed_closedBall _ m'.toPseudoMetricSpace _ _)
    fun y hy => show m.dist y x ≤ r from (le_max_left _ _).trans hy

end FurtherNotions.FlowSpace
