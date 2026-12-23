import Canon.Lemmas.FoundationalLemmas.FixedPoints.JoinStages
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.CompactOpen

/-!
# Milnor's join deforms into its stages

The weights `max (0, tᵢ - i (t₀ + ⋯ + tᵢ₋₁))`, divided by their sum, give an equivariant map of the
infinite join to itself that lands near every point in one finite stage, and the straight segments
to it from the identity are equivariant too.  So a family of maps that is continuous on each stage
gives, after this map, a continuous map, and a map out of the join is homotopic to its composite
with it.

## Main definitions

* `FoundationalLemmas.FixedPoints.mix`: the equivariant homotopy.
* `FoundationalLemmas.FixedPoints.cutoff`: its end.

## Main results

* `FoundationalLemmas.FixedPoints.continuous_comp_cutoff`.
* `FoundationalLemmas.FixedPoints.continuous_comp_slice`: composition with the stages of a homotopy
  is continuous in the map and the time together.
-/

open Set Topology Function MilnorJoin unitInterval

noncomputable section

namespace FoundationalLemmas.FixedPoints

variable {G : Type*}

section One

variable [One G]

/-- The weight `max (0, tᵢ - i (t₀ + ⋯ + tᵢ₋₁))`. -/
def cutWeight (x : Point G) (i : ℕ) : ℝ :=
  max 0 (x.weight i - i * ∑ j ∈ Finset.range i, x.weight j)

/-- The sum of the cut weights. -/
def cutSum (x : Point G) : ℝ := ∑ᶠ i, cutWeight x i

/-- The cut weights are nonnegative. -/
theorem cutWeight_nonneg (x : Point G) (i : ℕ) : 0 ≤ cutWeight x i := le_max_left _ _

/-- A weight is at most one. -/
theorem weight_le_one (x : Point G) (i : ℕ) : x.weight i ≤ 1 := by
  rw [← x.sum_weight]
  exact single_le_finsum i x.finite_support x.weight_nonneg

/-- A cut weight vanishes where the weight does. -/
theorem cutWeight_eq_zero {x : Point G} {i : ℕ} (h : x.weight i = 0) : cutWeight x i = 0 := by
  refine max_eq_left ?_
  rw [h, zero_sub, neg_nonpos]
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => x.weight_nonneg j)

/-- Only finitely many cut weights of a point are nonzero. -/
theorem finite_support_cutWeight (x : Point G) : (support (cutWeight x)).Finite :=
  x.finite_support.subset fun _ hi h => hi (cutWeight_eq_zero h)

/-- The sum of the cut weights is positive. -/
theorem cutSum_pos (x : Point G) : 0 < cutSum x := by
  classical
  have hne : ∃ i, x.weight i ≠ 0 := by
    by_contra h
    push Not at h
    exact absurd x.sum_weight (by simp [h])
  have hfirst : cutWeight x (Nat.find hne) = x.weight (Nat.find hne) := by
    rw [cutWeight, Finset.sum_eq_zero fun j hj =>
      not_not.1 (Nat.find_min hne (Finset.mem_range.1 hj)), mul_zero, sub_zero,
      max_eq_right (x.weight_nonneg _)]
  refine lt_of_lt_of_le ?_ (single_le_finsum (Nat.find hne) (finite_support_cutWeight x)
    (cutWeight_nonneg x))
  rw [hfirst]
  exact lt_of_le_of_ne (x.weight_nonneg _) (Ne.symm (Nat.find_spec hne))

open Classical in
/-- The point at the time `t` of the segment from `x` to the point with the normalised cut
weights. -/
def mix (q : Point G × I) : Point G :=
  Point.mk (fun i => (1 - q.2.1) * q.1.weight i + q.2.1 * (cutWeight q.1 i / cutSum q.1))
    (fun i => if (1 - q.2.1) * q.1.weight i + q.2.1 * (cutWeight q.1 i / cutSum q.1) = 0 then 1
      else q.1.coord i)
    (fun i => add_nonneg (mul_nonneg (sub_nonneg.2 q.2.2.2) (q.1.weight_nonneg i))
      (mul_nonneg q.2.2.1 (div_nonneg (cutWeight_nonneg _ _) (cutSum_pos _).le)))
    (q.1.finite_support.subset fun i hi h => hi (by
      simp only [h, cutWeight_eq_zero h, mul_zero, zero_div, add_zero]))
    (by
      have h1 : (support fun i => (1 - q.2.1) * q.1.weight i).Finite :=
        q.1.finite_support.subset fun i hi h => hi (by simp only [h, mul_zero])
      have h2 : (support fun i => q.2.1 * (cutWeight q.1 i / cutSum q.1)).Finite :=
        (finite_support_cutWeight q.1).subset
          fun i hi h => hi (by simp only [h, zero_div, mul_zero])
      rw [finsum_add_distrib h1 h2, ← mul_finsum, q.1.sum_weight, ← mul_finsum]
      simp only [div_eq_mul_inv]
      rw [← finsum_mul]
      rw [← cutSum, mul_inv_cancel₀ (cutSum_pos _).ne']
      ring)
    (fun i hi => if_pos hi)

/-- The weights of the segment. -/
theorem mix_weight (x : Point G) (t : I) (i : ℕ) :
    (mix (x, t)).weight i = (1 - t.1) * x.weight i + t.1 * (cutWeight x i / cutSum x) := rfl

/-- Where a weight of the segment does not vanish, the coordinate is the old one and the old
weight does not vanish. -/
theorem mix_coord {x : Point G} {t : I} {i : ℕ} (h : (mix (x, t)).weight i ≠ 0) :
    x.weight i ≠ 0 ∧ (mix (x, t)).coord i = x.coord i :=
  ⟨fun h0 => h (by rw [mix_weight, h0, cutWeight_eq_zero h0]; simp), if_neg h⟩

/-- The segment starts at `x`. -/
theorem mix_zero (x : Point G) : mix (x, 0) = x := by
  refine Point.ext (funext fun i => by simp [mix_weight]) (funext fun i => ?_)
  by_cases h : x.weight i = 0
  · rw [x.coord_eq_one i h]
    exact (mix (x, 0)).coord_eq_one i (by simp [mix_weight, h])
  · exact (mix_coord (by simpa [mix_weight] using h)).2

variable [TopologicalSpace G]

/-- The cut weights are continuous. -/
theorem continuous_cutWeight (i : ℕ) : Continuous fun x : Point G => cutWeight x i :=
  continuous_const.max ((continuous_weight i).sub
    (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_weight j)))

/-- Near every point the cut weights vanish from one index on. -/
theorem exists_nhds_cutWeight_eq_zero (x₀ : Point G) :
    ∃ N, ∃ V : Set (Point G), IsOpen V ∧ x₀ ∈ V ∧ ∀ x ∈ V, ∀ i, N ≤ i → cutWeight x i = 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_bound x₀
  refine ⟨max N₀ 2, {x | 1 / 2 < ∑ j ∈ Finset.range (max N₀ 2), x.weight j},
    isOpen_lt continuous_const (continuous_finsetSum _ fun j _ => continuous_weight j), ?_,
    fun x hx i hi => max_eq_left (sub_nonpos.2 ?_)⟩
  · show (1 : ℝ) / 2 < _
    rw [sum_range_weight x₀ fun i hi => hN₀ i (le_of_max_le_left hi)]
    norm_num
  · have h1 : ∑ j ∈ Finset.range (max N₀ 2), x.weight j ≤ ∑ j ∈ Finset.range i, x.weight j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi)
        fun j _ _ => x.weight_nonneg j
    have h2 : (2 : ℝ) ≤ i := by exact_mod_cast le_of_max_le_right hi
    have hx' : (1 : ℝ) / 2 < ∑ j ∈ Finset.range (max N₀ 2), x.weight j := hx
    nlinarith [weight_le_one x i]

/-- The sum of the cut weights is continuous. -/
theorem continuous_cutSum : Continuous (cutSum : Point G → ℝ) := by
  refine continuous_finsum (fun i => continuous_cutWeight i) fun x₀ => ?_
  obtain ⟨N, V, hV, hx₀, hN⟩ := exists_nhds_cutWeight_eq_zero x₀
  refine ⟨V, hV.mem_nhds hx₀, (finite_lt_nat N).subset ?_⟩
  rintro i ⟨x, hx, hxV⟩
  exact not_le.1 fun hi => hx (hN x hxV i hi)

/-- The segment is continuous. -/
theorem continuous_mix : Continuous (mix : Point G × I → Point G) := by
  refine continuous_iff.2 fun i => ⟨?_, ?_⟩
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_weight i).comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd).mul
        (((continuous_cutWeight i).comp continuous_fst).div (continuous_cutSum.comp continuous_fst)
          fun q => (cutSum_pos q.1).ne'))
  · exact ((continuousOn_coord i).comp continuous_fst.continuousOn
      fun q hq => (mix_coord hq).1).congr fun q hq => (mix_coord hq).2

/-- The end of the segments. -/
def cutoff : C(Point G, Point G) :=
  ⟨fun x => mix (x, 1), continuous_mix.comp (continuous_id.prodMk continuous_const)⟩

/-- Near every point the end of the segments lies in one stage. -/
theorem exists_nhds_cutoff_mem_stage (x₀ : Point G) :
    ∃ N, ∃ V : Set (Point G), IsOpen V ∧ x₀ ∈ V ∧ MapsTo cutoff V (stage G N) := by
  obtain ⟨N, V, hV, hx₀, hN⟩ := exists_nhds_cutWeight_eq_zero x₀
  refine ⟨N, V, hV, hx₀, fun x hx i hi => ?_⟩
  change (mix (x, (1 : I))).weight i = 0
  simp [mix_weight, hN x hx i hi]

/-- A map that is continuous on every stage, after the end of the segments, is continuous. -/
theorem continuous_comp_cutoff {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {F : P × Point G → X} (hF : ∀ N, ContinuousOn F (univ ×ˢ stage G N)) :
    Continuous fun z : P × Point G => F (z.1, cutoff z.2) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨N, V, hV, hz, hVN⟩ := exists_nhds_cutoff_mem_stage z.2
  refine ContinuousOn.continuousAt (s := univ ×ˢ V) ?_
    ((isOpen_univ.prod hV).mem_nhds ⟨trivial, hz⟩)
  exact (hF N).comp (continuous_fst.prodMk (cutoff.continuous.comp continuous_snd)).continuousOn
    fun w hw => ⟨trivial, hVN hw.2⟩

end One

section Group

variable [Group G]

/-- The segments are equivariant. -/
theorem mix_smul (g : G) (x : Point G) (t : I) : mix (g • x, t) = g • mix (x, t) := by
  have hw : (mix (g • x, t)).weight = (mix (x, t)).weight := by
    funext i
    simp only [mix_weight, cutWeight, cutSum, smul_weight]
  refine Point.ext hw (funext fun i => ?_)
  by_cases h : (mix (x, t)).weight i = 0
  · rw [smul_coord, if_pos h]
    exact (mix (g • x, t)).coord_eq_one i (congrFun hw i ▸ h)
  · obtain ⟨hx, hc⟩ := mix_coord h
    rw [smul_coord_of_ne h, hc, (mix_coord (show (mix (g • x, t)).weight i ≠ 0 by rwa [hw])).2,
      smul_coord_of_ne hx]

/-- The end of the segments is equivariant. -/
theorem cutoff_smul [TopologicalSpace G] (g : G) (x : Point G) :
    cutoff (g • x) = g • cutoff x :=
  mix_smul g x 1

end Group

/-- Composition with the stages of a homotopy of a space `E` is continuous in the map and the
time together. -/
theorem continuous_comp_slice {E Z T : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    [TopologicalSpace T] [LocallyCompactSpace T] {h : E × T → E} (hh : Continuous h) :
    Continuous fun q : C(E, Z) × T =>
      q.1.comp ⟨fun e => h (e, q.2), hh.comp (continuous_id.prodMk continuous_const)⟩ := by
  refine continuous_iff_continuousAt.2 fun ⟨φ, t⟩ => ?_
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK W hW hKW => ?_
  obtain ⟨U, V, -, hV, hKU, htV, hUV⟩ := generalized_tube_lemma hK isCompact_singleton
    ((hW.preimage φ.continuous).preimage hh) (s := K) (t := {t})
    (fun ⟨e, t'⟩ ⟨he, ht'⟩ => by
      obtain rfl : t' = t := ht'
      exact hKW he)
  obtain ⟨T₀, hT₀, hT₀V, hT₀c⟩ := local_compact_nhds (hV.mem_nhds (htV rfl))
  have hmem : MapsTo φ (h '' (K ×ˢ T₀)) W := by
    rintro _ ⟨⟨e, t'⟩, ⟨he, ht'⟩, rfl⟩
    exact hUV ⟨hKU he, hT₀V ht'⟩
  filter_upwards [prod_mem_nhds (ContinuousMap.eventually_mapsTo
    ((hK.prod hT₀c).image hh) hW hmem) hT₀] with q hq
  exact fun e he => hq.1 (mem_image_of_mem h ⟨he, hq.2⟩)

end FoundationalLemmas.FixedPoints
