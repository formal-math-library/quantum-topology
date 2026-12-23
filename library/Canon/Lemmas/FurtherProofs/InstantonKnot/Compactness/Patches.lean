/-
Patching families of gauges along an ultrafilter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Close
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Patching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Tame
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Patching families of gauges

A patch of a family of connections is an open set with gauges in which the connections are close to
each other, in `L²` and in `L⁴`, along a filter.  If finitely many patches cover a manifold, the
connections are close to each other modulo gauge transformations of the whole manifold: along an
ultrafilter the transition functions between tame gauges converge uniformly, so that the gauges can
be patched by a partition of unity.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsPatch`

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gauge_of_isPatch`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The derivatives of a partition of unity live where two of its functions meet. -/
theorem gradient_eq_zero_of_partition {n : ℕ} {T : MetricFrame I M n} {ν : Type*} [Fintype ν]
    {w : ν → M → ℝ} (hw : ∀ x, ∑ k, w k x = 1) {k : ν} {x : M}
    (hx : ∀ m, m ≠ k → x ∉ tsupport (w k) ∩ tsupport (w m)) :
    (MetricBundle.trivial T ℝ).gradient (w k) x = 0 := by
  by_cases hk : x ∈ tsupport (w k)
  · have h1 : w k =ᶠ[𝓝 x] fun _ => 1 := by
      have h2 : ∀ᶠ y in 𝓝 x, ∀ m, m ≠ k → w m y = 0 := eventually_all.2 fun m => by
        by_cases hm : m = k
        · exact Eventually.of_forall fun y h => absurd hm h
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx m hm ⟨hk, h⟩] with y hy _
          exact hy
      filter_upwards [h2] with y hy
      rw [← hw y, Finset.sum_eq_single k (fun m _ hm => hy m hm) (by simp)]
    ext i
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_congr_of_eventuallyEq h1,
      MetricBundle.deriv_trivial, frameDeriv_fun_const]
    rfl
  · exact MetricBundle.gradient_eq_zero_of_notMem_tsupport hk

omit [FiniteDimensional ℝ E] in
/-- The distance of two sections is continuous where they are smooth. -/
theorem MetricBundle.continuousAt_norm_sub {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {f g : M → V} {x : M}
    (hf : F.IsSmoothAt f x) (hg : F.IsSmoothAt g x) : ContinuousAt (fun y => ‖f y - g y‖) x := by
  have h : F.IsSmoothAt (fun y => f y - g y) x := (ContMDiffAt.sub hf hg).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => map_sub _ _ _)
  exact h.continuousAt_norm

namespace QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} (F : QuaternionBundle T) {κ : Type*} (l : Filter κ)
  (A : κ → M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])

/-- In the gauges `u n` the connections `A n` are close to each other up to `ε` on the open set `U`,
for `n` in some set of the filter, and tame off the set `Z`.  The differences are bounded on closed
subsets of `U`, and small off a compact set. -/
structure IsPatch (u : κ → M → ℍ[ℝ]) (U Z : Set M) (ε : ℝ≥0∞) : Prop where
  isOpen : IsOpen U
  eventually_isSmoothAt : ∀ᶠ n in l, ∀ x ∈ U, F.IsSmoothAt (u n) x ∧ ‖u n x‖ = 1
  isTame : ∀ x ∈ U \ Z, F.IsTame l A u x
  exists_eLpNorm_le : ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
    eLpNorm (F.gaugeTransform (u m) (A m) - F.gaugeTransform (u n) (A n)) p
      (T.volume.restrict U) ≤ ε
  exists_norm_le : ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ D : Set M, IsClosed D → D ⊆ U → ∃ C : ℝ, ∀ x ∈ D,
    ‖F.gaugeTransform (u m) (A m) x - F.gaugeTransform (u n) (A n) x‖ ≤ C
  exists_enorm_le : ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ x ∈ U \ K,
    ‖F.gaugeTransform (u m) (A m) x - F.gaugeTransform (u n) (A n) x‖ₑ ≤ ε

variable {F A} [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

/-- **Patching families of gauges.**  If patches cover the manifold, and the sets off which their
gauges are tame are covered only once, then the connections are close to each other modulo gauge
transformations. -/
theorem exists_gauge_of_isPatch (hA : ∀ n, F.IsConnection (A n)) {l : Ultrafilter κ} {ν : Type*}
    [Fintype ν] {u : ν → κ → M → ℍ[ℝ]} {U Z : ν → Set M} {ε : ν → ℝ≥0∞}
    (h : ∀ k, F.IsPatch l A (u k) (U k) (Z k) (ε k)) (hU : ⋃ k, U k = univ)
    (hZ : ∀ k m, k ≠ m → Disjoint (U k ∩ U m) (Z k))
    (hK : ∀ k m, k ≠ m → ∃ K, IsCompact K ∧ U k ∩ U m ⊆ K) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ F.gaugeGroup,
      T.IsClose K (F.gaugeTransform g (A m)) (A n) (2 * ∑ k, ε k + η) := by
  classical
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U
    (fun k => (h k).isOpen) hU.ge
  set w : ν → M → ℝ := fun k => f k
  have hw (k : ν) : ContMDiff I 𝓘(ℝ) ∞ (w k) := (f k).contMDiff
  have hw0 (k : ν) (x : M) : 0 ≤ w k x := f.nonneg k x
  have hwU (k : ν) : tsupport (w k) ⊆ U k := hf k
  have hw1 (x : M) : ∑ k, w k x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ x)
  -- the region where two functions meet
  set L : ν → ν → Set M := fun k m => tsupport (w k) ∩ tsupport (w m) with hL
  have hLK (k m : ν) (hkm : k ≠ m) : IsCompact (L k m) := by
    obtain ⟨K, hK, hKs⟩ := hK k m hkm
    exact hK.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_tsupport _))
      ((inter_subset_inter (hwU k) (hwU m)).trans hKs)
  have hLU (k m : ν) : L k m ⊆ U k ∩ U m := inter_subset_inter (hwU k) (hwU m)
  set W : M → ℝ := fun x => ∑ k, ‖(MetricBundle.trivial T ℝ).gradient (w k) x‖ with hW
  have hWc : Continuous W := continuous_finsetSum _ fun k _ => continuous_iff_continuousAt.2
    fun x => (MetricBundle.isSmoothAt_trivial.2 (hw k x)).gradient.continuousAt_norm
  have hW0 : HasCompactSupport W := by
    refine HasCompactSupport.intro (K := ⋃ k, ⋃ m, if k = m then ∅ else L k m)
      (isCompact_iUnion fun k => isCompact_iUnion fun m => ?_) fun x hx => ?_
    · split_ifs with hkm
      · exact isCompact_empty
      · exact hLK k m hkm
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [gradient_eq_zero_of_partition hw1 fun m hm hx' => hx ?_, norm_zero]
      exact mem_iUnion₂.2 ⟨k, m, by rwa [if_neg (Ne.symm hm)]⟩
  have hWp (p : ℝ≥0∞) : eLpNorm W p T.volume ≠ ⊤ :=
    (hWc.memLp_of_hasCompactSupport hW0).eLpNorm_ne_top
  -- the constant
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt (b := η)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hWp 2, hWp 4⟩) :
      2 * (eLpNorm W 2 T.volume + eLpNorm W 4 T.volume) ≠ ⊤) hη.ne'
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ0 (by positivity)
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  -- the transition functions
  have htrans (k m : ν) : ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ L k m,
      ‖(u k i x)⁻¹ * u m i x - (u k j x)⁻¹ * u m j x‖ ≤ δ' := by
    by_cases hkm : k = m
    · subst hkm
      refine ⟨_, (h k).eventually_isSmoothAt, fun i hi j hj x hx => ?_⟩
      rw [inv_mul_cancel₀ (h0 (hi x (hLU k k hx).1).2),
        inv_mul_cancel₀ (h0 (hj x (hLU k k hx).1).2), sub_self, norm_zero]
      exact δ'.2
    · exact exists_forall_norm_transition_sub_le (F := F) (A := A) (hLK k m hkm)
        (fun x hx => (h k).isTame x ⟨(hLU k m hx).1, disjoint_left.1 (hZ k m hkm) (hLU k m hx)⟩)
        (fun x hx => (h m).isTame x ⟨(hLU k m hx).2, disjoint_left.1 (hZ m k (Ne.symm hkm))
          (hLU k m hx).symm⟩) hA hδ'0
  choose s hs hs' using htrans
  choose t ht' ht'' using fun k => (h k).exists_eLpNorm_le
  choose b hb' hb'' using fun k => (h k).exists_norm_le
  choose G hG c hc' hc'' using fun k => (h k).exists_enorm_le
  refine ⟨(⋃ k, G k) ∪ tsupport W, (isCompact_iUnion hG).union hW0, (⋂ k, ⋂ m, s k m) ∩
    ((⋂ k, t k ∩ (b k ∩ c k)) ∩ ⋂ k, {n | ∀ x ∈ U k, F.IsSmoothAt (u k n) x ∧ ‖u k n x‖ = 1}),
    inter_mem (iInter_mem.2 fun k => iInter_mem.2 fun m => hs k m)
      (inter_mem (iInter_mem.2 fun k => inter_mem (ht' k) (inter_mem (hb' k) (hc' k)))
        (iInter_mem.2 fun k => (h k).eventually_isSmoothAt)), fun m hm n hn => ?_⟩
  have hm1 (k j : ν) : m ∈ s k j := mem_iInter.1 (mem_iInter.1 hm.1 k) j
  have hn1 (k j : ν) : n ∈ s k j := mem_iInter.1 (mem_iInter.1 hn.1 k) j
  have hm3 (k : ν) := mem_iInter.1 hm.2.2 k
  have hn3 (k : ν) := mem_iInter.1 hn.2.2 k
  obtain ⟨g, hg, hgle⟩ := exists_gauge_of_pieces (F := F) (δ := δ') (hA m).2 (hA n).2
    (fun k => ⟨hw k, hw0 k⟩) hw1 (u := fun k => u k m) (v := fun k => u k n)
    (fun k x hx => ⟨hm3 k x (hwU k hx), hn3 k x (hwU k hx)⟩) (by
      rw [← NNReal.coe_ofNat, ← NNReal.coe_one, ← NNReal.coe_div]
      exact NNReal.coe_le_coe.2 (min_le_right _ _))
    fun k j x hx => hs' k j n (hn1 k j) m (hm1 k j) x hx
  set D : ν → M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun k =>
    F.gaugeTransform (u k m) (A m) - F.gaugeTransform (u k n) (A n) with hD
  set S : ν → Set M := fun k => tsupport (w k) with hS
  have hSc (k : ν) : IsClosed (S k) := isClosed_tsupport _
  have hDm (k : ν) : AEStronglyMeasurable ((S k).indicator fun x => ‖D k x‖) T.volume := by
    refine (aestronglyMeasurable_indicator_iff (hSc k).measurableSet).2 ?_
    refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) (hSc k).measurableSet
    have hxU := (h k).isOpen.mem_nhds (hwU k hx)
    exact (MetricBundle.continuousAt_norm_sub
      ((hA m).isSmoothAt_gaugeTransform (eventually_of_mem hxU (hm3 k))).1
      ((hA n).isSmoothAt_gaugeTransform (eventually_of_mem hxU (hn3 k))).1).continuousWithinAt
  have hle (x : M) : ‖F.gaugeTransform g (A m) x - A n x‖ ≤
      ‖∑ k, 2 * (S k).indicator (fun x => ‖D k x‖) x + 2 * δ' * W x‖ := by
    refine (hgle x).trans (le_trans (le_of_eq_of_le (b := 2 * ∑ k, w k x * ‖D k x‖ + 2 * δ' * W x)
      (by simp only [hD, hW, Pi.sub_apply]; ring) (add_le_add_left ?_ _)) (le_abs_self _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ two_pos.le
    by_cases hx : x ∈ S k
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hw1 x) ▸ Finset.single_le_sum
        (f := fun k => w k x) (fun k _ => hw0 k x) (Finset.mem_univ k))
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, indicator_of_notMem hx]
  have hS0 (k : ν) (x : M) : 0 ≤ (S k).indicator (fun x => ‖D k x‖) x :=
    indicator_nonneg (fun _ _ => norm_nonneg _) _
  refine ⟨g, hg, ?_, fun p hp => ?_, fun x hx => ?_⟩
  · choose C hC using fun k => hb'' k m (mem_iInter.1 hm.2.1 k).2.1 n (mem_iInter.1 hn.2.1 k).2.1
      (S k) (hSc k) (hwU k)
    obtain ⟨B, hB⟩ := hWc.bounded_above_of_compact_support hW0
    refine ⟨∑ k, 2 * |C k| + 2 * δ' * B, fun x => (hle x).trans ((norm_add_le _ _).trans
      (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)) ?_))⟩
    · rw [norm_mul, Real.norm_of_nonneg two_pos.le, Real.norm_of_nonneg (hS0 k x)]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      by_cases hx : x ∈ S k
      · rw [indicator_of_mem hx]
        exact (hC k x hx).trans (le_abs_self _)
      · rw [indicator_of_notMem hx]
        exact abs_nonneg _
    · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB x) (by positivity)
  · have hp1 : 1 ≤ p := by
      rcases hp with rfl | rfl <;> norm_num
    have hWp' : eLpNorm W p T.volume ≤ eLpNorm W 2 T.volume + eLpNorm W 4 T.volume := by
      rcases hp with rfl | rfl
      · exact le_self_add
      · exact le_add_self
    calc eLpNorm (fun x => F.gaugeTransform g (A m) x - A n x) p T.volume
        ≤ eLpNorm (fun x => ∑ k, 2 * (S k).indicator (fun x => ‖D k x‖) x + 2 * δ' * W x) p
            T.volume := eLpNorm_mono hle
      _ ≤ eLpNorm (fun x => ∑ k, 2 * (S k).indicator (fun x => ‖D k x‖) x) p T.volume +
            eLpNorm (fun x => 2 * δ' * W x) p T.volume :=
          eLpNorm_add_le (Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hDm k).const_mul 2)
            (hWc.aestronglyMeasurable.const_mul _) hp1
      _ ≤ ∑ k, 2 * ε k + η := by
          refine add_le_add ?_ ?_
          · have h1 := eLpNorm_sum_le (s := Finset.univ)
              (f := fun k x => 2 * (S k).indicator (fun x => ‖D k x‖) x) (μ := T.volume)
              (fun k _ => (hDm k).const_mul 2) hp1
            refine (le_of_eq ?_).trans (h1.trans (Finset.sum_le_sum fun k _ => ?_))
            · congr 1
              ext x
              simp
            · refine (eLpNorm_const_smul (2 : ℝ) ((S k).indicator fun x => ‖D k x‖) p
                _).trans_le (mul_le_mul' (by simp [enorm]) ?_)
              rw [eLpNorm_indicator_eq_eLpNorm_restrict (hSc k).measurableSet, eLpNorm_norm]
              exact (eLpNorm_mono_measure _ (Measure.restrict_mono (hwU k) le_rfl)).trans
                (ht'' k m (mem_iInter.1 hm.2.1 k).1 n (mem_iInter.1 hn.2.1 k).1 p hp)
          · refine (eLpNorm_const_smul (2 * δ' : ℝ) W p _).trans_le (le_trans ?_ hδ.le)
            have h1 : ‖(2 * δ' : ℝ)‖ₑ = 2 * (δ' : ℝ≥0∞) := by
              rw [enorm_mul, Real.enorm_of_nonneg δ'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
              simp [enorm]
            rw [h1, mul_comm 2, mul_assoc]
            gcongr
            exact min_le_left _ _
      _ = _ := by rw [Finset.mul_sum]
  · have h1 : W x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (.inr h)
    have h2 : ‖F.gaugeTransform g (A m) x - A n x‖ₑ ≤
        ‖∑ k, 2 * (S k).indicator (fun x => ‖D k x‖) x‖ₑ := by
      refine enorm_le_iff_norm_le.2 ((hle x).trans_eq ?_)
      rw [h1, mul_zero, add_zero]
    refine (h2.trans ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))).trans
      ((Finset.mul_sum _ _ _).symm.trans_le le_self_add)
    rw [enorm_mul]
    refine mul_le_mul' (by simp [enorm]) ?_
    by_cases hxk : x ∈ S k
    · rw [indicator_of_mem hxk, enorm_norm]
      exact hc'' k m (mem_iInter.1 hm.2.1 k).2.2 n (mem_iInter.1 hn.2.1 k).2.2 x
        ⟨hwU k hxk, fun h => hx (.inl (mem_iUnion.2 ⟨k, h⟩))⟩
    · rw [indicator_of_notMem hxk, enorm_zero]
      exact zero_le

end QuaternionBundle

end FurtherProofs.InstantonKnot
