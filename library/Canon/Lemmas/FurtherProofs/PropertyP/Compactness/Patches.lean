/-
Patching families of gauges along an ultrafilter.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InvariantPartition
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Patching
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Transition
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Jets

/-!
# Patching families of gauges

A patch of a family of connections is an open set with twisted gauges in which the connections are
close to each other, in `L²` and in `L⁴`, along a filter. If finitely many patches cover a manifold,
the connections are close to each other modulo gauge transformations of the whole manifold: along an
ultrafilter the transition functions between tame gauges converge uniformly, so that the gauges can
be patched by a partition of unity.

## Main definitions

* `FurtherProofs.PropertyP.IsPatch`

## Main results

* `FurtherProofs.PropertyP.exists_gauge_of_isPatch`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {G : Type*} [Group G] [MulAction G M] (q : G → ℍ[ℝ])
  {κ : Type*} (l : Filter κ) (A : κ → Fin 4 → M → ℍ[ℝ])

/-- The open invariant set `U` carries twisted gauges in which the connections `A n` are close to
each other up to `ε`, for `n` in some set of the filter, and which are tame off the set `Z`. The
differences are bounded on closed subsets of `U`, and small off a compact set. -/
structure IsPatch (u : κ → M → ℍ[ℝ]) (U Z : Set M) (ε : ℝ≥0∞) : Prop where
  isOpen : IsOpen U
  smul_mem (g : G) : ∀ x ∈ U, g • x ∈ U
  isTwisted (n : κ) : IsTwisted q (u n)
  eventually_contMDiffAt : ∀ᶠ n in l, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u n) x ∧ ‖u n x‖ = 1
  isTame : ∀ x ∈ U \ Z, IsTame he l A u x
  exists_eLpNorm_le : ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
    eLpNorm (toForm (gaugeTransform e (u m) (A m) - gaugeTransform e (u n) (A n))) p
      ((frameVolume e).restrict U) ≤ ε
  exists_norm_le : ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ D : Set M, IsClosed D → D ⊆ U → ∃ C : ℝ, ∀ x ∈ D,
    ‖toForm (gaugeTransform e (u m) (A m) - gaugeTransform e (u n) (A n)) x‖ ≤ C
  exists_enorm_le : ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ x ∈ U \ K,
    ‖toForm (gaugeTransform e (u m) (A m) - gaugeTransform e (u n) (A n)) x‖ₑ ≤ ε

variable {he q A}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of a partition of unity live where two of its functions meet. -/
theorem frameDeriv_eq_zero_of_partition {ν : Type*} [Fintype ν] {w : ν → M → ℝ}
    (hw : ∀ x, ∑ k, w k x = 1) {k : ν} {x : M}
    (hx : ∀ m, m ≠ k → x ∉ tsupport (w k) ∩ tsupport (w m)) (i : Fin 4) :
    frameDeriv e i (w k) x = 0 := by
  by_cases hk : x ∈ tsupport (w k)
  · have h1 : w k =ᶠ[𝓝 x] fun _ => 1 := by
      have h2 : ∀ᶠ y in 𝓝 x, ∀ m, m ≠ k → w m y = 0 := eventually_all.2 fun m => by
        by_cases hm : m = k
        · exact Eventually.of_forall fun y h => absurd hm h
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx m hm ⟨hk, h⟩] with y hy _
          exact hy
      filter_upwards [h2] with y hy
      rw [← hw y, Finset.sum_eq_single k (fun m _ hm => hy m hm) (by simp)]
    rw [← frameDeriv_fun_const e i (1 : ℝ) x]
    simp only [frameDeriv]
    rw [h1.mfderiv_eq]
    rfl
  · exact frameDeriv_eq_zero_of_notMem_tsupport e i hk

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [Finite G]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [Finite G] in
/-- The transform of a connection by a smooth function is continuous. -/
theorem continuousOn_toForm_gaugeTransform (he : IsLocalFrameOn I E ∞ e univ) {U : Set M}
    (hU : IsOpen U) {u : M → ℍ[ℝ]}
    (hu : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) : ContinuousOn (toForm (gaugeTransform e u A)) U := by
  have h1 : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u U := fun x hx => (hu x hx).1.contMDiffWithinAt
  have h2 : ContinuousOn (fun x => (u x)⁻¹) U := h1.continuousOn.inv₀ fun x hx =>
    norm_ne_zero_iff.1 (by rw [(hu x hx).2]; exact one_ne_zero)
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
    ((h2.mul (hA i).1.continuous.continuousOn).mul h1.continuousOn).add
      (h2.mul (continuousOn_frameDeriv he hU h1 i)))

/-- **Patching families of gauges.**  If patches cover the manifold, and the sets off which their
gauges are tame are covered only once, then the connections are close to each other modulo gauge
transformations. -/
theorem exists_gauge_of_isPatch (ht : IsTwist e q) (hA : ∀ n, IsConnection I q (A n))
    {l : Ultrafilter κ} {ν : Type*} [Fintype ν] {u : ν → κ → M → ℍ[ℝ]} {U Z : ν → Set M}
    {ε : ν → ℝ≥0∞} (h : ∀ k, IsPatch he q l A (u k) (U k) (Z k) (ε k)) (hU : ⋃ k, U k = univ)
    (hZ : ∀ k m, k ≠ m → Disjoint (U k ∩ U m) (Z k))
    (hK : ∀ k m, k ≠ m → ∃ K, IsCompact K ∧ U k ∩ U m ⊆ K) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ gaugeGroup I q,
      IsClose e K (gaugeTransform e g (A m)) (A n) (4 * ∑ k, ε k + η) := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨w, hw, hw1⟩ := exists_invariant_partition (I := I) (fun g => ht.contMDiff_smul g)
    isClosed_univ (fun _ _ _ => mem_univ _) (fun k => (h k).isOpen)
    (fun k g x hx => (h k).smul_mem g x hx) hU.ge
  replace hw1 : ∀ x, ∑ k, w k x = 1 := fun x => hw1 x (mem_univ x)
  -- the region where two functions meet
  set L : ν → ν → Set M := fun k m => tsupport (w k) ∩ tsupport (w m) with hL
  have hLK : ∀ k m, k ≠ m → IsCompact (L k m) := fun k m hkm => by
    obtain ⟨K, hK, hKs⟩ := hK k m hkm
    exact hK.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_tsupport _))
      ((inter_subset_inter (hw k).2.2.2 (hw m).2.2.2).trans hKs)
  have hLU : ∀ k m, L k m ⊆ U k ∩ U m := fun k m => inter_subset_inter (hw k).2.2.2 (hw m).2.2.2
  set W : M → ℝ := fun x => ∑ i, ∑ k, ‖frameDeriv e i (w k) x‖ with hW
  have hWc : Continuous W := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) (hw k).1).continuous.norm
  have hW0 : HasCompactSupport W := by
    refine HasCompactSupport.intro (K := ⋃ k, ⋃ m, if k = m then ∅ else L k m)
      (isCompact_iUnion fun k => isCompact_iUnion fun m => ?_) fun x hx => ?_
    · split_ifs with hkm
      · exact isCompact_empty
      · exact hLK k m hkm
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
      rw [frameDeriv_eq_zero_of_partition hw1 (fun m hm hx' => hx ?_) i, norm_zero]
      exact mem_iUnion₂.2 ⟨k, m, by rwa [if_neg (Ne.symm hm)]⟩
  have hWp : ∀ p, eLpNorm W p (frameVolume e) ≠ ⊤ := fun p =>
    (hWc.memLp_of_hasCompactSupport hW0).eLpNorm_ne_top
  -- the constant
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt (b := η)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hWp 2, hWp 4⟩) :
      2 * (eLpNorm W 2 (frameVolume e) + eLpNorm W 4 (frameVolume e)) ≠ ⊤) hη.ne'
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ0 (by positivity)
  -- the transition functions
  have htrans : ∀ k m, ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ L k m,
      ‖star (u k i x) * u m i x - star (u k j x) * u m j x‖ ≤ δ' := fun k m => by
    by_cases hkm : k = m
    · subst hkm
      refine ⟨_, (h k).eventually_contMDiffAt, fun i hi j hj x hx => ?_⟩
      have h1 := fun i (hi : ∀ x ∈ U k, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u k i) x ∧ ‖u k i x‖ = 1) =>
        (hi x (hLU k k hx).1).2
      rw [star_eq_inv_of_norm (h1 i hi), star_eq_inv_of_norm (h1 j hj),
        inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [h1 i hi]; exact one_ne_zero)),
        inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [h1 j hj]; exact one_ne_zero)), sub_self,
        norm_zero]
      exact δ'.2
    · refine exists_forall_norm_transition_sub_le (he := he) (A := A) (hLK k m hkm)
        (fun x hx => (h k).isTame x ⟨(hLU k m hx).1, disjoint_left.1 (hZ k m hkm) (hLU k m hx)⟩)
        (fun x hx => (h m).isTame x ⟨(hLU k m hx).2, disjoint_left.1 (hZ m k (Ne.symm hkm))
          (hLU k m hx).symm⟩) (fun n i => (hA n i).1) (fun n i => (hA n i).2.1) hδ'0
  choose s hs hs' using htrans
  choose t ht' ht'' using fun k => (h k).exists_eLpNorm_le
  choose b hb' hb'' using fun k => (h k).exists_norm_le
  choose F hF c hc' hc'' using fun k => (h k).exists_enorm_le
  refine ⟨(⋃ k, F k) ∪ tsupport W, (isCompact_iUnion hF).union hW0, (⋂ k, ⋂ m, s k m) ∩
    ((⋂ k, t k ∩ (b k ∩ c k)) ∩ ⋂ k, {n | ∀ x ∈ U k, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u k n) x ∧
      ‖u k n x‖ = 1}), inter_mem (iInter_mem.2 fun k => iInter_mem.2 fun m => hs k m)
        (inter_mem (iInter_mem.2 fun k => inter_mem (ht' k) (inter_mem (hb' k) (hc' k)))
          (iInter_mem.2 fun k => (h k).eventually_contMDiffAt)), fun m hm n hn => ?_⟩
  have hm1 : ∀ k j, m ∈ s k j := fun k j => mem_iInter.1 (mem_iInter.1 hm.1 k) j
  have hn1 : ∀ k j, n ∈ s k j := fun k j => mem_iInter.1 (mem_iInter.1 hn.1 k) j
  have hm3 := fun k => mem_iInter.1 hm.2.2 k
  have hn3 := fun k => mem_iInter.1 hn.2.2 k
  obtain ⟨g, hg, hgle⟩ := exists_gauge_of_pieces (δ := δ') ht (fun i => (hA m i).2.1)
    (fun i => (hA n i).2.1) (fun k => ⟨(hw k).1, (hw k).2.1, (hw k).2.2.1⟩) hw1
    (u := fun k => u k m) (v := fun k => u k n)
    (fun k => ⟨(h k).isTwisted m, (h k).isTwisted n⟩) (fun k x hx => by
      obtain ⟨h1, h2⟩ := hm3 k x ((hw k).2.2.2 hx)
      exact ⟨h1, h2, hn3 k x ((hw k).2.2.2 hx)⟩) (by
        rw [← NNReal.coe_ofNat, ← NNReal.coe_one, ← NNReal.coe_div]
        exact NNReal.coe_le_coe.2 (min_le_right _ _))
    fun k j x hx => by
      have h1 := hs' k j n (hn1 k j) m (hm1 k j) x hx
      rwa [star_eq_inv_of_norm (hm3 k x (hLU k j hx).1).2,
        star_eq_inv_of_norm (hn3 k x (hLU k j hx).1).2] at h1
  set D : ν → M → FormSpace := fun k =>
    toForm (gaugeTransform e (u k m) (A m) - gaugeTransform e (u k n) (A n)) with hD
  set S : ν → Set M := fun k => tsupport (w k) with hS
  have hSc : ∀ k, IsClosed (S k) := fun k => isClosed_tsupport _
  have hSU : ∀ k, S k ⊆ U k := fun k => (hw k).2.2.2
  have hDm : ∀ k, AEStronglyMeasurable ((S k).indicator (D k)) (frameVolume e) := fun k => by
    refine (aestronglyMeasurable_indicator_iff (hSc k).measurableSet).2 ?_
    refine (ContinuousOn.mono ?_ (hSU k)).aestronglyMeasurable (hSc k).measurableSet
    exact (continuousOn_toForm_gaugeTransform he (h k).isOpen (hm3 k) (hA m)).sub
      (continuousOn_toForm_gaugeTransform he (h k).isOpen (hn3 k) (hA n))
  have hle : ∀ x, ‖toForm (gaugeTransform e g (A m) - A n) x‖ ≤
      ‖∑ k, 4 * ‖(S k).indicator (D k) x‖ + 2 * δ' * W x‖ := fun x => by
    refine le_trans ?_ (le_abs_self _)
    have h1 : ∀ a : FormSpace, ‖a‖ ≤ ∑ i, ‖a i‖ ∧ ∑ i, ‖a i‖ ≤ 2 * ‖a‖ := fun a => by
      have h2 := PiLp.norm_sq_eq_of_L2 _ a
      have h3 : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
      refine ⟨abs_le_of_sq_le_sq' (h2.trans_le (Finset.sum_sq_le_sq_sum_of_nonneg
        fun i _ => norm_nonneg _)) h3 |>.2, abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
      have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖a i‖)
      simp only [Finset.card_univ, Fintype.card_fin, ← h2] at h4
      rw [mul_pow]
      norm_num at h4 ⊢
      exact h4
    have h2 : ∀ k, w k x * ∑ i, ‖D k x i‖ ≤ 2 * ‖(S k).indicator (D k) x‖ := fun k => by
      by_cases hx : x ∈ S k
      · rw [indicator_of_mem hx]
        have h3 : w k x ≤ 1 := (hw1 x) ▸ Finset.single_le_sum (f := fun k => w k x)
          (fun k _ => (hw k).2.1 x) (Finset.mem_univ k)
        exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => norm_nonneg _) h3).trans (h1 _).2
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
        positivity
    refine (h1 _).1.trans ?_
    calc ∑ i, ‖toForm (gaugeTransform e g (A m) - A n) x i‖
        ≤ ∑ i, 2 * (∑ k, w k x * ‖D k x i‖ + (∑ k, ‖frameDeriv e i (w k) x‖) * δ') :=
          Finset.sum_le_sum fun i _ => (norm_gaugeTransform_sub (hg.2.1 x) i).trans_le (hgle i x)
      _ = 2 * ∑ k, w k x * ∑ i, ‖D k x i‖ + 2 * δ' * W x := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
          simp only [← Finset.mul_sum, hW]
          ring
      _ ≤ 2 * ∑ k, 2 * ‖(S k).indicator (D k) x‖ + 2 * δ' * W x := by
          gcongr 2 * ?_ + _
          exact Finset.sum_le_sum fun k _ => h2 k
      _ = _ := by
          rw [Finset.mul_sum]
          simp only [← mul_assoc]
          norm_num
  refine ⟨g, hg, ?_, fun p hp => ?_, fun x hx => ?_⟩
  · choose C hC using fun k => hb'' k m (mem_iInter.1 hm.2.1 k).2.1 n (mem_iInter.1 hn.2.1 k).2.1
      (S k) (hSc k) (hSU k)
    obtain ⟨B, hB⟩ := hWc.bounded_above_of_compact_support hW0
    refine ⟨∑ k, 4 * |C k| + 2 * δ' * B, fun x => (hle x).trans ((norm_add_le _ _).trans
      (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)) ?_))⟩
    · rw [norm_mul, norm_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      gcongr
      by_cases hx : x ∈ S k
      · rw [indicator_of_mem hx]
        exact (hC k x hx).trans (le_abs_self _)
      · rw [indicator_of_notMem hx, norm_zero]
        exact abs_nonneg _
    · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB x) (by positivity)
  swap
  · have h1 : W x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (.inr h)
    have h2 : ‖toForm (gaugeTransform e g (A m) - A n) x‖ₑ ≤
        ‖∑ k, 4 * ‖(S k).indicator (D k) x‖‖ₑ := by
      refine enorm_le_iff_norm_le.2 ((hle x).trans_eq ?_)
      rw [h1, mul_zero, add_zero]
    refine (h2.trans ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))).trans
      ((Finset.mul_sum _ _ _).symm.trans_le le_self_add)
    rw [enorm_mul, enorm_norm]
    refine mul_le_mul' (by simp [enorm]) ?_
    by_cases hxk : x ∈ S k
    · rw [indicator_of_mem hxk]
      exact hc'' k m (mem_iInter.1 hm.2.1 k).2.2 n (mem_iInter.1 hn.2.1 k).2.2 x
        ⟨hSU k hxk, fun h => hx (.inl (mem_iUnion.2 ⟨k, h⟩))⟩
    · rw [indicator_of_notMem hxk, enorm_zero]
      exact zero_le
  have hp1 : 1 ≤ p := by
    rcases hp with rfl | rfl <;> norm_num
  have hWp' : eLpNorm W p (frameVolume e) ≤
      eLpNorm W 2 (frameVolume e) + eLpNorm W 4 (frameVolume e) := by
    rcases hp with rfl | rfl
    · exact le_self_add
    · exact le_add_self
  calc eLpNorm (toForm (gaugeTransform e g (A m) - A n)) p (frameVolume e)
      ≤ eLpNorm (fun x => ∑ k, 4 * ‖(S k).indicator (D k) x‖ + 2 * δ' * W x) p (frameVolume e) :=
        eLpNorm_mono hle
    _ ≤ eLpNorm (fun x => ∑ k, 4 * ‖(S k).indicator (D k) x‖) p (frameVolume e) +
          eLpNorm (fun x => 2 * δ' * W x) p (frameVolume e) := by
        exact eLpNorm_add_le (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
          (hDm k).norm.const_mul 4) (hWc.aestronglyMeasurable.const_mul _) hp1
    _ ≤ ∑ k, 4 * ε k + η := by
        refine add_le_add ?_ ?_
        · have h1 := eLpNorm_sum_le (s := Finset.univ)
            (f := fun k x => 4 * ‖(S k).indicator (D k) x‖) (μ := frameVolume e)
            (fun k _ => (hDm k).norm.const_mul 4) hp1
          refine (le_of_eq ?_).trans (h1.trans (Finset.sum_le_sum fun k _ => ?_))
          · congr 1
            ext x
            simp
          · refine (eLpNorm_const_smul (4 : ℝ) (fun x => ‖(S k).indicator (D k) x‖) p _).trans_le ?_
            rw [eLpNorm_norm, eLpNorm_indicator_eq_eLpNorm_restrict (hSc k).measurableSet]
            refine mul_le_mul' (by simp [enorm]) ((eLpNorm_mono_measure _
              (Measure.restrict_mono (hSU k) le_rfl)).trans ?_)
            exact ht'' k m (mem_iInter.1 hm.2.1 k).1 n (mem_iInter.1 hn.2.1 k).1 p hp
        · refine (eLpNorm_const_smul (2 * δ' : ℝ) W p _).trans_le ?_
          refine le_trans ?_ hδ.le
          have h1 : ‖(2 * δ' : ℝ)‖ₑ = 2 * (δ' : ℝ≥0∞) := by
            rw [enorm_mul, Real.enorm_of_nonneg δ'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
            simp [enorm]
          rw [h1, mul_comm 2, mul_assoc]
          gcongr
          exact min_le_left _ _
    _ = _ := by rw [Finset.mul_sum]

end FurtherProofs.PropertyP
