/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Maps
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Restriction of sections to a closed subspace

Over a closed embedding of locally compact Hausdorff bases every section of the pulled back
twisting is the pullback of a section: near each point a section is close to one that is constant
in a trivialization, a partition of unity glues these to a section that is right up to half the
norm, and the corrections form a convergent series.  The sections with pullback zero are the
extensions by zero from the open complement.  So the sections of the complement, of the whole
base and of the closed subspace form a short exact sequence.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.surjective_pullback`: restriction is surjective.
* `KTheory.CompactOperatorBundle.IsBundleMap.pullback_extend`: restriction kills the extensions
  by zero from a disjoint open set.
* `KTheory.CompactOperatorBundle.IsBundleMap.exists_extend_eq_of_pullback_eq_zero`: exactness.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ' : CompactOperatorBundle G X' H P'} {τ : CompactOperatorBundle G X H P}
  {f : X' → X} {F : P' → P}

namespace IsBundleMap

variable (hb : IsBundleMap τ' τ f F)

include hb

open Classical in
/-- Near the image of a point a section of the pulled back twisting is close to the pullback of a
family of operators that is constant in a trivialization. -/
theorem exists_local_approximation (hf : IsEmbedding f) (g : τ'.Sections) (y : X') {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (O : Set X) (c : P → H →L[ℂ] H), IsOpen O ∧ f y ∈ O ∧ ContinuousOn c (τ.proj ⁻¹' O) ∧
      (∀ q, IsCompactOperator (c q)) ∧
      (∀ q (u : unitary (H →L[ℂ] H)), c (τ.act q u) = star (u : H →L[ℂ] H) * c q * u) ∧
      (∀ q, ‖c q‖ ≤ ‖g‖) ∧ ∀ p, f (τ'.proj p) ∈ O → ‖g p - c (F p)‖ < ε := by
  obtain ⟨p₀, rfl⟩ := τ'.surjective_proj y
  obtain ⟨U, hU, hxU, φ, -, hφ₂⟩ := τ.exists_trivialization (τ.proj (F p₀))
  -- the operator of the value at `p₀` in the trivialization
  let T : H →L[ℂ] H := (φ ⟨F p₀, hxU⟩).2.inverse (g p₀)
  have hT : IsCompactOperator T :=
    Frame.isCompactOperator_inverse _ (g.isSection.2.1 p₀)
  have hTn : ‖T‖ ≤ ‖g‖ := by
    rw [← (φ ⟨F p₀, hxU⟩).2.norm_apply T, Frame.apply_inverse]
    exact g.norm_apply_le p₀
  let c : P → H →L[ℂ] H := fun q => if h : q ∈ τ.proj ⁻¹' U then (φ ⟨q, h⟩).2.1 T else 0
  have hcU : ∀ q (h : q ∈ τ.proj ⁻¹' U), c q = (φ ⟨q, h⟩).2.1 T := fun q h => dif_pos h
  have hcon : ContinuousOn c (τ.proj ⁻¹' U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Frame.continuous_iff_apply.1 (continuous_snd.comp φ.continuous) T hT).congr fun q => ?_
    rw [Set.domRestrict_apply, hcU q.1 q.2]
    rfl
  have hact : ∀ q (u : unitary (H →L[ℂ] H)),
      c (τ.act q u) = star (u : H →L[ℂ] H) * c q * u := fun q u => by
    by_cases h : q ∈ τ.proj ⁻¹' U
    · have h' : τ.act q u ∈ τ.proj ⁻¹' U := by rwa [Set.mem_preimage, τ.proj_act]
      rw [hcU q h, hcU _ h', hφ₂ ⟨q, h⟩ u h', Frame.act_apply]
    · have h' : τ.act q u ∉ τ.proj ⁻¹' U := by rwa [Set.mem_preimage, τ.proj_act]
      simp only [c, dif_neg h, dif_neg h', mul_zero, zero_mul]
  -- the set where the difference is small, and its image in the base
  let A : Set P' := {p | F p ∈ τ.proj ⁻¹' U ∧ ‖g p - c (F p)‖ < ε}
  have hA : IsOpen A := by
    have hW : IsOpen (F ⁻¹' (τ.proj ⁻¹' U)) :=
      (hU.preimage τ.continuous_proj).preimage hb.continuous_map
    exact ((g.isSection.1.continuousOn.sub (hcon.comp hb.continuous_map.continuousOn
      fun p hp => hp)).norm).isOpen_inter_preimage hW isOpen_Iio
  have hp₀ : p₀ ∈ A := by
    refine ⟨hxU, ?_⟩
    rw [hcU _ hxU, Frame.apply_inverse, sub_self, norm_zero]
    exact hε
  obtain ⟨V, hV, hVA⟩ := hf.isInducing.isOpen_iff.1 (τ'.isOpenMap_proj A hA)
  refine ⟨U ∩ V, c, hU.inter hV, ⟨hb.proj_map p₀ ▸ hxU, ?_⟩,
    hcon.mono fun q hq => hq.1, fun q => ?_, hact, fun q => ?_, fun p hp => ?_⟩
  · show τ'.proj p₀ ∈ f ⁻¹' V
    rw [hVA]
    exact ⟨p₀, hp₀, rfl⟩
  · by_cases h : q ∈ τ.proj ⁻¹' U
    · rw [hcU q h]
      exact Frame.isCompactOperator _ hT
    · simp only [c, dif_neg h]
      exact isCompactOperator_zero
  · by_cases h : q ∈ τ.proj ⁻¹' U
    · rw [hcU q h, Frame.norm_apply]
      exact hTn
    · simp only [c, dif_neg h, norm_zero]
      exact norm_nonneg g
  · have hpA : τ'.proj p ∈ τ'.proj '' A := hVA ▸ hp.2
    obtain ⟨p', ⟨-, hp'⟩, hpp⟩ := hpA
    rwa [norm_eq_of_proj_eq (τ := τ') (f := fun p => g p - c (F p)) (fun r u => by
      simp only [g.isSection.2.2.1, hb.map_act, hact, mul_sub, sub_mul]) hpp]

open Classical in
/-- A section of the pulled back twisting is the pullback of a section of no larger norm, up to
half its norm. -/
theorem exists_norm_pullback_sub_le [T2Space X] [LocallyCompactSpace X]
    (hf : IsClosedEmbedding f) (g : τ'.Sections) :
    ∃ s : τ.Sections, ‖s‖ ≤ ‖g‖ ∧ ‖g - hb.pullback hf.isProperMap s‖ ≤ ‖g‖ / 2 := by
  obtain hg | hg := (norm_nonneg g).eq_or_lt
  · exact ⟨0, by rw [norm_zero]; exact hg.le, by rw [map_zero, sub_zero, ← hg, zero_div]⟩
  obtain ⟨K, hK, hout⟩ := g.isSection.2.2.2 (‖g‖ / 2) (half_pos hg)
  choose O c hO hmem hcon hcc hact hcn hclose using
    fun y : X' => hb.exists_local_approximation hf.isEmbedding g y (half_pos hg)
  obtain ⟨t, -, hfin, hcov⟩ := (hK.image hf.continuous).elim_finite_subcover_image
    (b := K) (c := O) (fun y _ => hO y) (by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_biUnion hy (hmem y))
  have _ := hfin.fintype
  obtain ⟨ρ, hρO, hρc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    (hK.image hf.continuous) (fun i : t => O i.1) (fun i => hO i.1) (locallyFinite_of_finite _)
    (hcov.trans_eq (Set.biUnion_eq_iUnion t fun y _ => O y))
  have hle : ∀ x, ∑ i, ρ i x ≤ 1 := fun x =>
    (finsum_eq_sum_of_fintype fun i => ρ i x) ▸ ρ.sum_le_one x
  let s : P → H →L[ℂ] H := fun q => ∑ i : t, (ρ i (τ.proj q) : ℂ) • c i.1 q
  have hcont : Continuous s := continuous_finsetSum _ fun i _ => by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : τ.proj q ∈ O i.1
    · exact (Complex.continuous_ofReal.comp ((ρ i).continuous.comp
        τ.continuous_proj)).continuousAt.smul
          ((hcon i.1).continuousAt (((hO i.1).preimage τ.continuous_proj).mem_nhds hq))
    · refine (continuousAt_const (y := (0 : H →L[ℂ] H))).congr ?_
      filter_upwards [((isClosed_tsupport (ρ i)).isOpen_compl.preimage
        τ.continuous_proj).mem_nhds fun h => hq (hρO i h)] with q' hq'
      simp [image_eq_zero_of_notMem_tsupport hq']
  have hsec : τ.IsSection s := by
    refine ⟨hcont, fun q => ?_, fun q u => ?_, fun ε hε => ?_⟩
    · exact Finset.sum_induction _ (fun T : H →L[ℂ] H => IsCompactOperator T)
        (fun a b ha hb => ha.add hb) isCompactOperator_zero
        fun i _ => (hcc i.1 q).smul (ρ i (τ.proj q) : ℂ)
    · simp only [s, τ.proj_act, hact, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
        smul_mul_assoc]
    · refine ⟨⋃ i : t, tsupport (ρ i), isCompact_iUnion fun i => hρc i, fun q hq => ?_⟩
      have h0 : s q = 0 := Finset.sum_eq_zero fun i _ => by
        simp [image_eq_zero_of_notMem_tsupport fun h => hq (Set.mem_iUnion.2 ⟨i, h⟩)]
      rwa [h0, norm_zero]
  have hns : ∀ i q, ‖(ρ i (τ.proj q) : ℂ) • c i.1 q‖ ≤ ρ i (τ.proj q) * ‖g‖ := fun i q => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i _)]
    exact mul_le_mul_of_nonneg_left (hcn i.1 q) (ρ.nonneg i _)
  refine ⟨Sections.mk s hsec, (Sections.norm_le (norm_nonneg g)).2 fun q => ?_,
    (Sections.norm_le (half_pos hg).le).2 fun p => ?_⟩
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hns i q).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (norm_nonneg g) (hle _)
  · rw [Sections.sub_apply, pullback_apply, Sections.mk_apply]
    set x := τ.proj (F p) with hx
    have he : g p - s (F p) = ∑ i : t, (ρ i x : ℂ) • (g p - c i.1 (F p)) +
        ((1 - ∑ i : t, ρ i x : ℝ) : ℂ) • g p := by
      simp only [s, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_sum, sub_smul, one_smul, ← hx]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ i : t, (ρ i x : ℂ) • (g p - c i.1 (F p))‖ ≤
        (∑ i : t, ρ i x) * (‖g‖ / 2) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i x)]
      by_cases h0 : ρ i x = 0
      · simp [h0]
      refine mul_le_mul_of_nonneg_left (hclose i.1 p ?_).le (ρ.nonneg i x)
      rw [← hb.proj_map, ← hx]
      exact hρO i (subset_tsupport _ h0)
    have h2 : ‖((1 - ∑ i : t, ρ i x : ℝ) : ℂ) • g p‖ ≤
        (1 - ∑ i : t, ρ i x) * (‖g‖ / 2) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 (hle x))]
      by_cases hp : τ'.proj p ∈ K
      · have h : ∑ i : t, ρ i x = 1 := (finsum_eq_sum_of_fintype fun i => ρ i x) ▸
          ρ.sum_eq_one (x := x) ⟨_, hp, (hb.proj_map p).symm⟩
        simp [h]
      · exact mul_le_mul_of_nonneg_left (hout p hp).le (sub_nonneg.2 (hle x))
    linarith

/-- **Restriction of sections to a closed subspace is surjective.** -/
theorem surjective_pullback [T2Space X] [LocallyCompactSpace X] (hf : IsClosedEmbedding f) :
    Function.Surjective (hb.pullback hf.isProperMap) := fun g => by
  choose next hn herr using fun a => hb.exists_norm_pullback_sub_le hf a
  let r : ℕ → τ'.Sections := fun n =>
    Nat.rec g (fun _ a => a - hb.pullback hf.isProperMap (next a)) n
  have hr : ∀ n, ‖r n‖ ≤ ‖g‖ * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      refine (herr (r n)).trans ?_
      rw [pow_succ]
      linarith
  have hsum : Summable fun n => next (r n) :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left ‖g‖) fun n =>
      (hn (r n)).trans (hr n)
  have htend : Filter.Tendsto (fun n => g - r n) Filter.atTop (𝓝 g) := by
    have h0 : Filter.Tendsto (fun n => ‖g‖ * (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ‖g‖
    simpa using tendsto_const_nhds.sub (squeeze_zero_norm hr h0)
  refine ⟨∑' n, next (r n), tendsto_nhds_unique ?_ htend⟩
  have hpart : ∀ n, hb.pullback hf.isProperMap (∑ i ∈ Finset.range n, next (r i)) = g - r n := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih]
      show _ = g - (r n - hb.pullback hf.isProperMap (next (r n)))
      abel
  exact (((hb.continuous_pullback hf.isProperMap).tendsto _).comp
    hsum.hasSum.tendsto_sum_nat).congr hpart

variable {X₀ P₀ : Type*} [TopologicalSpace X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace P₀] [MulAction G P₀] {τ₀ : CompactOperatorBundle G X₀ H P₀}
  {i : X₀ → X} {I : P₀ → P}

/-- An extension by zero from an open set restricts to zero on a subspace that misses it. -/
theorem pullback_extend (hj : IsBundleMap τ₀ τ i I) [T2Space X] (hf : IsProperMap f)
    (hi : IsOpenEmbedding i) (hdisj : Disjoint (Set.range i) (Set.range f)) (s : τ₀.Sections) :
    hb.pullback hf (hj.extend hi s) = 0 := Sections.ext fun p => by
  rw [pullback_apply, Sections.zero_apply]
  exact hj.extend_apply_of_not_mem hi s fun h =>
    Set.disjoint_left.1 hdisj h ⟨τ'.proj p, (hb.proj_map p).symm⟩

/-- **A section that restricts to zero on a closed subspace is an extension by zero from the
open complement.** -/
theorem exists_extend_eq_of_pullback_eq_zero (hj : IsBundleMap τ₀ τ i I) [T2Space X]
    (hf : IsProperMap f) (hi : IsOpenEmbedding i) (hcov : Set.range i ∪ Set.range f = Set.univ)
    (s : τ.Sections) (hs : hb.pullback hf s = 0) : ∃ t, hj.extend hi t = s := by
  refine hj.exists_extend_eq hi s fun q hq => ?_
  have hqf : τ.proj q ∈ Set.range f :=
    (Set.eq_univ_iff_forall.1 hcov (τ.proj q)).resolve_left hq
  obtain ⟨p, rfl⟩ : q ∈ Set.range F := hb.range_eq ▸ hqf
  rw [← hb.pullback_apply hf, hs, Sections.zero_apply]

end IsBundleMap

end KTheory.CompactOperatorBundle
