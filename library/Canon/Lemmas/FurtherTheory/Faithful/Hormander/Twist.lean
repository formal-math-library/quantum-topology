/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Constant
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Inequality
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.VectorBundle.Basic

/-!
# Twists of a positive line bundle

Let `L` be a positive line bundle on a closed complex manifold and `E` a holomorphic line bundle.
Then `E` has a Hermitian metric, and `E ⊗ L ^ K` is a positive line bundle for all large `K`.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.IsFrameFamily`: the frames of a Hermitian line bundle `E`.
* `FurtherTheory.Faithful.PositiveLine.IsTwist`: the positive line bundle `E ⊗ L ^ K`.

## Main results

* `FurtherTheory.Faithful.PositiveLine.exists_isFrameFamily`: Hermitian metrics.
* `FurtherTheory.Faithful.PositiveLine.IsFrameFamily.exists_isTwist`: **twists are positive.**
-/

open Set Filter Matrix
open scoped Manifold ContDiff Topology ComplexOrder

noncomputable section

namespace FurtherTheory.Faithful.PositiveLine

variable {n m : ℕ} {M P ι : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {L : PositiveLine n m M P} {U : ι → Set M}
  {e : ι → M → ℂ}

variable (L U e) in
/-- The functions `e i` are frames of a Hermitian holomorphic line bundle over the sets `U i` of an
open cover, as multiples of a unit vector in every fibre: their quotients are holomorphic, and their
norms smooth. -/
structure IsFrameFamily : Prop where
  isOpen : ∀ i, IsOpen (U i)
  exists_mem : ∀ x, ∃ i, x ∈ U i
  ne_zero : ∀ i, ∀ x ∈ U i, e i x ≠ 0
  differentiableAt_div : ∀ i j x, ∀ z ∈ (L.chart x).target, (L.chart x).symm z ∈ U i →
    (L.chart x).symm z ∈ U j →
      DifferentiableAt ℂ (fun w => e i ((L.chart x).symm w) / e j ((L.chart x).symm w)) z
  contDiffAt_log : ∀ i x, ∀ z ∈ (L.chart x).target, (L.chart x).symm z ∈ U i →
    ContDiffAt ℝ ∞ (fun w => Real.log (‖e i ((L.chart x).symm w)‖ ^ 2)) z

/-- The frames of the dual line bundle. -/
theorem IsFrameFamily.inv (h : L.IsFrameFamily U e) : L.IsFrameFamily U fun i x => (e i x)⁻¹ where
  isOpen := h.isOpen
  exists_mem := h.exists_mem
  ne_zero i x hx := inv_ne_zero (h.ne_zero i x hx)
  differentiableAt_div i j x z hz hi hj := by
    simpa only [inv_div_inv] using h.differentiableAt_div j i x z hz hj hi
  contDiffAt_log i x z hz hi := by
    simpa only [norm_inv, inv_pow, Real.log_inv] using (h.contDiffAt_log i x z hz hi).neg

/-- **A holomorphic line bundle has a Hermitian metric**: its changes of frames are the quotients of
frames with smooth norms. -/
theorem exists_isFrameFamily [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 n) ∞ M]
    (L : PositiveLine n m M P) (E : VectorBundleCore ℂ M ℂ ι)
    (hE : ∀ i j x, ∀ z ∈ (L.chart x).target, (L.chart x).symm z ∈ E.baseSet i →
      (L.chart x).symm z ∈ E.baseSet j →
        DifferentiableAt ℂ (fun w => E.coordChange i j ((L.chart x).symm w) 1) z) :
    ∃ e : ι → M → ℂ, L.IsFrameFamily E.baseSet e ∧
      ∀ i j, ∀ x ∈ E.baseSet i ∩ E.baseSet j, e i x = E.coordChange i j x 1 * e j x := by
  have hmul {i j k : ι} {x : M} (hi : x ∈ E.baseSet i) (hj : x ∈ E.baseSet j)
      (hk : x ∈ E.baseSet k) :
      E.coordChange i j x 1 * E.coordChange j k x 1 = E.coordChange i k x 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact E.coordChange_comp i j k x ⟨⟨hi, hj⟩, hk⟩ 1
  have h0 {i j : ι} {x : M} (hi : x ∈ E.baseSet i) (hj : x ∈ E.baseSet j) :
      E.coordChange i j x 1 ≠ 0 := fun h => by
    have h1 := hmul hi hj hi
    rw [h, zero_mul, E.coordChange_self i x hi 1] at h1
    exact zero_ne_one h1
  -- the logarithms of the norms of the changes of frames
  let l (i j : ι) (x : M) : ℝ := Real.log (‖E.coordChange i j x 1‖ ^ 2)
  have hl {i j : ι} {x : M} (hi : x ∈ E.baseSet i) (hj : x ∈ E.baseSet j) :
      ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (l i j) x := by
    have hO := (L.chart x).isOpen_inter_preimage_symm
      ((E.isOpen_baseSet i).inter (E.isOpen_baseSet j))
    have hx := L.mem_source x
    have h1 := ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hO fun w hw =>
      (hE i j x w hw.1 hw.2.1 hw.2.2).differentiableWithinAt).restrict_scalars ℝ).contDiffAt
        (hO.mem_nhds (x := L.chart x x) ⟨(L.chart x).map_source hx, by
          rw [mem_preimage, (L.chart x).left_inv hx]
          exact ⟨hi, hj⟩⟩)
    have h2 : ContDiffAt ℝ ∞ (fun c : ℂ => Real.log (‖c‖ ^ 2))
        (E.coordChange i j ((L.chart x).symm (L.chart x x)) 1) := by
      refine (contDiff_norm_sq ℝ).contDiffAt.log ?_
      rw [(L.chart x).left_inv hx]
      simpa using h0 hi hj
    have h3 := ContDiffAt.comp (f := fun w => E.coordChange i j ((L.chart x).symm w) 1) _ h2 h1
    refine (h3.contMDiffAt.comp x ((L.contMDiffOn_chart x).contMDiffAt
      ((L.chart x).open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [(L.chart x).open_source.mem_nhds hx] with y hy
    simp only [l, Function.comp_apply, (L.chart x).left_inv hy]
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ E.baseSet
    E.isOpen_baseSet fun x _ => mem_iUnion.2 ⟨E.indexAt x, E.mem_baseSet_at x⟩
  let ρ (i : ι) (x : M) : ℝ := ∑ᶠ j, f j x • l i j x
  have hρ {i k : ι} {x : M} (hi : x ∈ E.baseSet i) (hk : x ∈ E.baseSet k) :
      ρ i x = l i k x + ρ k x := by
    have h1 (j : ι) : f j x • l i j x = f j x • l i k x + f j x • l k j x := by
      by_cases hj : x ∈ E.baseSet j
      · rw [← smul_add, ← Real.log_mul (by simpa using h0 hi hk) (by simpa using h0 hk hj),
          ← mul_pow, ← norm_mul, hmul hi hk hj]
      · have h2 : f j x = 0 := by_contra fun h => hj (hf j (subset_tsupport _ h))
        simp only [h2, zero_smul, add_zero]
    have hfin := f.locallyFinite.point_finite x
    simp only [ρ, h1]
    rw [finsum_add_distrib (hfin.subset fun j hj h => hj (by simp [h]))
      (hfin.subset fun j hj h => hj (by simp [h])), ← finsum_smul, f.sum_eq_one (mem_univ x),
      one_smul]
  let e (i : ι) (x : M) : ℂ := E.coordChange i (E.indexAt x) x 1 * Real.exp (ρ (E.indexAt x) x / 2)
  have he (i j : ι) (x : M) (hx : x ∈ E.baseSet i ∩ E.baseSet j) :
      e i x = E.coordChange i j x 1 * e j x := by
    rw [← mul_assoc, hmul hx.1 hx.2 (E.mem_baseSet_at x)]
  have he0 {i : ι} {x : M} (hi : x ∈ E.baseSet i) : e i x ≠ 0 :=
    mul_ne_zero (h0 hi (E.mem_baseSet_at x)) (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
  have hn {i : ι} {x : M} (hi : x ∈ E.baseSet i) : Real.log (‖e i x‖ ^ 2) = ρ i x := by
    have hx := E.mem_baseSet_at x
    rw [hρ hi hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow, Real.log_mul
      (by simpa using h0 hi hx) (by positivity), ← Real.exp_nat_mul, Real.log_exp]
    congr 1
    push_cast
    ring
  have hev {x : M} {z : Fin m → ℂ} (hz : z ∈ (L.chart x).target) {V : Set M} (hV : IsOpen V)
      (hzV : (L.chart x).symm z ∈ V) : ∀ᶠ w in 𝓝 z, (L.chart x).symm w ∈ V :=
    ((L.chart x).continuousAt_symm hz).eventually (hV.mem_nhds hzV)
  refine ⟨e, ⟨E.isOpen_baseSet, fun x => ⟨_, E.mem_baseSet_at x⟩, fun i x => he0,
    fun i j x z hz hi hj => (hE i j x z hz hi hj).congr_of_eventuallyEq ?_,
    fun i x z hz hi => ?_⟩, he⟩
  · filter_upwards [hev hz (E.isOpen_baseSet i) hi, hev hz (E.isOpen_baseSet j) hj] with w hi hj
    rw [he i j _ ⟨hi, hj⟩, mul_div_cancel_right₀ _ (he0 hj)]
  · have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (ρ i) ((L.chart x).symm z) :=
      f.contMDiffAt_finsum fun j hj => hl hi (hf j hj)
    refine ((h1.comp z ((L.contMDiffOn_symm x).contMDiffAt
      ((L.chart x).open_target.mem_nhds hz))).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hev hz (E.isOpen_baseSet i) hi] with w hw using hn hw

/-- The positive line bundle `L'` is the tensor product of the Hermitian line bundle with the frames
`e` and of the power `L ^ K`. -/
structure IsTwist (L : PositiveLine n m M P) (U : ι → Set M) (e : ι → M → ℂ) (K : ℕ)
    (L' : PositiveLine n m M P) : Prop where
  proj_eq : L'.proj = L.proj
  exists_frame : ∀ x, ∃ (i : ι) (y : M) (V : Set M) (hV : IsOpen V), V ⊆ U i ∧
    L'.chart x = (L.chart y).restrOpen V hV ∧
      ∀ p, L'.frame x p = e i (L.proj p) * L.frame y p ^ K

/-- **The twists of a positive line bundle** by a Hermitian holomorphic line bundle are positive for
all large exponents. -/
theorem IsFrameFamily.exists_isTwist [CompactSpace M] (h : L.IsFrameFamily U e) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ L', L.IsTwist U e K L' := by
  choose i hi using h.exists_mem
  -- the logarithm of the norm of the frame at a point, in the chart there
  let l (y : M) (w : Fin m → ℂ) : ℝ := Real.log (‖e (i y) ((L.chart y).symm w)‖ ^ 2)
  have hl (y : M) (w) (hw : w ∈ (L.chart y).target) (hwU : (L.chart y).symm w ∈ U (i y)) :
      ContDiffAt ℝ ∞ (l y) w := h.contDiffAt_log (i y) y w hw hwU
  have key (y : M) : ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U (i y) ∧ V ⊆ (L.chart y).source ∧ ∃ C : ℝ,
      ∀ r ≥ C, ∀ p ∈ V,
        ((r : ℂ) • levi (L.weight y) (L.chart y p) - levi (l y) (L.chart y p)).PosDef := by
    have hO := (L.chart y).isOpen_inter_preimage_symm (h.isOpen (i y))
    have hyO : L.chart y y ∈ (L.chart y).target ∩ (L.chart y).symm ⁻¹' U (i y) :=
      ⟨(L.chart y).map_source (L.mem_source y), by
        rw [mem_preimage, (L.chart y).left_inv (L.mem_source y)]
        exact hi y⟩
    obtain ⟨B, hB, hBO, hBc⟩ := LocallyCompactSpace.local_compact_nhds _ _ (hO.mem_nhds hyO)
    obtain ⟨C, hC⟩ := FurtherTheory.Faithful.exists_forall_posSemidef hBc
      ((continuousOn_levi (L.chart y).open_target (L.contDiffOn_weight y)).mono
        (hBO.trans inter_subset_left))
      ((continuousOn_levi hO fun w hw => (hl y w hw.1 hw.2).contDiffWithinAt).mono hBO)
      (fun w hw => L.posDef_levi y w (hBO hw).1) fun w hw =>
        isHermitian_levi (hl y w (hBO hw).1 (hBO hw).2)
    refine ⟨_, (L.chart y).isOpen_inter_preimage isOpen_interior,
      ⟨L.mem_source y, mem_interior_iff_mem_nhds.2 hB⟩, fun p hp => ?_, inter_subset_left, C + 1,
        fun r hr p hp => ?_⟩
    · have h1 := (hBO (interior_subset hp.2)).2
      rwa [mem_preimage, (L.chart y).left_inv hp.1] at h1
    · have h1 := Matrix.PosDef.posSemidef_add (hC (r - 1) (by linarith) _ (interior_subset hp.2))
        (L.posDef_levi y _ ((L.chart y).map_source hp.1))
      convert! h1 using 1
      push_cast
      module
  choose V hVo hyV hVU hVs C hC using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V fun y _ => (hVo y).mem_nhds (hyV y)
  have hc (x : M) : ∃ y ∈ t, x ∈ V y := by simpa using ht.2 (mem_univ x)
  choose c hct hcV using hc
  obtain ⟨b, hb⟩ := (t.finite_toSet.image C).bddAbove
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge b
  refine ⟨K₀, fun K hK => ?_⟩
  have hKC (x : M) : (K : ℝ) ≥ C (c x) :=
    (hb (mem_image_of_mem C (hct x))).trans (hK₀.trans (Nat.cast_le.2 hK))
  refine ⟨{
    proj := L.proj
    surjective_proj := L.surjective_proj
    chart := fun x => (L.chart (c x)).restrOpen (V (c x)) (hVo _)
    mem_source := fun x => ⟨hVs _ (hcV x), hcV x⟩
    contMDiffOn_chart := fun x => (L.contMDiffOn_chart (c x)).mono inter_subset_left
    contMDiffOn_symm := fun x => (L.contMDiffOn_symm (c x)).mono inter_subset_left
    differentiableOn_change := fun x y => (L.differentiableOn_change (c x) (c y)).mono
      fun z hz => ⟨hz.1.1, hz.2.1⟩
    frame := fun x p => e (i (c x)) (L.proj p) * L.frame (c x) p ^ K
    frame_ne_zero := fun x p hp =>
      mul_ne_zero (h.ne_zero _ _ (hVU _ hp.2)) (pow_ne_zero K (L.frame_ne_zero (c x) p hp.1))
    exists_frame_change := fun x y => by
      obtain ⟨G, hGd, hG⟩ := L.exists_frame_change (c x) (c y)
      refine ⟨fun w => e (i (c y)) ((L.chart (c x)).symm w) / e (i (c x)) ((L.chart (c x)).symm w) *
        G w ^ K, fun w hw => ?_, fun p hx hy => ?_⟩
      · exact ((h.differentiableAt_div _ _ (c x) w hw.1.1 (hVU _ hw.2.2)
          (hVU _ hw.1.2)).differentiableWithinAt).mul
            (((hGd w ⟨hw.1.1, hw.2.1⟩).mono fun z hz => ⟨hz.1.1, hz.2.1⟩).pow K)
      · have h0 := h.ne_zero _ _ (hVU _ hx.2)
        rw [hG p hx.1 hy.1]
        simp only [OpenPartialHomeomorph.coe_restrOpen]
        rw [(L.chart (c x)).left_inv hx.1, mul_pow]
        field_simp
    weight := fun x z => K * L.weight (c x) z - l (c x) z
    contDiffOn_weight := fun x z hz => by
      exact (contDiffAt_const.mul ((L.contDiffOn_weight (c x)).contDiffAt
        ((L.chart (c x)).open_target.mem_nhds hz.1))).contDiffWithinAt.sub
          (hl _ z hz.1 (hVU _ hz.2)).contDiffWithinAt
    norm_frame := fun x p hp => by
      have h0 := norm_pos_iff.2 (h.ne_zero _ _ (hVU _ hp.2))
      have h1 : l (c x) (L.chart (c x) (L.proj p)) = Real.log (‖e (i (c x)) (L.proj p)‖ ^ 2) := by
        simp only [l, (L.chart (c x)).left_inv hp.1]
      simp only [OpenPartialHomeomorph.coe_restrOpen]
      rw [h1, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm K, pow_mul,
        L.norm_frame (c x) p hp.1, ← Real.exp_nat_mul, neg_sub, sub_eq_add_neg, Real.exp_add,
        Real.exp_log (by positivity)]
      ring_nf
    posDef_levi := fun x z hz => by
      have h1 := hC (c x) K (hKC x) ((L.chart (c x)).symm z) hz.2
      rw [(L.chart (c x)).right_inv hz.1] at h1
      rwa [levi_mul_sub ((L.contDiffOn_weight (c x)).contDiffAt
        ((L.chart (c x)).open_target.mem_nhds hz.1)) (hl _ z hz.1 (hVU _ hz.2))] }, rfl,
    fun x => ⟨i (c x), c x, V (c x), hVo _, hVU _, rfl, fun _ => rfl⟩⟩

end FurtherTheory.Faithful.PositiveLine
