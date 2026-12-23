/-
Bundles of quaternion algebras with nearly the same gluing maps are isomorphic.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NearestTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste

/-!
# Bundles with nearly the same gluing maps

Let two bundles of quaternion algebras be isomorphic with a third one over the sets of the same open
cover.  The isomorphisms differ by automorphisms of the third bundle over the overlaps.  If these
are near each other for both bundles, then the bundles are isomorphic: the mean of the composites of
the isomorphisms, taken with partitions of unity, is near an isomorphism at each point.

## Main definitions

* `FurtherProofs.InstantonKnot.meanMap`: the mean of the composites.
* `FurtherProofs.InstantonKnot.ratioMap`: the automorphisms over the overlaps, multiplied by the
  functions of the partition.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsAtlas`: isomorphisms of a bundle with parts of
  another one, and a partition of unity.

## Main results

* `FurtherProofs.InstantonKnot.exists_forall_det_meanMap_pos`: if the automorphisms over the
  overlaps are near each other, then the mean is near an isomorphism.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsAtlas.isCovered_nearestTurn`: **the isomorphism
  of the bundles**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The values of a linear map on the basis of the quaternions. -/
def basisValues (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => L (quaternionBasis i)

private theorem norm_basisValues_le (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ‖basisValues L‖ ≤ 2 * ‖L‖ := by
  rw [basisValues, PiLp.norm_eq_of_L2]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  refine (Finset.sum_le_card_nsmul _ _ (‖L‖ ^ 2) fun i _ => ?_).trans_eq ?_
  · gcongr
    exact (L.le_opNorm _).trans_eq (by rw [quaternionBasis.norm_eq_one, mul_one])
  · simp
    ring

/-- A linear map with small values on the basis is small. -/
theorem opNorm_le_of_forall_quaternionBasis {L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {ε : ℝ}
    (h : ∀ i, ‖L (quaternionBasis i)‖ ≤ ε / 4) : ‖L‖ ≤ ε := by
  refine L.opNorm_le_bound (by linarith [(norm_nonneg _).trans (h 0)]) fun p => ?_
  calc
    ‖L p‖ = ‖∑ i, ⟪quaternionBasis i, p⟫ • L (quaternionBasis i)‖ := by
      conv_lhs => rw [← quaternionBasis.sum_repr' p, map_sum]
      simp only [map_smul]
    _ ≤ ∑ _i : Fin 4, ‖p‖ * (ε / 4) := norm_sum_le_of_le _ fun i _ => by
      rw [norm_smul]
      refine mul_le_mul ((norm_inner_le_norm _ _).trans_eq ?_) (h i) (norm_nonneg _) (norm_nonneg _)
      rw [quaternionBasis.norm_eq_one, one_mul]
    _ = ε * ‖p‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

private theorem det_imMatrix_smul (c : ℝ) (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    (imMatrix (c • v)).det = c ^ 3 * (imMatrix v).det := by
  have h1 : imMatrix (c • v) = c • imMatrix v := by
    ext i j
    simp [imMatrix, real_inner_smul_right]
  rw [h1, Matrix.det_smul, Fintype.card_fin]

section Maps

variable {ι : Type*}

/-- The automorphisms `Φ i ∘ (Φ j)⁻¹`, multiplied by the numbers `a i * a j`. -/
def ratioMap (a : ι → ℝ) (Φ : ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (i j : ι) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (a i * a j) • (((Φ j).symm.trans (Φ i) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])

private theorem ratioMap_apply (a : ι → ℝ) (Φ : ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (i j : ι) (p : ℍ[ℝ]) :
    ratioMap a Φ i j p = (a i * a j) • Φ i ((Φ j).symm p) := rfl

/-- The maps do not matter where the numbers are zero. -/
theorem ratioMap_congr {a : ι → ℝ} {Φ Φ' : ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : ∀ i, a i ≠ 0 → Φ i = Φ' i)
    (i j : ι) : ratioMap a Φ i j = ratioMap a Φ' i j := by
  ext1 p
  rw [ratioMap_apply, ratioMap_apply]
  by_cases hi : a i = 0
  · rw [hi, zero_mul, zero_smul, zero_smul]
  by_cases hj : a j = 0
  · rw [hj, mul_zero, zero_smul, zero_smul]
  rw [h i hi, h j hj]

variable [Fintype ι]

/-- The mean of the maps `(Φ' i)⁻¹ ∘ Φ i` with the weights `a i * a' i`. -/
def meanMap (a a' : ι → ℝ) (Φ Φ' : ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ i, (a i * a' i) • (((Φ i).trans (Φ' i).symm : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])

theorem meanMap_apply (a a' : ι → ℝ) (Φ Φ' : ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (p : ℍ[ℝ]) :
    meanMap a a' Φ Φ' p = ∑ i, (a i * a' i) • (Φ' i).symm (Φ i p) :=
  sum_apply _ _ _

end Maps

/-- If the automorphisms of both kinds are near each other, then **the mean is near an
isomorphism**. -/
theorem exists_forall_det_meanMap_pos (ι : Type*) [Fintype ι] :
    ∃ ε > 0, ∀ (a a' : ι → ℝ) (Φ Φ' : ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      (∀ i, 0 ≤ a' i) → (∀ i p q, Φ i (p * q) = Φ i p * Φ i q) →
        (∀ i p q, Φ' i (p * q) = Φ' i p * Φ' i q) →
          (∀ i j, ‖ratioMap a' Φ' i j - ratioMap a Φ i j‖ ≤ ε) →
            0 < (imMatrix (basisValues (meanMap a a' Φ Φ'))).det := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_det_imMatrix_pos
  set m : ℝ := (Fintype.card ι + 1 : ℝ)⁻¹
  have hm : 0 < m := by positivity
  refine ⟨min (δ / 2 * m ^ 3) (m ^ 2 / 2), by positivity,
    fun a a' Φ Φ' ha h1 ha' hΦ hΦ' hr => ?_⟩
  -- one of the numbers is not small
  obtain ⟨j, hj⟩ : ∃ j, m ≤ a j := by
    by_contra! h2
    have h3 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (h2 i).le).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    rw [h1, ← div_eq_mul_inv, one_le_div (by positivity)] at h3
    linarith
  set c := a j * ∑ i, a i ^ 2
  have hc : m ^ 3 ≤ c := by
    have h2 := Finset.single_le_sum (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
    have h3 : m ^ 2 ≤ a j ^ 2 := by gcongr
    exact (pow_succ' m 2).trans_le (mul_le_mul hj (h3.trans h2) (by positivity) (ha j))
  have hc0 : 0 < c := (pow_pos hm 3).trans_le hc
  -- then the other one is not zero
  have h2 : 0 < a' j := by
    refine (ha' j).lt_of_ne fun h0 => ?_
    have h2 := (hr j j).trans (min_le_right _ _)
    have h3 : (ratioMap a' Φ' j j - ratioMap a Φ j j) 1 = -(a j ^ 2) • (1 : ℍ[ℝ]) := by
      simp [ratioMap, ← h0, sq]
    have h4 := (ratioMap a' Φ' j j - ratioMap a Φ j j).le_opNorm 1
    rw [h3, norm_smul, norm_neg, norm_one, mul_one, mul_one,
      Real.norm_of_nonneg (sq_nonneg _)] at h4
    have h5 : m ^ 2 ≤ a j ^ 2 := by gcongr
    linarith [pow_pos hm 2]
  -- a multiple of the mean is near the isomorphism with this number
  have h3 (p : ℍ[ℝ]) : ‖(a' j / c) • meanMap a a' Φ Φ' p - (Φ' j).symm (Φ j p)‖ ≤
      δ / 2 * ‖p‖ := by
    have h4 : a' j • Φ' j (meanMap a a' Φ Φ' p) = ∑ i, ratioMap a' Φ' j i (a i • Φ i p) := by
      simp only [meanMap, ratioMap, _root_.sum_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_smul]
      ring_nf
    have h5 : c • Φ j p = ∑ i, ratioMap a Φ j i (a i • Φ i p) := by
      simp only [c, ratioMap, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_smul]
      ring_nf
    have h6 : (a' j / c) • meanMap a a' Φ Φ' p - (Φ' j).symm (Φ j p) = c⁻¹ • (Φ' j).symm
        (∑ i, (ratioMap a' Φ' j i - ratioMap a Φ j i) (a i • Φ i p)) := by
      have h7 : (∑ i, (ratioMap a' Φ' j i - ratioMap a Φ j i) (a i • Φ i p)) =
          a' j • Φ' j (meanMap a a' Φ Φ' p) - c • Φ j p := by
        rw [h4, h5, ← Finset.sum_sub_distrib]
        rfl
      rw [h7, map_sub, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_sub,
        smul_smul, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul, div_eq_inv_mul]
    rw [h6, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0]
    refine (norm_sum_le_of_le (n := fun i => a i * (δ / 2 * m ^ 3 * ‖p‖)) _ fun i _ => ?_).trans ?_
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (ha i), mul_left_comm]
      have h7 := (hr j i).trans (min_le_left _ _)
      have h8 := ha i
      gcongr
    · rw [← Finset.sum_mul, h1, one_mul, mul_comm (δ / 2), mul_assoc]
      gcongr
  have h4 := h ((Φ j).trans (Φ' j).symm) (basisValues ((a' j / c) • meanMap a a' Φ Φ'))
    (fun p q => (Φ' j).injective (by simp [hΦ, hΦ'])) ?_
  · have h5 : basisValues ((a' j / c) • meanMap a a' Φ Φ') =
        (a' j / c) • basisValues (meanMap a a' Φ Φ') := rfl
    rw [h5, det_imMatrix_smul] at h4
    exact pos_of_mul_pos_right h4 (by positivity)
  · refine (norm_basisValues_le ((a' j / c) • meanMap a a' Φ Φ' - (((Φ j).trans (Φ' j).symm :
      ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))).trans ?_
    have h5 := ContinuousLinearMap.opNorm_le_bound ((a' j / c) • meanMap a a' Φ Φ' -
      (((Φ j).trans (Φ' j).symm : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (by positivity) h3
    linarith

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' T'' : MetricFrame I M n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} [Fintype ι]

/-- Linear maps between the fibres, read in gauges. -/
def readLinear (F' : QuaternionBundle T') (F : QuaternionBundle T) (L : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (k : T.Index) (l : T'.Index) (x : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (F.turn k x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L L x ∘L ((F'.turn l x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])

/-- The distance of linear maps can be read in gauges. -/
theorem norm_readLinear_sub (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (L L' : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (k : T.Index) (l : T'.Index) (x : M) :
    ‖F'.readLinear F L k l x - F'.readLinear F L' k l x‖ = ‖L x - L' x‖ := by
  have h1 : F'.readLinear F L k l x - F'.readLinear F L' k l x =
      F'.readLinear F (fun y => L y - L' y) k l x := by
    ext1 p
    simp [readLinear]
  rw [h1]
  exact ((F.turn k x).toLinearIsometry.norm_toContinuousLinearMap_comp).trans
    ((L x - L' x).opNorm_comp_linearIsometryEquiv (F'.turn l x).symm)

/-- Isomorphisms over an open set, multiplied by a function with support in this set. -/
private theorem contMDiffAt_readLinear {O : Set M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hO : tsupport χ ⊆ O) (h : ∀ k l, ∀ x ∈ O, x ∈ T.source k →
      x ∈ T'.source l → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
        (F'.readMap F.toMetricBundle (.refl M) U k l) x)
    {k : T.Index} {l : T'.Index} {x : M} (hk : x ∈ T.source k) (hl : x ∈ T'.source l) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (F'.readLinear F (fun y => χ y • (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) k l) x := by
  by_cases hx : x ∈ tsupport χ
  · refine ((hχ.contMDiffAt (x := x)).smul (h k l x (hO hx) hk hl)).congr_of_eventuallyEq
      (.of_forall fun y => ContinuousLinearMap.ext fun p => ?_)
    simp [readLinear, MetricBundle.readMap]
  · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    ext1 p
    simp [readLinear, hy]

/-- The functions `χ · i` are a partition of unity, and `Φ · i` is an isomorphism of the bundles
`F'` and `F` near the support of `χ · i`. -/
structure IsAtlas (F' : QuaternionBundle T') (F : QuaternionBundle T) (χ : M → ι → ℝ)
    (Φ : M → ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  contMDiff (i : ι) : ContMDiff I 𝓘(ℝ) ∞ fun x => χ x i
  nonneg (x : M) (i : ι) : 0 ≤ χ x i
  sum_eq_one (x : M) : ∑ i, χ x i = 1
  map_mul (x : M) (i : ι) (p q : ℍ[ℝ]) : Φ x i (p * q) = Φ x i p * Φ x i q
  exists_isCovered (i : ι) : ∃ (O : Set M) (hO : IsOpen O), tsupport (fun x => χ x i) ⊆ O ∧
    F'.IsCovered F.toMetricBundle (.ofSet O hO) fun x => Φ x i

namespace IsAtlas

variable {χ χ' : M → ι → ℝ} {Φ Φ' : M → ι → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F'.IsAtlas F χ Φ)
  (h' : F''.IsAtlas F χ' Φ')
include h

/-- The automorphisms over the overlaps are smooth. -/
theorem contMDiffAt_ratioMap (i j : ι) {k : T.Index} {x : M} (hk : x ∈ T.source k) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (F.readLinear F (fun y => ratioMap (χ y) (Φ y) i j) k k) x := by
  obtain ⟨O, hO, hOi, hi⟩ := h.exists_isCovered i
  obtain ⟨O', hO', hOj, hj⟩ := h.exists_isCovered j
  have h1 := (hj.symm contMDiffOn_id).trans hi contMDiffOn_id
  exact contMDiffAt_readLinear ((h.contMDiff i).mul (h.contMDiff j)) (subset_inter
    ((tsupport_mul_subset_left).trans hOi) ((tsupport_mul_subset_right).trans hOj))
    (fun k l x hx hk hl => h1 k l x ⟨hx.2, hx.1⟩ hk hl) hk hk

include h'

/-- The mean is smooth. -/
private theorem contMDiffAt_meanMap {k : T''.Index} {l : T'.Index} {x : M}
    (hk : x ∈ T''.source k) (hl : x ∈ T'.source l) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (F'.readLinear F'' (fun y => meanMap (χ y) (χ' y) (Φ y) (Φ' y)) k l) x := by
  have h1 (i : ι) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (F'.readLinear F'' (fun y =>
      (χ y i * χ' y i) • (((Φ y i).trans (Φ' y i).symm : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
        ℍ[ℝ] →L[ℝ] ℍ[ℝ])) k l) x := by
    obtain ⟨O, hO, hOi, hi⟩ := h.exists_isCovered i
    obtain ⟨O', hO', hOj, hj⟩ := h'.exists_isCovered i
    have h1 := hi.trans (hj.symm contMDiffOn_id) contMDiffOn_id
    exact contMDiffAt_readLinear ((h.contMDiff i).mul (h'.contMDiff i)) (subset_inter
      ((tsupport_mul_subset_left).trans hOi) ((tsupport_mul_subset_right).trans hOj))
      (fun k l x hx hk hl => h1 k l x ⟨hx.1, hx.2⟩ hk hl) hk hl
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ => h1 i).congr_of_eventuallyEq
    (.of_forall fun y => ContinuousLinearMap.ext fun p => ?_)
  simp [readLinear, meanMap]

/-- **The isomorphism of the bundles** which is nearest to the mean. -/
theorem isCovered_nearestTurn (h0 : ∀ x, 0 < (imMatrix (basisValues
    (meanMap (χ x) (χ' x) (Φ x) (Φ' x)))).det) : F'.IsCovered F''.toMetricBundle (.refl M)
      fun x => nearestTurn (basisValues (meanMap (χ x) (χ' x) (Φ x) (Φ' x))) := by
  intro k l x _ hk hl
  set L := fun y => meanMap (χ y) (χ' y) (Φ y) (Φ' y)
  have h1 (y : M) : changeValues (F'.turn l y) (F''.turn k y) (basisValues (L y)) =
      basisValues (F'.readLinear F'' L k l y) := by
    refine PiLp.ext fun i => ?_
    show ∑ j, ⟪quaternionBasis i, F'.turn l y (quaternionBasis j)⟫ •
      F''.turn k y (L y (quaternionBasis j)) = F''.turn k y (L y ((F'.turn l y).symm _))
    conv_rhs => rw [← quaternionBasis.sum_repr' ((F'.turn l y).symm (quaternionBasis i))]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
    rw [← (F'.turn l y).inner_map_map (quaternionBasis j), LinearIsometryEquiv.apply_symm_apply,
      real_inner_comm]
  have h2 (y : M) : 0 < (imMatrix (basisValues (F'.readLinear F'' L k l y))).det ∧
      ∀ p, nearestTurn (basisValues (F'.readLinear F'' L k l y)) (F'.turn l y p) =
        F''.turn k y (nearestTurn (basisValues (L y)) p) :=
    h1 y ▸ nearestTurn_changeValues (F'.turn_mul l y) (F''.turn_mul k y) (h0 y)
  refine contMDiffAt_clm_of_apply fun p => (contMDiffAt_nearestTurn
    ((PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2
      fun i => (h.contMDiffAt_meanMap h' hk hl).clm_apply contMDiffAt_const)) (h2 x).1
        p).congr_of_eventuallyEq (.of_forall fun y => ?_)
  have h3 := (h2 y).2 ((F'.turn l y).symm p)
  rw [LinearIsometryEquiv.apply_symm_apply] at h3
  exact h3.symm

/-- It is enough that the automorphisms over the overlaps are near each other on a dense set. -/
theorem norm_ratioMap_sub_le {S : Set M} (hS : Dense S) {ε : ℝ} {i j : ι}
    (hε : ∀ x ∈ S, ‖ratioMap (χ' x) (Φ' x) i j - ratioMap (χ x) (Φ x) i j‖ ≤ ε) (x : M) :
    ‖ratioMap (χ' x) (Φ' x) i j - ratioMap (χ x) (Φ x) i j‖ ≤ ε := by
  have hk := T.mem_source_index x
  set k := T.index x
  let g (y : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := F.readLinear F (fun y => ratioMap (χ' y) (Φ' y) i j) k k y -
    F.readLinear F (fun y => ratioMap (χ y) (Φ y) i j) k k y
  have h1 (y : M) : ‖g y‖ = ‖ratioMap (χ' y) (Φ' y) i j - ratioMap (χ y) (Φ y) i j‖ :=
    F.norm_readLinear_sub F _ _ k k y
  have h2 : ContinuousAt g x :=
    (h'.contMDiffAt_ratioMap i j hk).continuousAt.sub (h.contMDiffAt_ratioMap i j hk).continuousAt
  have h3 := (continuous_norm (E := ℍ[ℝ] →L[ℝ] ℍ[ℝ])).continuousAt (x := g x)
  rw [← h1]
  exact le_of_tendsto_of_frequently (h3.comp h2)
    ((mem_closure_iff_frequently.1 (hS x)).mono fun y hy => (h1 y).trans_le (hε y hy))

end QuaternionBundle.IsAtlas

end FurtherProofs.InstantonKnot
