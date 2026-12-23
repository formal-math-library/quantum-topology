/-
A truncated tetrahedron as a signed sum of four tetrahedra with one ideal vertex.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.IdealPoint
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Fin.Basic

/-!
# Coning from an ideal point

Let `p` be an ideal point on no face plane and on the inner side of all four truncations.  Almost
everywhere the indicator of the truncated tetrahedron is the sum over the faces of the indicators
of their cones from `p`, truncated at their three hyperideal vertices, with the sign of the face
seen from `p`.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.indicator_eq_sum_piece`.
* `UpperHalfSpace.TruncatedTetrahedron.volume_eq_sum_piece`.
* `UpperHalfSpace.TruncatedTetrahedron.hyperbolicMeasure_toSet_ne_top`.
-/

noncomputable section

open Real Matrix MeasureTheory Set

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The cone from the ideal point on the face `k`, truncated at its three hyperideal vertices. -/
def piece (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (n : Fin 4 → Fin 4 → ℝ) (k : Fin 4) :
    Set UpperHalfSpace :=
  {X | 0 ≤ Real.sign (idealPairing α ν k) * minkowskiPairing (toMinkowski X) (n k) ∧
    ∀ t, t ≠ k → 0 ≤ minkowskiPairing (toMinkowski X) (n t - pieceRatio α ν k t • n k) ∧
      0 ≤ minkowskiPairing (toMinkowski X) (gramDual α n t)}

/-- The pairing with a fixed vector is measurable. -/
theorem measurable_toMinkowski_pairing (y : Fin 4 → ℝ) :
    Measurable fun X : UpperHalfSpace => minkowskiPairing (toMinkowski X) y := by
  have hi : ∀ i, Measurable fun p : UpperHalfSpace => p.1 i := fun i =>
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i).measurable.comp
      measurableEmbedding_coe.measurable
  have hc : ∀ j, Measurable fun p : UpperHalfSpace => toMinkowski p j := fun j => by
    fin_cases j
    · exact ((((hi 0).pow_const 2).add ((hi 1).pow_const 2)).add ((hi 2).pow_const 2) |>.add_const
        1).div ((hi 2).const_mul 2)
    · exact (hi 0).div (hi 2)
    · exact (hi 1).div (hi 2)
    · exact ((((hi 0).pow_const 2).add ((hi 1).pow_const 2)).add ((hi 2).pow_const 2) |>.sub_const
        1).div ((hi 2).const_mul 2)
  exact (((hc 0).mul_const _).sub ((hc 1).mul_const _)).sub ((hc 2).mul_const _) |>.sub
    ((hc 3).mul_const _)

/-- The pieces are measurable. -/
theorem measurableSet_piece (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (n : Fin 4 → Fin 4 → ℝ) (k : Fin 4) :
    MeasurableSet (piece α ν n k) := by
  have h : ∀ (c : ℝ) y, MeasurableSet
      {X : UpperHalfSpace | 0 ≤ c * minkowskiPairing (toMinkowski X) y} := fun c y =>
    measurableSet_le measurable_const ((measurable_toMinkowski_pairing y).const_mul c)
  simp only [piece, ofPred_and, ofPred_forall]
  refine (h _ _).inter (MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_)
  exact (measurableSet_le measurable_const (measurable_toMinkowski_pairing _)).inter
    (measurableSet_le measurable_const (measurable_toMinkowski_pairing _))

/-- Counting the faces whose cone from the ideal point holds a point: with `r t` the quotient of
the pairings with the normal `t` of the point and of the ideal point, the signed count is `1` on
the tetrahedron and `0` off it. -/
theorem signed_count (c r : Fin 4 → ℝ) (hc : ∀ t, c t ≠ 0) (hpos : ∃ t, 0 < c t)
    (hinj : Function.Injective r) (hr : ∀ t, r t ≠ 0) :
    (∑ k, Real.sign (c k) * if 0 ≤ r k ∧ ∀ t, t ≠ k → 0 ≤ c t * (r t - r k) then 1 else 0) =
      if ∀ t, 0 ≤ c t * r t then 1 else 0 := by
  classical
  set P := Finset.univ.filter fun t => 0 < c t with hP
  set M := Finset.univ.filter fun t => c t < 0 with hM
  have hmem : ∀ t, t ∈ P ∨ t ∈ M := fun t => by
    rcases (hc t).lt_or_gt with h | h <;> simp [hP, hM, h]
  obtain ⟨kp, hkp, hmin⟩ :=
    Finset.exists_min_image P r (let ⟨t, ht⟩ := hpos; ⟨t, by simp [hP, ht]⟩)
  have hcp : 0 < c kp := by simpa [hP] using hkp
  set cond := fun k => 0 ≤ r k ∧ ∀ t, t ≠ k → 0 ≤ c t * (r t - r k) with hcond
  have honlyp : ∀ k, 0 < c k → k ≠ kp → ¬cond k := fun k hk hne ⟨_, h⟩ => by
    have h1 := (mul_nonneg_iff_of_pos_left hcp).1 (h kp hne.symm)
    have h2 := hmin k (by simp [hP, hk])
    exact hne (hinj (by linarith))
  rcases M.eq_empty_or_nonempty with hM0 | hM0
  · have hall : ∀ t, 0 < c t := fun t => by
      rcases hmem t with h | h
      · simpa [hP] using h
      · simp [hM0] at h
    have hiff : cond kp ↔ ∀ t, 0 ≤ c t * r t := by
      refine ⟨fun ⟨h0, _⟩ t => mul_nonneg (hall t).le (h0.trans (hmin t (by simp [hP, hall]))),
        fun h => ⟨(mul_nonneg_iff_of_pos_left hcp).1 (h kp), fun t _ =>
          mul_nonneg (hall t).le (sub_nonneg.2 (hmin t (by simp [hP, hall])))⟩⟩
    rw [Finset.sum_eq_single kp]
    · simp only [Real.sign_of_pos hcp, one_mul]
      exact if_congr hiff rfl rfl
    · exact fun k _ hk => by rw [if_neg (honlyp k (hall k) hk), mul_zero]
    · simp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image M r hM0
  have hcm : c m < 0 := by simpa [hM] using hm
  have honlym : ∀ k, c k < 0 → k ≠ m → ¬cond k := fun k hk hne ⟨_, h⟩ => by
    have h1 : r m - r k ≤ 0 := by
      by_contra! h'
      exact absurd (h m hne.symm) (not_le.2 (mul_neg_of_neg_of_pos hcm h'))
    have h2 := hmax k (by simp [hM, hk])
    have h3 : r k ≤ r m := h2
    have h4 : r m ≤ r k := by linarith
    exact hne (hinj (le_antisymm h3 h4))
  have hne : kp ≠ m := fun h => by rw [h] at hcp; linarith
  rw [Finset.sum_eq_add kp m hne (fun k _ hk => ?_) (by simp) (by simp)]
  swap
  · rcases hmem k with h | h
    · rw [if_neg (honlyp k (by simpa [hP] using h) hk.1), mul_zero]
    · rw [if_neg (honlym k (by simpa [hM] using h) hk.2), mul_zero]
  have hp : cond kp ↔ 0 ≤ r kp ∧ r m ≤ r kp := by
    refine ⟨fun ⟨h0, h⟩ => ⟨h0, ?_⟩, fun ⟨h0, h⟩ => ⟨h0, fun t _ => ?_⟩⟩
    · by_contra! h'
      exact absurd (h m hne.symm) (not_le.2 (mul_neg_of_neg_of_pos hcm (sub_pos.2 h')))
    · rcases hmem t with ht | ht
      · exact mul_nonneg (by simp [hP] at ht; exact ht.le) (sub_nonneg.2 (hmin t ht))
      · exact mul_nonneg_of_nonpos_of_nonpos (by simp [hM] at ht; exact ht.le)
          (by linarith [hmax t ht])
  have hq : cond m ↔ 0 ≤ r m ∧ r m ≤ r kp := by
    refine ⟨fun ⟨h0, h⟩ => ⟨h0, ?_⟩, fun ⟨h0, h⟩ => ⟨h0, fun t _ => ?_⟩⟩
    · linarith [(mul_nonneg_iff_of_pos_left hcp).1 (h kp hne)]
    · rcases hmem t with ht | ht
      · exact mul_nonneg (by simp [hP] at ht; exact ht.le) (by linarith [hmin t ht])
      · exact mul_nonneg_of_nonpos_of_nonpos (by simp [hM] at ht; exact ht.le)
          (by linarith [hmax t ht])
  have hT : (∀ t, 0 ≤ c t * r t) ↔ 0 ≤ r kp ∧ r m < 0 := by
    refine ⟨fun h => ⟨(mul_nonneg_iff_of_pos_left hcp).1 (h kp), ?_⟩, fun ⟨h0, h1⟩ t => ?_⟩
    · rcases (hr m).lt_or_gt with h' | h'
      · exact h'
      · exact absurd (h m) (not_le.2 (mul_neg_of_neg_of_pos hcm h'))
    · rcases hmem t with ht | ht
      · exact mul_nonneg (by simp [hP] at ht; exact ht.le) (h0.trans (hmin t ht))
      · exact mul_nonneg_of_nonpos_of_nonpos (by simp [hM] at ht; exact ht.le)
          ((hmax t ht).trans h1.le)
  rw [Real.sign_of_pos hcp, Real.sign_of_neg hcm]
  simp only [hcond] at hp hq
  rw [if_congr hp rfl rfl, if_congr hq rfl rfl, if_congr hT rfl rfl]
  rcases (hr m).lt_or_gt with h | h <;> split_ifs <;> grind

variable (T : TruncatedTetrahedron) {ν : Fin 4 → ℝ}

/-- **The indicator of a truncated tetrahedron as a signed sum over the pieces**, off the planes
through the origin that carry faces of pieces. -/
theorem indicator_eq_sum_piece (hν : IsIdealPoint T.angles ν) {X : UpperHalfSpace}
    (h0 : ∀ t, minkowskiPairing (toMinkowski X) (T.unitNormal t) ≠ 0)
    (h1 : ∀ t u, t ≠ u → minkowskiPairing (toMinkowski X)
      ((idealPairing T.angles ν t)⁻¹ • T.unitNormal t -
        (idealPairing T.angles ν u)⁻¹ • T.unitNormal u) ≠ 0) :
    T.toSet.indicator (fun _ => (1 : ℝ)) X = ∑ k, Real.sign (idealPairing T.angles ν k) *
      (piece T.angles ν T.unitNormal k).indicator (fun _ => (1 : ℝ)) X := by
  classical
  set c := idealPairing T.angles ν with hcdef
  have hc : ∀ t, c t ≠ 0 := fun t => neg_ne_zero.2 (hν.2.2 t)
  have hd : (gramMatrix T.angles).det ≠ 0 := T.isHyperidealAngles_angles.det_gramMatrix_neg.ne
  have hn := T.minkowskiPairing_unitNormal
  have hdual : ∀ t, gramDual T.angles T.unitNormal t = T.dualVertex t := fun t =>
    (T.dualVertex_eq_gramDual t).symm
  set y := fun t => minkowskiPairing (toMinkowski X) (T.unitNormal t) with hy
  set r := fun t => y t / c t with hr
  have he : ∀ k t, minkowskiPairing (toMinkowski X)
      (T.unitNormal t - pieceRatio T.angles ν k t • T.unitNormal k) = c t * (r t - r k) :=
    fun k t => by
      rw [minkowskiPairing_sub_right, minkowskiPairing_smul_right, pieceRatio]
      have := hc k; have := hc t
      simp only [hr, hy, ← hcdef]
      field_simp
  have hsr : ∀ k, 0 ≤ Real.sign (c k) * y k ↔ 0 ≤ r k := fun k => by
    rcases (hc k).lt_or_gt with h | h
    · rw [Real.sign_of_neg h]; simp [hr, div_nonneg_iff, h.le, h.not_ge]
    · rw [Real.sign_of_pos h]; simp [hr, div_nonneg_iff, h.le, h.not_ge]
  have hcr : ∀ t, c t * r t = y t := fun t => by
    simp only [hr]; exact mul_div_cancel₀ _ (hc t)
  by_cases htr : ∀ t, 0 ≤ minkowskiPairing (toMinkowski X) (T.dualVertex t)
  · have hset : X ∈ T.toSet ↔ ∀ t, 0 ≤ c t * r t := by
      rw [T.toSet_eq]
      simp only [mem_ofPred_eq, hcr, htr, and_true, hy]
    have hpiece : ∀ k, X ∈ piece T.angles ν T.unitNormal k ↔
        0 ≤ r k ∧ ∀ t, t ≠ k → 0 ≤ c t * (r t - r k) := fun k => by
      simp only [piece, mem_ofPred_eq, he, hdual, htr, and_true, ← hcdef]
      exact and_congr_left' (hsr k)
    have hpos : ∃ t, 0 < c t := by
      by_contra! hle
      have hlt : ∀ t, c t < 0 := fun t => (hle t).lt_of_ne (hc t)
      have h : ∑ t, ν t * (gramMatrix T.angles *ᵥ ν) t = 0 := hν.2.1
      refine absurd h (ne_of_gt (Finset.sum_pos (fun t _ => mul_pos (hν.1 t) ?_)
        Finset.univ_nonempty))
      have := hlt t
      simp only [hcdef, idealPairing] at this
      linarith
    have hinj : Function.Injective r := fun t u htu => by
      by_contra hne
      refine h1 t u hne ?_
      rw [minkowskiPairing_sub_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right]
      simp only [hr, hy, hcdef, div_eq_inv_mul] at htu
      linarith
    have := signed_count c r hc hpos hinj fun t => div_ne_zero (h0 t) (hc t)
    simp only [indicator_apply, hset, hpiece]
    exact this.symm
  · have hT : X ∉ T.toSet := fun h => by
      rw [T.toSet_eq] at h
      exact htr fun t => (h t).2
    have hP : ∀ k, X ∉ piece T.angles ν T.unitNormal k := fun k ⟨hk, hP⟩ => htr fun t => by
      rcases eq_or_ne t k with rfl | htk
      · -- the truncation at the vertex opposite to the face
        set p := ∑ j, ν j • T.unitNormal j with hp
        have hpn : ∀ i, minkowskiPairing p (T.unitNormal i) = c i :=
          fun i => minkowskiPairing_sum_smul_normal hn i
        have hexp : toMinkowski X = r t • p + ∑ s ∈ Finset.univ.erase t,
            (c s * (r s - r t)) • T.dualVertex s := by
          refine sub_eq_zero.1
            (eq_zero_of_dual T.minkowskiPairing_dualVertex_unitNormal fun s => ?_)
          rw [minkowskiPairing_sub_left, minkowskiPairing_add_left, minkowskiPairing_smul_left, hpn,
            minkowskiPairing_sum_left]
          simp only [minkowskiPairing_smul_left, T.minkowskiPairing_dualVertex_unitNormal, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_erase, Finset.mem_univ, and_true]
          show y s - _ = 0
          rw [← hcr s]
          split_ifs with h
          · ring
          · rw [not_not.1 h]; ring
        rw [hexp, minkowskiPairing_add_left, minkowskiPairing_smul_left,
          minkowskiPairing_sum_left (Finset.univ.erase t)]
        refine add_nonneg (mul_nonneg ((hsr t).1 hk) ?_) (Finset.sum_nonneg fun s hs => ?_)
        · rw [hp, ← hdual, minkowskiPairing_sum_smul_gramDual hd hn]; exact (hν.1 t).le
        · have hst := Finset.ne_of_mem_erase hs
          rw [minkowskiPairing_smul_left, ← he]
          exact mul_nonneg (hP s hst).1 (T.dualVertex_pairing_bounds hst).1.le
      · rw [← hdual]; exact (hP t htk).2
    simp [hT, hP]

/-- Almost everywhere the indicator of the truncated tetrahedron is the signed sum of those of the
pieces. -/
theorem ae_indicator_eq_sum_piece (hν : IsIdealPoint T.angles ν) :
    ∀ᵐ X ∂hyperbolicMeasure, T.toSet.indicator (fun _ => (1 : ℝ)) X =
      ∑ k, Real.sign (idealPairing T.angles ν k) *
        (piece T.angles ν T.unitNormal k).indicator (fun _ => (1 : ℝ)) X := by
  set c := idealPairing T.angles ν with hcdef
  have hc : ∀ t, c t ≠ 0 := fun t => neg_ne_zero.2 (hν.2.2 t)
  have hn0 : ∀ t, T.unitNormal t ≠ 0 := fun t h => by
    have := T.minkowskiPairing_unitNormal t t
    rw [h] at this
    simp [minkowskiPairing, gramMatrix] at this
  have a0 : ∀ᵐ X ∂(hyperbolicMeasure : Measure UpperHalfSpace), ∀ t,
      minkowskiPairing (toMinkowski X) (T.unitNormal t) ≠ 0 :=
    ae_all_iff.2 fun t => measure_eq_zero_iff_ae_notMem.1 (hyperbolicMeasure_hyperplane (hn0 t))
  have a1 : ∀ᵐ X ∂(hyperbolicMeasure : Measure UpperHalfSpace), ∀ t u, t ≠ u →
      minkowskiPairing (toMinkowski X)
        ((c t)⁻¹ • T.unitNormal t - (c u)⁻¹ • T.unitNormal u) ≠ 0 :=
    ae_all_iff.2 fun t => ae_all_iff.2 fun u => by
      rcases eq_or_ne t u with htu | htu
      · exact Filter.Eventually.of_forall fun _ h => absurd htu h
      refine (measure_eq_zero_iff_ae_notMem.1 (hyperbolicMeasure_hyperplane
        (n := (c t)⁻¹ • T.unitNormal t - (c u)⁻¹ • T.unitNormal u) fun h => ?_)).mono
        fun X hX _ => hX
      have h' := congrArg (minkowskiPairing (T.dualVertex t)) h
      rw [minkowskiPairing_sub_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right,
        T.minkowskiPairing_dualVertex_unitNormal, T.minkowskiPairing_dualVertex_unitNormal,
        if_pos rfl, if_neg htu] at h'
      simp [minkowskiPairing] at h'
      exact hc t h'
  filter_upwards [a0, a1] with X h0 h1 using T.indicator_eq_sum_piece hν h0 h1

/-- A truncated tetrahedron has finite measure if its pieces do. -/
theorem hyperbolicMeasure_toSet_ne_top (hν : IsIdealPoint T.angles ν)
    (hfin : ∀ k, hyperbolicMeasure (piece T.angles ν T.unitNormal k) ≠ ⊤) :
    hyperbolicMeasure T.toSet ≠ ⊤ := by
  classical
  have hsub : T.toSet ≤ᵐ[hyperbolicMeasure]
      (⋃ k, piece T.angles ν T.unitNormal k : Set UpperHalfSpace) := by
    filter_upwards [T.ae_indicator_eq_sum_piece hν] with X hX
    intro (hT : X ∈ T.toSet)
    show X ∈ ⋃ k, piece T.angles ν T.unitNormal k
    by_contra hne
    rw [indicator_of_mem hT, Finset.sum_eq_zero fun k _ => by
      rw [indicator_of_notMem (fun h => hne (mem_iUnion.2 ⟨k, h⟩)), mul_zero]] at hX
    exact one_ne_zero hX
  refine ne_top_of_le_ne_top ?_ ((measure_mono_ae hsub).trans (measure_iUnion_fintype_le _ _))
  exact ENNReal.sum_ne_top.2 fun k _ => hfin k

/-- **The volume of a truncated tetrahedron is the signed sum of those of its pieces.** -/
theorem volume_eq_sum_piece (hν : IsIdealPoint T.angles ν)
    (hfin : ∀ k, hyperbolicMeasure (piece T.angles ν T.unitNormal k) ≠ ⊤) :
    T.volume = ∑ k, Real.sign (idealPairing T.angles ν k) *
      (hyperbolicMeasure (piece T.angles ν T.unitNormal k)).toReal := by
  classical
  set c := idealPairing T.angles ν with hcdef
  have hc : ∀ t, c t ≠ 0 := fun t => neg_ne_zero.2 (hν.2.2 t)
  have hae := T.ae_indicator_eq_sum_piece hν
  have hTm : MeasurableSet T.toSet := by
    simp only [toSet, ofPred_forall, ofPred_and]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const (measurable_toMinkowski_pairing _)).inter
        (measurableSet_le measurable_const (measurable_toMinkowski_pairing _))
  have hint : ∀ k, Integrable (fun X => Real.sign (c k) *
      (piece T.angles ν T.unitNormal k).indicator (fun _ => (1 : ℝ)) X) hyperbolicMeasure :=
    fun k => ((integrableOn_const (hfin k)).integrable_indicator
      (measurableSet_piece _ _ _ k)).const_mul _
  calc T.volume = ∫ X, T.toSet.indicator (fun _ => (1 : ℝ)) X ∂hyperbolicMeasure := by
        rw [integral_indicator_const _ hTm, smul_eq_mul, mul_one]; rfl
    _ = ∫ X, ∑ k, Real.sign (c k) *
          (piece T.angles ν T.unitNormal k).indicator (fun _ => (1 : ℝ)) X ∂hyperbolicMeasure :=
        integral_congr_ae hae
    _ = _ := by
        rw [integral_finsetSum _ fun k _ => hint k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_indicator_const _ (measurableSet_piece _ _ _ k),
          smul_eq_mul, mul_one]
        rfl

end UpperHalfSpace.TruncatedTetrahedron
