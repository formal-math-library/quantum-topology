/-
The number of a change of frame given by a map of three-space to the quaternions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.LocalNumber
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TwistQuaternion

/-!
# The number of a quaternion map

A map of three-space to the quaternions without zeros, one off a compact set, turns the frames by
conjugation. The number of this change is four times a signed count of the points where the
quaternion is real and negative.

## Main results

* `FurtherProofs.KuperbergFramed.hasLocalNumber_rotor`: the number of a smooth quaternion map.
* `FurtherProofs.KuperbergFramed.hasLocalNumber_rotor_of_continuous`: the number of a continuous
  map which is smooth near the counted points.
-/

open Set Filter Module Manifold Manifold3.KKT MeasureTheory
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {q : VecThree → ℍ[ℝ]} {K : Set VecThree}

/-- The points where a quaternion map is real and negative. -/
def negativeSet (q : VecThree → ℍ[ℝ]) : Set VecThree := {x | vec (q x) = 0 ∧ (q x).re < 0}

/-- The signed count of the points where a quaternion map is real and negative. -/
def negativeCount (q : VecThree → ℍ[ℝ]) : ℤ :=
  ∑ᶠ x ∈ negativeSet q, (SignType.sign (fderiv ℝ (fun z => vec (q z)) x).det : ℤ)

/-- The quaternion of the rotation of degree one is a unit. -/
theorem norm_twistQuaternion (x : VecThree) : ‖twistQuaternion x‖ = 1 := by
  have h := norm_sq_eq (twistQuaternion x)
  rw [(vec_twistQuaternion x).1, show (twistQuaternion x).re = twistScalar x by
    simp [twistQuaternion], twistScalar_sq_add] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The determinant of the conjugation by a quaternion which is not zero. -/
theorem det_rotor_pos {a : ℍ[ℝ]} (ha : a ≠ 0) : 0 < (rotor a).det := by
  rw [det_rotor]
  exact pow_pos (lt_of_le_of_ne Quaternion.normSq_nonneg
    (Ne.symm (Quaternion.normSq_eq_zero.not.2 ha))) 3

/-- The path from the opposite of a quaternion map to the composite with the map of degree one has
no zeros. -/
theorem segment_composeOn_ne_zero (h0 : ∀ x, q x ≠ 0) (t : unitInterval) (x : VecThree) :
    (1 - (t : ℝ)) • -q x +
      (t : ℝ) • composeOn (-1) (poleSet q) (poleMap q) twistQuaternion x ≠ 0 := by
  intro h
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hn := norm_sq_eq (q x)
  have hq := norm_pos_iff.2 (h0 x)
  by_cases hx : x ∈ poleSet q
  · rw [composeOn, if_pos hx] at h
    have h1 : 0 < ‖q x‖ - (q x).re := sub_pos.2 hx
    obtain ⟨h2, h3⟩ := vec_twistQuaternion (poleMap q x)
    by_cases hv : vec (q x) = 0
    · have h4 : poleMap q x = 0 := (poleMap_eq_zero_iff hx).2 hv
      rw [h4, twistQuaternion_zero] at h
      have h5 : (q x).re < 0 := (mem_poleCore_iff h0 hv).1 (by
        rw [hv, norm_zero, zero_pow two_ne_zero, add_zero] at hn
        show 17 * (q x).re ≤ 15 * ‖q x‖
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hn with h' | h' <;> linarith)
      have h6 := congrArg QuaternionAlgebra.re h
      simp at h6
      rcases ht0.eq_or_lt with h7 | h7
      · rw [← h7] at h6
        simp at h6
        linarith
      · nlinarith
    · have h4 : ((1 - (t : ℝ)) + t * (twistFactor (poleMap q x) * (‖q x‖ - (q x).re)⁻¹)) •
          vec (q x) = 0 := by
        rw [← neg_eq_zero, ← map_zero vec, ← h, map_add, map_smul, map_smul, map_neg, h2, poleMap]
        module
      have h5 : 0 ≤ t * (twistFactor (poleMap q x) * (‖q x‖ - (q x).re)⁻¹) :=
        mul_nonneg ht0 (mul_nonneg h3 (inv_nonneg.2 h1.le))
      have h6 : (t : ℝ) = 1 := by linarith [(smul_eq_zero.1 h4).resolve_right hv]
      have h7 := norm_twistQuaternion (poleMap q x)
      rw [h6, sub_self, zero_smul, zero_add, one_smul] at h
      rw [h, norm_zero] at h7
      exact zero_ne_one h7
  · rw [composeOn, if_neg hx] at h
    have h1 : ‖q x‖ ≤ (q x).re := not_lt.1 hx
    have h6 := congrArg QuaternionAlgebra.re h
    simp at h6
    rcases ht0.eq_or_lt with h7 | h7
    · rw [← h7] at h6
      simp at h6
      linarith
    · nlinarith

/-- **The number of a smooth quaternion map** is minus four times the signed count of the points
where it is real and negative. -/
theorem hasLocalNumber_rotor (hq : ContDiff ℝ ∞ q) (h0 : ∀ x, q x ≠ 0) (hK : IsCompact K)
    (h1 : ∀ x ∉ K, q x = 1)
    (hreg : ∀ x ∈ negativeSet q, (fderiv ℝ (fun z => vec (q z)) x).det ≠ 0) :
    HasLocalNumber (fun x => rotor (q x)) (-4 * negativeCount q) := by
  have hU := isOpen_poleSet hq.continuous
  have hC := isCompact_poleCore hq.continuous hK h1
  have hCU := poleCore_subset h0
  have hF := contDiffOn_poleMap hq h0
  have hbig : ∀ x ∈ poleSet q, x ∉ poleCore q → 4 ≤ ‖poleMap q x‖ := fun x => four_le_norm_poleMap
  have hneg : ∀ x ∈ poleSet q, poleMap q x = 0 → x ∈ negativeSet q := fun x hx hx0 => by
    have hv := (poleMap_eq_zero_iff hx).1 hx0
    refine ⟨hv, (mem_poleCore_iff h0 hv).1 ?_⟩
    by_contra hc
    have := hbig x hx hc
    rw [hx0, norm_zero] at this
    norm_num at this
  refine ⟨composeOn 1 (poleSet q) (poleMap q) twistRotation,
    contDiff_composeOn hU hC hCU hF contDiff_twistRotation
      (fun y (hy : 4 ≤ ‖y‖) => twistRotation_eq_one (by linarith)) hbig,
    ⟨fun z => rotor ((1 - (z.1 : ℝ)) • -q z.2 +
      (z.1 : ℝ) • composeOn (-1) (poleSet q) (poleMap q) twistQuaternion z.2), K, hK,
      subset_univ K, continuous_rotor.comp ?_, fun z => det_rotor_pos
        (segment_composeOn_ne_zero h0 z.1 z.2), fun t x hx => ?_, fun x => ?_, fun x => ?_⟩, ?_⟩
  · have h2 := (contDiff_composeOn hU hC hCU hF contDiff_twistQuaternion
      (fun y (hy : 4 ≤ ‖y‖) => twistQuaternion_eq_neg_one (by linarith)) hbig).continuous
    have h3 := hq.continuous
    fun_prop
  · have h2 : x ∉ poleSet q := by
      simp [poleSet, h1 x hx]
    simp only [composeOn, if_neg h2, h1 x hx]
    rw [← add_smul, sub_add_cancel, one_smul, rotor_neg, rotor_one]
  · simp [rotor_neg]
  · simp only [composeOn]
    split_ifs
    · simp [twistRotation_eq_rotor]
    · simp [rotor_neg, rotor_one]
  · have hset : poleCore q ∩ poleMap q ⁻¹' {0} = negativeSet q := by
      ext x
      refine ⟨fun hx => hneg x (hCU hx.1) hx.2, fun hx => ?_⟩
      have hx1 := (mem_poleCore_iff h0 hx.1).2 hx.2
      exact ⟨hx1, (poleMap_eq_zero_iff (hCU hx1)).2 hx.1⟩
    have hdet : ∀ x ∈ poleSet q, poleMap q x = 0 →
        SignType.sign (fderiv ℝ (poleMap q) x).det =
          -SignType.sign (fderiv ℝ (fun z => vec (q z)) x).det := fun x hx hx0 => by
      rw [det_fderiv_poleMap hq h0 hx (hneg x hx hx0).1, Left.sign_neg, sign_mul,
        sign_pos (pow_pos (inv_pos.2 (sub_pos.2 hx)) 3), one_mul]
    have hsum : ∑ᶠ x ∈ poleCore q ∩ poleMap q ⁻¹' {0},
        (SignType.sign (fderiv ℝ (poleMap q) x).det : ℤ) = -negativeCount q := by
      rw [negativeCount, ← finsum_neg_distrib, hset]
      refine finsum_congr fun x => ?_
      rw [← finsum_neg_distrib]
      refine finsum_congr fun hx => ?_
      have hx' := hset.symm ▸ hx
      rw [hdet x (hCU hx'.1) hx'.2]
      simp
    rw [smoothNumber, integral_cubeTraceForm_composeOn hU hF contDiff_twistRotation
      (fun y => one_pos.trans_eq (det_twistRotation y).symm) hC hCU (fun y => twistRotation_eq_one)
      hbig fun x hx hx0 => ?_, integral_cubeTraceForm_twistRotation, hsum]
    · push_cast
      field_simp
      ring
    · rw [det_fderiv_poleMap hq h0 hx (hneg x hx hx0).1]
      exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero (sub_pos.2 hx).ne'))
        (hreg x (hneg x hx hx0)))

/-- Quaternion maps which are one off a compact set are joined if the segments between their values
do not meet zero. -/
theorem locallyHomotopic_rotor {q' : VecThree → ℍ[ℝ]} (hq : Continuous q) (hq' : Continuous q')
    (hK : IsCompact K) (h1 : ∀ x ∉ K, q x = 1) (h1' : ∀ x ∉ K, q' x = 1)
    (h : ∀ (t : unitInterval) x, (1 - (t : ℝ)) • q x + (t : ℝ) • q' x ≠ 0) :
    LocallyHomotopic univ (fun x => rotor (q x)) fun x => rotor (q' x) := by
  refine ⟨fun z => rotor ((1 - (z.1 : ℝ)) • q z.2 + (z.1 : ℝ) • q' z.2), K, hK, subset_univ K,
    continuous_rotor.comp (by fun_prop), fun z => det_rotor_pos (h z.1 z.2), fun t x hx => ?_,
    fun x => by simp, fun x => by simp⟩
  simp only [h1 x hx, h1' x hx]
  rw [← add_smul, sub_add_cancel, one_smul, rotor_one]

/-- **The number of a continuous quaternion map** which is smooth near the points where it is real
and negative. -/
theorem hasLocalNumber_rotor_of_continuous {U : Set VecThree} (hq : Continuous q)
    (h0 : ∀ x, q x ≠ 0) (hK : IsCompact K) (h1 : ∀ x ∉ K, q x = 1) (hU : IsOpen U)
    (hqU : ContDiffOn ℝ ∞ q U) (hneg : negativeSet q ⊆ U)
    (hreg : ∀ x ∈ negativeSet q, (fderiv ℝ (fun z => vec (q z)) x).det ≠ 0) :
    HasLocalNumber (fun x => rotor (q x)) (-4 * negativeCount q) := by
  let N : Set ℍ[ℝ] := {p | vec p = 0 ∧ p.re ≤ 0}
  have hN : IsClosed N := (isClosed_singleton.preimage vec.continuous).inter
    (isClosed_le Quaternion.continuous_re continuous_const)
  have hN0 : ∀ x, q x ∈ N ↔ x ∈ negativeSet q := fun x => by
    refine and_congr_right fun hv => ⟨fun h => h.lt_of_ne fun h' => h0 x ?_, le_of_lt⟩
    rw [← coe_re_add_imag_vec (q x), hv, h']
    ext <;> simp
  have hset : negativeSet q = q ⁻¹' N := ext fun x => (hN0 x).symm
  have hnK : negativeSet q ⊆ K := fun x hx => by
    by_contra h
    have := hx.2
    rw [h1 x h] at this
    norm_num at this
  obtain ⟨L, hL, hnL, hLU⟩ := exists_compact_between
    (hK.of_isClosed_subset (hset ▸ hN.preimage hq) hnK) hU hneg
  obtain ⟨K', hK', hKK', -⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨ε, hε, hclose⟩ := ((hK'.diff isOpen_interior).image hq).exists_thickening_subset_open
    hN.isOpen_compl (by
      rintro _ ⟨x, hx, rfl⟩ hxN
      exact hx.2 (hnL ((hN0 x).1 hxN)))
  obtain ⟨g, hg, hgS, -⟩ := hq.exists_contMDiff_approx_and_eqOn (𝓡 3) ⊤ (ε := fun _ => ε)
    continuous_const (fun _ => hε) (S := L ∪ (interior K')ᶜ) (U := U ∪ Kᶜ)
    (hL.isClosed.union isOpen_interior.isClosed_compl)
    ((hU.union hK.isClosed.isOpen_compl).mem_nhdsSet.2
      (union_subset_union hLU (compl_subset_compl.2 hKK')))
    (hqU.union_of_isOpen (contDiffOn_const.congr h1) hU hK.isClosed.isOpen_compl).contMDiffOn
  have hseg : ∀ (t : unitInterval) x, x ∉ negativeSet q →
      (1 - (t : ℝ)) • q x + (t : ℝ) • g x ∉ N := fun t x hx => by
    by_cases hxS : x ∈ L ∪ (interior K')ᶜ
    · rw [hgS hxS, ← add_smul, sub_add_cancel, one_smul, hN0]
      exact hx
    · rw [mem_union, not_or, notMem_compl_iff] at hxS
      refine hclose (Metric.mem_thickening_iff.2 ⟨q x, ⟨x, ⟨interior_subset hxS.2,
        fun h => hxS.1 (interior_subset h)⟩, rfl⟩, ?_⟩)
      exact Metric.mem_ball.1 (convex_ball _ _ (Metric.mem_ball_self hε) (Metric.mem_ball.2 (hg x))
        (sub_nonneg.2 t.2.2) t.2.1 (by ring))
  have hgq : ∀ x ∈ negativeSet q, g =ᶠ[𝓝 x] q := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds (hnL hx)] with z hz
    exact hgS (Or.inl (interior_subset hz))
  have hg1 : ∀ x ∉ negativeSet q, g x ∉ N := fun x hx => by simpa using hseg 1 x hx
  have hgn : negativeSet g = negativeSet q := by
    ext x
    by_cases hx : x ∈ negativeSet q
    · exact iff_of_true (by simpa [negativeSet, (hgq x hx).eq_of_nhds] using hx) hx
    · exact iff_of_false (fun h => hg1 x hx ⟨h.1, h.2.le⟩) hx
  have hd : ∀ x ∈ negativeSet q,
      fderiv ℝ (fun z => vec (g z)) x = fderiv ℝ (fun z => vec (q z)) x :=
    fun x hx => ((hgq x hx).fun_comp vec).fderiv_eq
  have h00 : (0 : ℍ[ℝ]) ∈ N := by simp [N]
  have hK1 : ∀ x ∉ K', q x = 1 := fun x hx => h1 x fun h => hx (interior_subset (hKK' h))
  have hK1' : ∀ x ∉ K', g x = 1 := fun x hx =>
    (hgS (Or.inr fun h => hx (interior_subset h))).trans (hK1 x hx)
  have h2 := hasLocalNumber_rotor (q := g) g.contMDiff.contDiff (fun x h => ?_) hK' hK1'
    fun x hx => ?_
  · have h3 : negativeCount g = negativeCount q := by
      rw [negativeCount, negativeCount, hgn]
      exact finsum_congr fun x => finsum_congr fun hx => by rw [hd x hx]
    rw [← h3]
    refine h2.congr (locallyHomotopic_rotor g.contMDiff.continuous hq hK' hK1' hK1 fun t x h => ?_)
    by_cases hx : x ∈ negativeSet q
    · rw [(hgq x hx).eq_of_nhds, ← add_smul, sub_add_cancel, one_smul] at h
      exact h0 x h
    · have h4 := hseg (unitInterval.symm t) x hx
      rw [unitInterval.coe_symm_eq, sub_sub_cancel, add_comm, h] at h4
      exact h4 h00
  · by_cases hx : x ∈ negativeSet q
    · exact h0 x ((hgq x hx).eq_of_nhds ▸ h)
    · exact hg1 x hx (h ▸ h00)
  · rw [hgn] at hx
    rw [hd x hx]
    exact hreg x hx

end FurtherProofs.KuperbergFramed

end
