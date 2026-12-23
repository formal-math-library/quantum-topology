/-
The map that cuts the exterior of a knot from the tubes in the collars.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.Collars
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The cut in the collars

## Main definitions and results

* `SingularDetection.tubeChart`, `SingularDetection.closureChart`: the charts about the two tori
  before and after.
* `SingularDetection.isCollarPair_tubeChart`, `SingularDetection.isCollarPair_closureChart`: their
  collars.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Lasagna.SphereSquare
open Set Filter Topology Metric Real
open SingularInstanton (greatDisk)
open scoped Manifold ContDiff ComplexOrder

noncomputable section

namespace FurtherProofs.SingularDetection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The charts about the knot and about its meridian. -/
def tubeChart (T : Knot.Tube K) (m : ℝ) :
    Fin 2 → Circle → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ![fun p z => meridianPoint T p (-(rexp m * z)),
    fun p z => meridianPoint T p (-(rexp (-m) * z) - 1)]

/-- The charts between the great circles and in the closure. -/
def closureChart (T : Knot.Tube K) (m : ℝ) :
    Fin 2 → Circle → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ Closed T :=
  ![fun p z => .inl (unitPoint (z, (p : ℂ))),
    fun p z => .inr (closurePlanePoint T m p (-(rexp (-m) * z)))]

variable {T : Knot.Tube K} {o : Manifold.Orientation (𝓡 3) (Closed T)}
  {hw : InstantonFloer.IsLinkLocus ∅ (closureCurve T)} {m δ : ℝ}
  {G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {z : ℂ}

/-- The norm of a multiple. -/
theorem norm_neg_exp_mul (r : ℝ) (z : ℂ) : ‖-((rexp r : ℂ) * z)‖ = rexp r * ‖z‖ := by
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos r).le]

/-- The logarithm of the norm of a multiple. -/
theorem log_norm_neg_exp_mul (r : ℝ) (hz : z ≠ 0) :
    Real.log ‖-((rexp r : ℂ) * z)‖ = r + Real.log ‖z‖ := by
  rw [norm_neg_exp_mul, Real.log_mul (exp_pos r).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]

/-- The circles about the meridian are small. -/
theorem norm_lt_of_mem_thinAnnulus (hz : z ∈ thinAnnulus m δ) :
    ‖-((rexp (-m) : ℂ) * z)‖ < rexp (-(m / 2)) := by
  rw [norm_neg_exp_mul, show -(m / 2) = -m + m / 2 by ring, Real.exp_add]
  exact mul_lt_mul_of_pos_left ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz.1)).1
    (abs_lt.1 hz.2.1).2) (exp_pos _)

/-- The places of the collar in the closure. -/
theorem IsPlaneMap.mem_planeDomain_of_mem_thinAnnulus (h : IsPlaneMap m δ G)
    (hz : z ∈ thinAnnulus m δ) : -((rexp (-m) : ℂ) * z) ∈ planeDomain m := by
  refine mem_planeDomain_of_notMem h.pos
    (neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (exp_pos _).ne') hz.1)) ?_ fun h1 => ?_
  · rw [log_norm_neg_exp_mul _ hz.1, abs_lt]
    obtain ⟨h1, h2⟩ := abs_lt.1 hz.2.1
    constructor <;> linarith [h.pos]
  · exact (norm_mem_Icc_of_mem_core h.pos h1).1.not_gt (norm_lt_of_mem_thinAnnulus hz)

/-- The places of the collar about the meridian. -/
theorem IsPlaneMap.half_lt_norm_of_mem_thinAnnulus (h : IsPlaneMap m δ G)
    (hz : z ∈ thinAnnulus m δ) : 1 / 2 < ‖-((rexp (-m) : ℂ) * z) - 1‖ := by
  refine h.half_lt_norm ?_ ?_
  · rw [sub_add_cancel, norm_neg_exp_mul]
    exact hz.2.2.2
  · rw [sub_add_cancel]
    exact norm_lt_of_mem_thinAnnulus hz

/-- The maps about the knot and its meridian are charts. -/
theorem isSolidChart_tubeChart (h : IsPlaneMap m δ G)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin 2) :
    IsSolidChart (Manifold.sphereOrientation 3) (tubeChart T m i) (thinAnnulus m δ) := by
  fin_cases i
  · exact (isSolidChart_meridianPoint hT).comp_of_hasDerivAt
      (fun z => ((hasDerivAt_id z).const_mul (rexp m : ℂ)).neg) (fun _ => by simp)
      fun z hz => neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (exp_pos m).ne') hz.1)
  · exact (isSolidChart_meridianPoint hT).comp_of_hasDerivAt
      (fun z => (((hasDerivAt_id z).const_mul (rexp (-m) : ℂ)).neg).sub_const 1) (fun _ => by simp)
      fun z hz => norm_pos_iff.1
          (lt_of_le_of_lt (by norm_num) (h.half_lt_norm_of_mem_thinAnnulus hz))

/-- The maps between the great circles and in the closure are charts. -/
theorem isSolidChart_closureChart (h : IsPlaneMap m δ G)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (ho : ((Manifold.sphereOrientation 3).restrictOpens (exteriorInterior T)).Preserves o
      (gluing T).inl) (i : Fin 2) :
    IsSolidChart (Y := (hopfClosure o hw).Y) (hopfClosure o hw).orientation (closureChart T m i)
      (thinAnnulus m δ) := by
  fin_cases i
  · exact (isSolidChart_unitPoint'.mono (subset_univ _)).inl
  · exact ((isSolidChart_closurePlanePoint hT ho h).comp_of_hasDerivAt
      (fun z => ((hasDerivAt_id z).const_mul (rexp (-m) : ℂ)).neg) (fun _ => by simp)
      fun z hz => h.mem_planeDomain_of_mem_thinAnnulus hz).inr

/-- The positive half line. -/
theorem exists_neg_eq_neg_iff {r : ℝ} (hr : 0 ≤ r) :
    (∃ x : ℝ, r ≤ x ∧ -z = -x) ↔ r ≤ ‖z‖ ∧ 0 ≤ z := by
  constructor
  · rintro ⟨x, hx, h⟩
    have hx0 := hr.trans hx
    rw [neg_injective h, Complex.norm_real, Real.norm_of_nonneg hx0]
    exact ⟨hx, Complex.zero_le_real.2 hx0⟩
  · rintro ⟨h, h0⟩
    exact ⟨‖z‖, h, congrArg _ (Complex.eq_coe_norm_of_nonneg h0)⟩

/-- The circles about the knot are large. -/
theorem one_lt_norm_of_mem_thinAnnulus (hz : z ∈ thinAnnulus m δ) : 1 < ‖(rexp m : ℂ) * z‖ := by
  have h0 := log_norm_neg_exp_mul m hz.1
  rw [norm_neg] at h0
  refine (Real.log_pos_iff (norm_nonneg _)).1 ?_
  rw [h0]
  linarith [(abs_lt.1 hz.2.1).1, (abs_nonneg _).trans_lt hz.2.1]

/-- **The collars about the knot and its meridian.** -/
theorem isCollarPair_tubeChart (h : IsPlaneMap m δ G)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk' : ∀ s, 0 < deriv k s) (hU : ∀ s (b : Circle), (rexp (-k s) : ℂ) * b ∈ thinAnnulus m δ) :
    IsCollarPair (meridianLink T) {(1, 1)} fun i q =>
      tubeChart T m i q.1.1 (rexp (-k q.2) * q.1.2) := by
  have he (r : ℝ) : (rexp r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exp_pos r).ne'
  have h0 {z : ℂ} (hz : z ∈ thinAnnulus m δ) : -((rexp m : ℂ) * z) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (he m) hz.1)
  have h1 {z : ℂ} (hz : z ∈ thinAnnulus m δ) : -((rexp (-m) : ℂ) * z) - 1 ≠ 0 :=
    norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) (h.half_lt_norm_of_mem_thinAnnulus hz))
  refine isCollarPair_of_isSolidChart (isSolidChart_tubeChart h hT) hk hk' hU ?_ ?_ ?_ ?_
  · intro i p q z w hz hw e
    fin_cases i
    · obtain ⟨h2, h3⟩ := meridianPoint_injective T (h0 hz) (h0 hw) e
      exact ⟨h2, mul_left_cancel₀ (he m) (neg_injective h3)⟩
    · obtain ⟨h2, h3⟩ := meridianPoint_injective T (h1 hz) (h1 hw) e
      exact ⟨h2, mul_left_cancel₀ (he (-m)) (neg_injective (sub_left_injective h3))⟩
  · intro p q z w hz hw e
    have h2 := (meridianPoint_injective T (h0 hz) (h1 hw) e).2
    have h3 := h.norm_lt_of_norm_add_one_le (ξ := -((rexp (-m) : ℂ) * w) - 1)
      (by rw [sub_add_cancel, norm_neg_exp_mul]; exact hw.2.2.2)
    rw [← h2, norm_neg_exp_mul] at h3
    exact h3.not_ge hz.2.2.1
  · intro i p z hz
    fin_cases i
    · refine (meridianPoint_mem_link_iff (h0 hz)).not.2 fun h2 => ?_
      have h3 := one_lt_norm_of_mem_thinAnnulus hz
      rw [neg_injective h2, norm_one] at h3
      exact lt_irrefl 1 h3
    · exact (meridianPoint_mem_link_iff (h1 hz)).not.2 fun h2 =>
        neg_ne_zero.2 (mul_ne_zero (he (-m)) hz.1) (by simpa using h2)
  · intro i p z hz
    fin_cases i
    · refine (meridianPoint_mem_curve_iff (h0 hz)).trans (and_congr_right' ?_)
      rw [exists_neg_eq_neg_iff zero_le_one, exp_mul_nonneg_iff]
      exact and_iff_right (one_lt_norm_of_mem_thinAnnulus hz).le
    · exact (meridianPoint_mem_curve_iff (h1 hz)).trans
        (and_congr_right' (exists_sub_one_eq_neg_iff (-m)))

/-- **The collars between the great circles and in the closure.** -/
theorem isCollarPair_closureChart (h : IsPlaneMap m δ G)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (ho : ((Manifold.sphereOrientation 3).restrictOpens (exteriorInterior T)).Preserves o
      (gluing T).inl) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk' : ∀ s, 0 < deriv k s) (hU : ∀ s (b : Circle), (rexp (-k s) : ℂ) * b ∈ thinAnnulus m δ) :
    IsCollarPair (hopfClosure o hw) {(1, 1)} fun i q =>
      closureChart T m i q.1.1 (rexp (-k q.2) * q.1.2) := by
  have he (r : ℝ) : (rexp r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exp_pos r).ne'
  have h0 (z : ℂ) (p : Circle) : (z, (p : ℂ)) ≠ 0 := fun h =>
    Circle.coe_ne_zero p (congrArg Prod.snd h)
  refine isCollarPair_of_isSolidChart (isSolidChart_closureChart h hT ho) hk hk' hU ?_ ?_ ?_ ?_
  · intro i p q z w hz hw e
    fin_cases i
    · exact unitPoint_snd_injective (Sum.inl_injective e)
    · obtain ⟨h2, h3⟩ := closurePlanePoint_injective h.pos (h.mem_planeDomain_of_mem_thinAnnulus hz)
        (h.mem_planeDomain_of_mem_thinAnnulus hw) (by
          rw [log_norm_neg_exp_mul _ hz.1, log_norm_neg_exp_mul _ hw.1, abs_lt]
          have h2 := abs_lt.1 hz.2.1
          have h3 := abs_lt.1 hw.2.1
          constructor <;> linarith [h.pos]) (Sum.inr_injective e)
      exact ⟨h2, mul_left_cancel₀ (he (-m)) (neg_injective h3)⟩
  · intro p q z w hz hw e
    exact Sum.inl_ne_inr e
  · intro i p z hz
    fin_cases i
    · exact ((mem_link_iff_of_eq_inl rfl).trans (unitPoint_mem_link_iff (h0 z p))).not.2
        (not_or.2 ⟨Circle.coe_ne_zero p, hz.1⟩)
    · exact notMem_link_of_eq_inr rfl
  · intro i p z hz
    fin_cases i
    · exact ((mem_curve_iff_of_eq_inl rfl).trans (unitPoint_mem_curve_iff (h0 z p))).trans
        (and_congr_left' circle_nonneg_iff)
    · have h1 := h.mem_planeDomain_of_mem_thinAnnulus hz
      refine ((mem_curve_iff_of_eq_inr rfl).trans
        (closurePlanePoint_mem_closureCurve_iff h1)).trans (and_congr_right' ?_)
      rw [← exists_eq_neg_iff h1.1, exists_neg_eq_neg_iff le_rfl, exp_mul_nonneg_iff]
      exact and_iff_right (norm_nonneg _)

end FurtherProofs.SingularDetection
