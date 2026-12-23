/-
The weighted spaces of sections over the cylinder on an open part of the sphere with a smooth
metric.
-/
import Canon.InstantonFloer.Orientation.TrajectorySign
import Canon.Lemmas.InstantonFloer.SobolevSections.Separation
import Mathlib.Analysis.Matrix.PosDef

/-!
# The norms of the cylinder data

For a smooth metric on an open part `V` of the sphere the pointwise norm of the sections over
`ℝ × V` is a positive quadratic form in the value.  So the weighted spaces are vector spaces, and
smooth sections with compact support separate their elements.

## Main results

* `SingularInstanton.isQuadratic_cylinderData`: the pointwise norm is a positive quadratic form.
* `SingularInstanton.isOpenPart_cylinderData`: the part `ℝ × V` is open.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton

variable {U V : Set ℍ[ℝ]} {G : Gram}

/-- The square of the pointwise norm as a form in the value at the point `x`. -/
def valueForm (G : Gram) (x : ℍ[ℝ]) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ℝ :=
  ‖v.1‖ ^ 2 + ∑ c, ∑ d, (G x)⁻¹ c d * ⟪v.2 c, v.2 d⟫

theorem pairNorm_eq (G : Gram) (u : Pair) (x : ℍ[ℝ]) :
    pairNorm G u x = Real.sqrt (valueForm G x (u.1 x, fun a => u.2 a x)) := rfl

/-- The form is positive on non-zero values where the metric is positive definite. -/
theorem valueForm_pos {x : ℍ[ℝ]} (hG : (G x).PosDef) {v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])} (hv : v ≠ 0) :
    0 < valueForm G x v := by
  have hsum : ∑ c, ∑ d, (G x)⁻¹ c d * ⟪v.2 c, v.2 d⟫ =
      (fun c => (v.2 c).re) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (v.2 c).re) +
        (fun c => (v.2 c).imI) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (v.2 c).imI) +
        (fun c => (v.2 c).imJ) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (v.2 c).imJ) +
        (fun c => (v.2 c).imK) ⬝ᵥ (G x)⁻¹.mulVec fun c => (v.2 c).imK := by
    simp only [inner_eq_components, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have h0 : ∀ p : Fin 3 → ℝ, 0 ≤ p ⬝ᵥ (G x)⁻¹.mulVec p := fun p => by
    have h := hG.inv.posSemidef.dotProduct_mulVec_nonneg p
    rwa [star_trivial] at h
  have h1 : ∀ p : Fin 3 → ℝ, p ≠ 0 → 0 < p ⬝ᵥ (G x)⁻¹.mulVec p := fun p hp => by
    have h := hG.inv.dotProduct_mulVec_pos hp
    rwa [star_trivial] at h
  have a1 := h0 fun c => (v.2 c).re
  have a2 := h0 fun c => (v.2 c).imI
  have a3 := h0 fun c => (v.2 c).imJ
  have a4 := h0 fun c => (v.2 c).imK
  rw [valueForm, hsum]
  by_cases hv1 : v.1 = 0
  · obtain ⟨a, ha⟩ : ∃ a, v.2 a ≠ 0 := by
      by_contra h
      exact hv (Prod.ext hv1 (funext fun a => not_not.1 (not_exists.1 h a)))
    have hn := sq_nonneg ‖v.1‖
    by_cases r1 : (fun c => (v.2 c).re) = 0
    · by_cases r2 : (fun c => (v.2 c).imI) = 0
      · by_cases r3 : (fun c => (v.2 c).imJ) = 0
        · by_cases r4 : (fun c => (v.2 c).imK) = 0
          · refine (ha ?_).elim
            ext
            exacts [congrFun r1 a, congrFun r2 a, congrFun r3 a, congrFun r4 a]
          · linarith [h1 _ r4]
        · linarith [h1 _ r3]
      · linarith [h1 _ r2]
    · linarith [h1 _ r1]
  · have : 0 < ‖v.1‖ ^ 2 := by positivity
    linarith

theorem valueForm_nonneg {x : ℍ[ℝ]} (hG : (G x).PosDef) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    0 ≤ valueForm G x v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [valueForm]
  · exact (valueForm_pos hG hv).le

theorem valueForm_smul (G : Gram) (x : ℍ[ℝ]) (c : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    valueForm G x (c • v) = c ^ 2 * valueForm G x v := by
  simp only [valueForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, norm_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_add,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem valueForm_add_add_sub (G : Gram) (x : ℍ[ℝ]) (v w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    valueForm G x (v + w) + valueForm G x (v - w) = 2 * valueForm G x v + 2 * valueForm G x w := by
  simp only [valueForm, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply,
    Pi.sub_apply, norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, Fin.sum_univ_three]
  ring

/-- The energy of a section over the cylinder at a point of the open part. -/
theorem energy_cylinderData {u : PairPath} {p : ℝ × EuclideanSpace ℝ (Fin 4)}
    (hG : (G (toQuaternion p.2)).PosDef) :
    (cylinderData V G).energy (cylinderData V G).norm u p =
      Real.sqrt (G (toQuaternion p.2)).det * valueForm G (toQuaternion p.2) (valueAt u p) := by
  show _ * pairNorm G (u p.1) (toQuaternion p.2) ^ 2 = _
  rw [pairNorm]
  exact congrArg _ (Real.sq_sqrt (valueForm_nonneg hG (valueAt u p)))

/-- The part `ℝ × V` of the cylinder is open. -/
theorem isOpenPart_cylinderData (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) :
    (cylinderData V G).IsOpenPart where
  norm_eq_one _ x hx := by
    have hx : x ∈ V := hx
    rw [hV] at hx
    exact mem_sphere_zero_iff_norm.1 hx.2
  exists_isOpen := ⟨{q | q.2 ∈ U}, hU.preimage continuous_snd, fun _ x hx => by
    show x ∈ V ↔ x ∈ U
    rw [hV]
    exact and_iff_left (mem_sphere_zero_iff_norm.2 hx)⟩

/-- A continuous function on the open part as a function of a point and a value. -/
theorem continuousOn_comp_point {f : ℍ[ℝ] → ℝ} (hf : ContinuousOn f V) : ContinuousOn
    (fun q : (ℝ × ℍ[ℝ]) × (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) => f q.1.2) {q | q.1.2 ∈ V} :=
  hf.comp (by fun_prop : Continuous fun q : (ℝ × ℍ[ℝ]) × (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) =>
    q.1.2).continuousOn fun _ hq => hq

variable (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (hG : ∀ a d, SmoothOn (fun y => G y a d) V)
  (hpos : ∀ x ∈ V, (G x).PosDef)
include hV hG hpos

/-- The coefficients of the energy are continuous. -/
theorem continuousOn_coefficients : ContinuousOn (fun x => Real.sqrt (G x).det) V ∧
    ∀ c d, ContinuousOn (fun x => (G x)⁻¹ c d) V := by
  have hs : V ⊆ sphere 0 1 := hV ▸ Set.inter_subset_right
  have hc : ContinuousOn G V :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun d => (hG a d).continuousOn hs
  have hd : ContinuousOn (fun x => (G x).det) V :=
    Continuous.comp_continuousOn (g := Matrix.det) (Continuous.matrix_det continuous_id) hc
  refine ⟨hd.sqrt, fun c d => ?_⟩
  have ha : ContinuousOn (fun x => (G x).adjugate c d) V :=
    Continuous.comp_continuousOn (g := fun M : Matrix (Fin 3) (Fin 3) ℝ => M.adjugate c d)
      ((continuous_apply d).comp ((continuous_apply c).comp
        (Continuous.matrix_adjugate continuous_id))) hc
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hd.inv₀ fun x hx => (hpos x hx).det_pos.ne').mul ha

/-- The form is continuous in the point of the open part and the value. -/
theorem continuousOn_valueForm : ContinuousOn
    (fun q : (ℝ × ℍ[ℝ]) × (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) => valueForm G q.1.2 q.2) {q | q.1.2 ∈ V} := by
  have h2 := (continuousOn_coefficients hV hG hpos).2
  unfold valueForm
  refine (by fun_prop : Continuous fun q : (ℝ × ℍ[ℝ]) × (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) =>
    ‖q.2.1‖ ^ 2).continuousOn.add (continuousOn_finsetSum _ fun c _ =>
      continuousOn_finsetSum _ fun d _ => (continuousOn_comp_point (h2 c d)).mul ?_)
  exact (by fun_prop : Continuous fun q : (ℝ × ℍ[ℝ]) × (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) =>
    ⟪q.2.2 c, q.2.2 d⟫).continuousOn

include hU

/-- For a smooth metric the pointwise norm over the cylinder is a positive quadratic form in the
value. -/
theorem isQuadratic_cylinderData :
    (cylinderData V G).IsQuadratic (cylinderData V G).norm where
  congr {u w p} h := by
    have h1 : (u p.1).1 (toQuaternion p.2) = (w p.1).1 (toQuaternion p.2) := congrArg Prod.fst h
    have h2 : ∀ a, (u p.1).2 a (toQuaternion p.2) = (w p.1).2 a (toQuaternion p.2) :=
      fun a => congrFun (congrArg Prod.snd h) a
    show _ * pairNorm G (u p.1) (toQuaternion p.2) ^ 2 =
      _ * pairNorm G (w p.1) (toQuaternion p.2) ^ 2
    simp only [pairNorm, h1, h2]
  zero p := by
    show _ * pairNorm G (0 : Pair) (toQuaternion p.2) ^ 2 = 0
    simp [pairNorm]
  nonneg u p _ := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  add_le u w p hp := by
    have h := hpos _ hp
    rw [energy_cylinderData h, energy_cylinderData h, energy_cylinderData h, valueAt_add,
      Pi.add_apply]
    have h1 := valueForm_add_add_sub G (toQuaternion p.2) (valueAt u p) (valueAt w p)
    have h2 := valueForm_nonneg h (valueAt u p - valueAt w p)
    nlinarith [Real.sqrt_nonneg (G (toQuaternion p.2)).det]
  smul c u p hp := by
    have h := hpos _ hp
    rw [energy_cylinderData h, energy_cylinderData h, valueAt_smul, Pi.smul_apply, valueForm_smul]
    ring
  aemeasurable u hu := by
    obtain ⟨h1, h2⟩ := continuousOn_coefficients hV hG hpos
    set V' : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := {p | toQuaternion p.2 ∈ V} with hV'
    have hq : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => toQuaternion p.2 :=
      continuous_toQuaternion.comp continuous_snd
    have hm : MeasurableSet V' := by
      rw [hV', hV]
      exact (hU.preimage hq).measurableSet.inter (isClosed_sphere.preimage hq).measurableSet
    have hc : ∀ {g : ℍ[ℝ] → ℝ}, ContinuousOn g V → AEMeasurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => g (toQuaternion p.2))
        (cylinderMeasure.restrict V') := fun hg =>
      (hg.comp hq.continuousOn fun p hp => hp).aemeasurable hm
    have hu' : AEStronglyMeasurable u (cylinderMeasure.restrict V') :=
      u.aestronglyMeasurable.restrict
    have e : ∀ a : Fin 3, Continuous fun v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => v.2 a :=
      fun a => (continuous_apply a).comp continuous_snd
    have hi : AEMeasurable (fun p => Real.sqrt (G (toQuaternion p.2)).det *
        valueForm G (toQuaternion p.2) (u p)) (cylinderMeasure.restrict V') :=
      (hc h1).mul ((((continuous_fst.comp_aestronglyMeasurable hu').norm.pow 2).aemeasurable).add
        (Finset.aemeasurable_fun_sum _ fun c _ => Finset.aemeasurable_fun_sum _ fun d _ =>
          (hc (h2 c d)).mul (AEStronglyMeasurable.inner (𝕜 := ℝ)
            ((e c).comp_aestronglyMeasurable hu')
              ((e d).comp_aestronglyMeasurable hu')).aemeasurable))
    refine ((aemeasurable_indicator_iff hm).2 hi).congr ?_
    filter_upwards [hu] with p hp
    by_cases hpV : toQuaternion p.2 ∈ V
    · rw [Set.indicator_of_mem (show p ∈ V' from hpV), energy_cylinderData (hpos _ hpV),
        valueAt_ofClass]
    · rw [Set.indicator_of_notMem (show p ∉ V' from hpV)]
      have h0 := hp hpV
      rw [← valueAt_ofClass] at h0
      have e1 : (ofClass u p.1).1 (toQuaternion p.2) = 0 := congrArg Prod.fst h0
      have e2 : ∀ a, (ofClass u p.1).2 a (toQuaternion p.2) = 0 :=
        fun a => congrFun (congrArg Prod.snd h0) a
      show 0 = _ * pairNorm G (ofClass u p.1) (toQuaternion p.2) ^ 2
      simp [pairNorm, e1, e2]
  bounds K hK hKV := by
    have hc : ContinuousOn (fun q : (ℝ × ℍ[ℝ]) × (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) =>
        Real.sqrt (G q.1.2).det * valueForm G q.1.2 q.2) {q | q.1.2 ∈ V} :=
      (continuousOn_comp_point (continuousOn_coefficients hV hG hpos).1).mul
        (continuousOn_valueForm hV hG hpos)
    have hS : IsCompact (K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1) := hK.prod (isCompact_sphere 0 1)
    have hsub : K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1 ⊆ {q | q.1.2 ∈ V} :=
      fun q hq => hKV _ hq.1
    have hc' := hc.mono hsub
    have hdet : ∀ x ∈ V, 0 < Real.sqrt (G x).det := fun x hx => Real.sqrt_pos.2 (hpos x hx).det_pos
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc'
    obtain ⟨c, hc0, hcm⟩ : ∃ c > 0, ∀ q ∈ K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1,
        c ≤ Real.sqrt (G q.1.2).det * valueForm G q.1.2 q.2 := by
      rcases (K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun q hq => by simp [he] at hq⟩
      · obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne hc'
        refine ⟨_, mul_pos (hdet _ (hKV _ hq.1)) (valueForm_pos (hpos _ (hKV _ hq.1)) ?_),
          fun r hr => hmin hr⟩
        rintro h0
        have := hq.2
        simp [h0] at this
    refine ⟨c, hc0, C, fun u p hp => ?_⟩
    rw [energy_cylinderData (hpos _ (hKV _ hp))]
    rcases eq_or_ne (valueAt u p) 0 with h0 | h0
    · rw [h0]
      simp [valueForm]
    · have hn : 0 < ‖valueAt u p‖ := norm_pos_iff.2 h0
      have hm : ((p.1, toQuaternion p.2), ‖valueAt u p‖⁻¹ • valueAt u p) ∈
          K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1 := ⟨hp, by simp [norm_smul, hn.ne']⟩
      have e1 := hcm _ hm
      have e2 := (le_abs_self _).trans (hC _ hm)
      simp only [valueForm_smul, inv_pow] at e1 e2
      have hs : 0 < ‖valueAt u p‖ ^ 2 := by positivity
      constructor
      · rw [← le_div_iff₀ hs]
        exact e1.trans_eq (by ring)
      · rw [← div_le_iff₀ hs]
        exact (Eq.le (by ring)).trans e2

end SingularInstanton
