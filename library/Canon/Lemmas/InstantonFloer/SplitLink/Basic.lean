/-
Two unlinked circles of the 3-sphere with an arc between them.
-/
import Canon.InstantonFloer.Orbifold
import Canon.Lemmas.InstantonFloer.HopfModel.Homotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A split link with an arc

* `SingularInstanton.splitArcLink`: the circles `x₀ = ± 3/5`, `x₃ = 0` of the 3-sphere, which lie
  on the two sides of the great 2-sphere `x₀ = 0`, with the arc of the great circle
  `x₂ = x₃ = 0` through `(0, 1, 0, 0)` from one to the other.
* `SingularInstanton.splitFn = (x₀ + x₃ i)² - 9/25`: a defining function of the link.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Metric

noncomputable section

namespace SingularInstanton

/-- The height `± 3/5` of the two circles. -/
def splitHeight (i : Fin 2) : ℝ := if i = 0 then 3 / 5 else -(3 / 5)

/-- The square of the height is `9/25`. -/
theorem splitHeight_sq (i : Fin 2) : splitHeight i ^ 2 = 9 / 25 := by
  fin_cases i <;> simp [splitHeight] <;> norm_num

/-- The circles `(± 3/5, (4/5) cos t, (4/5) sin t, 0)`. -/
def splitCircle (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[splitHeight i, 4 / 5 * Real.cos t, 4 / 5 * Real.sin t, 0]

/-- The velocity of the circles. -/
theorem hasDerivAt_splitCircle (i : Fin 2) (t : ℝ) :
    HasDerivAt (splitCircle i)
      (!₂[0, -(4 / 5 * Real.sin t), 4 / 5 * Real.cos t, 0] : EuclideanSpace ℝ (Fin 4)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro j
  fin_cases j
  · exact hasDerivAt_const t (splitHeight i)
  · exact ((Real.hasDerivAt_cos t).const_mul (4 / 5)).congr_deriv (by simp)
  · exact (Real.hasDerivAt_sin t).const_mul (4 / 5)
  · exact hasDerivAt_const t (0 : ℝ)

/-- The circles lie on the sphere. -/
theorem splitCircle_mem_sphere (i : Fin 2) (t : ℝ) :
    splitCircle i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_four]
  simp [splitCircle]
  nlinarith [splitHeight_sq i, Real.sin_sq_add_cos_sq t]

/-- The two circles as a link. -/
def splitLink : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Knot.Link.ofSphereCurve splitCircle
    (fun i => by
      rw [contDiff_euclidean]
      intro j
      fin_cases j
      · exact contDiff_const
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul Real.contDiff_sin
      · exact contDiff_const)
    splitCircle_mem_sphere
    (fun i t => by simp only [splitCircle, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun i t h => by
      have h' := (hasDerivAt_splitCircle i t).deriv.symm.trans h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h'
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) h'
      simp at h1 h2
      nlinarith [Real.sin_sq_add_cos_sq t])
    (fun i j s t h => by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) h
      simp [splitCircle] at h0 h1 h2
      refine ⟨?_, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h1 h2⟩
      fin_cases i <;> fin_cases j <;> simp [splitHeight] at h0 ⊢ <;> linarith)

/-- The end angle of the arc, with cosine `3/5`. -/
def splitAngle : ℝ := Real.arccos (3 / 5)

/-- The cosine and the sine of the end angle, and where it lies. -/
theorem splitAngle_spec :
    Real.cos splitAngle = 3 / 5 ∧ Real.sin splitAngle = 4 / 5 ∧
      0 < splitAngle ∧ splitAngle < Real.pi / 2 := by
  refine ⟨Real.cos_arccos (by norm_num) (by norm_num), ?_, Real.arccos_pos.2 (by norm_num),
    Real.arccos_lt_pi_div_two.2 (by norm_num)⟩
  rw [splitAngle, Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The angle along the arc. -/
def splitParam (s : ℝ) : ℝ := splitAngle + (Real.pi - 2 * splitAngle) * s

/-- The arc `(cos u, sin u, 0, 0)`. -/
def splitArc (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (splitParam s), Real.sin (splitParam s), 0, 0]

/-- The speed of the arc is positive. -/
theorem splitSpeed_pos : 0 < Real.pi - 2 * splitAngle := by
  linarith [splitAngle_spec.2.2.2]

/-- The velocity of the arc. -/
theorem hasDerivAt_splitArc (s : ℝ) :
    HasDerivAt splitArc (!₂[-Real.sin (splitParam s) * (Real.pi - 2 * splitAngle),
      Real.cos (splitParam s) * (Real.pi - 2 * splitAngle), 0, 0] : EuclideanSpace ℝ (Fin 4)) s := by
  have hc : HasDerivAt splitParam (Real.pi - 2 * splitAngle) s :=
    (((hasDerivAt_id s).const_mul _).const_add _).congr_deriv (by simp)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos _).comp s hc
  · exact (Real.hasDerivAt_sin _).comp s hc
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)

/-- The angles of the arc. -/
theorem splitParam_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    splitParam s ∈ Set.Icc splitAngle (Real.pi - splitAngle) := by
  have h := splitSpeed_pos
  constructor <;> simp only [splitParam] <;> nlinarith [hs.1, hs.2]

/-- A point of `ℝ⁴` is on the arc exactly when it is `(a, √(1 - a²), 0, 0)` with `|a| ≤ 3/5`. -/
theorem mem_splitArc_iff {p : EuclideanSpace ℝ (Fin 4)} :
    (∃ s ∈ Set.Icc (0 : ℝ) 1, p = splitArc s) ↔
      p 2 = 0 ∧ p 3 = 0 ∧ |p 0| ≤ 3 / 5 ∧ 0 ≤ p 1 ∧ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  obtain ⟨hc, hs, hp, hp2⟩ := splitAngle_spec
  constructor
  · rintro ⟨s, hs', rfl⟩
    obtain ⟨h1, h2⟩ := splitParam_mem hs'
    refine ⟨rfl, rfl, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
    · show -(3 / 5) ≤ Real.cos (splitParam s)
      rw [← hc, ← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
    · show Real.cos (splitParam s) ≤ 3 / 5
      rw [← hc]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hp.le (by linarith) h1
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    · show Real.cos (splitParam s) ^ 2 + Real.sin (splitParam s) ^ 2 = 1
      exact Real.cos_sq_add_sin_sq _
  · rintro ⟨h2, h3, h0, h1, hn⟩
    rw [abs_le] at h0
    set u := Real.arccos (p 0)
    have hcu : Real.cos u = p 0 := Real.cos_arccos (by linarith) (by linarith)
    have hsu : Real.sin u = p 1 := by
      rw [Real.sin_arccos, show 1 - p 0 ^ 2 = p 1 ^ 2 by linarith, Real.sqrt_sq h1]
    have hlo : splitAngle ≤ u := Real.arccos_le_arccos h0.2
    have hhi : u ≤ Real.pi - splitAngle := by
      rw [splitAngle, ← Real.arccos_neg]
      exact Real.arccos_le_arccos h0.1
    refine ⟨(u - splitAngle) / (Real.pi - 2 * splitAngle), ⟨div_nonneg (by linarith)
      splitSpeed_pos.le, (div_le_one splitSpeed_pos).2 (by linarith)⟩, ?_⟩
    have e : splitParam ((u - splitAngle) / (Real.pi - 2 * splitAngle)) = u := by
      rw [splitParam, mul_div_cancel₀ _ splitSpeed_pos.ne']
      ring
    ext k
    fin_cases k <;> simp [splitArc, e, hcu, hsu, h2, h3]

/-- The split link with its arc. -/
def splitArcLink : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  ArcLink.ofSphereCurve splitLink splitArc
    (by
      rw [contDiff_euclidean]
      intro j
      have h : ContDiff ℝ ∞ splitParam := contDiff_const.add (contDiff_const.mul contDiff_id)
      fin_cases j
      · exact Real.contDiff_cos.comp h
      · exact Real.contDiff_sin.comp h
      · exact contDiff_const
      · exact contDiff_const)
    (fun s => by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        Knot.norm_sq_eq_sum_four]
      simp [splitArc])
    (fun s _ h => by
      rw [(hasDerivAt_splitArc s).deriv] at h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h
      simp [splitSpeed_pos.ne'] at h0 h1
      nlinarith [Real.sin_sq_add_cos_sq (splitParam s)])
    (fun s hs s' hs' h => by
      have h0 : Real.cos (splitParam s) = Real.cos (splitParam s') :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
      have hp := splitAngle_spec.2.2
      have hm : ∀ {r}, r ∈ Set.Icc (0 : ℝ) 1 → splitParam r ∈ Set.Icc 0 Real.pi := fun hr =>
        ⟨by linarith [(splitParam_mem hr).1], by linarith [(splitParam_mem hr).2]⟩
      have h1 := Real.injOn_cos (hm hs) (hm hs') h0
      simp only [splitParam, add_right_inj] at h1
      exact mul_left_cancel₀ splitSpeed_pos.ne' h1)
    (fun s hs i t h => by
      have h0 : Real.cos (splitParam s) = splitHeight i :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
      obtain ⟨hc, -, hp, hp2⟩ := splitAngle_spec
      have hk := splitSpeed_pos
      have h1 : splitAngle < splitParam s := by simp only [splitParam]; nlinarith [hs.1]
      have h2 : splitParam s < Real.pi - splitAngle := by simp only [splitParam]; nlinarith [hs.2]
      have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi hp.le (by linarith) h1
      have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
      rw [Real.cos_pi_sub, hc, h0] at h4
      rw [hc, h0] at h3
      fin_cases i <;> simp [splitHeight] at h3 h4)
    ⟨0, 1, 0, 0, by decide, by
        obtain ⟨hc, hs, -⟩ := splitAngle_spec
        show splitArc 0 = splitCircle 0 0
        ext k
        fin_cases k <;> simp [splitArc, splitCircle, splitParam, splitHeight, hc, hs],
      by
        obtain ⟨hc, hs, -⟩ := splitAngle_spec
        have e : splitParam 1 = Real.pi - splitAngle := by simp only [splitParam]; ring
        show splitArc 1 = splitCircle 1 0
        ext k
        fin_cases k <;> simp [splitArc, splitCircle, e, splitHeight, hc, hs],
      fun c h => by
        have e : deriv (fun u => (splitLink 0 u : EuclideanSpace ℝ (Fin 4))) 0 =
            _ := (hasDerivAt_splitCircle 0 0).deriv
        rw [(hasDerivAt_splitArc 0).deriv, e] at h
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
        simp [splitParam, splitAngle_spec.2.1, splitSpeed_pos.ne'] at h1,
      fun c h => by
        have e : deriv (fun u => (splitLink 1 u : EuclideanSpace ℝ (Fin 4))) 0 =
            _ := (hasDerivAt_splitCircle 1 0).deriv
        rw [(hasDerivAt_splitArc 1).deriv, e] at h
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
        have e' : splitParam 1 = Real.pi - splitAngle := by simp only [splitParam]; ring
        simp [e', splitAngle_spec.2.1, splitSpeed_pos.ne'] at h1⟩

/-- The defining function `(x₀ + x₃ i)² - 9/25`. -/
def splitFn (x : ℍ[ℝ]) : ℂ := (⟨x.re, x.imK⟩ : ℂ) ^ 2 - 9 / 25

/-- A unit quaternion is on one of the two circles exactly when `x₀² = 9/25` and `x₃ = 0`. -/
theorem exists_eq_splitLink_iff {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (∃ i t, x = toQuaternion (splitArcLink.link i t)) ↔ x.re ^ 2 = 9 / 25 ∧ x.imK = 0 := by
  have hn : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx, mul_one]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨splitHeight_sq i, rfl⟩
  · rintro ⟨h0, h3⟩
    have hc : (5 / 4 * x.imI) ^ 2 + (5 / 4 * x.imJ) ^ 2 = 1 := by
      rw [h3] at hn
      linarith
    obtain ⟨t, hct, hst⟩ := Knot.exists_cos_eq_sin_eq hc
    obtain ⟨i, hi⟩ : ∃ i, splitHeight i = x.re := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h0.trans (by norm_num : (9 / 25 : ℝ) = (3 / 5) ^ 2))
        with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, by simp [splitHeight, h]⟩
    refine ⟨i, t, ?_⟩
    ext
    · exact hi.symm
    · show x.imI = 4 / 5 * Real.cos t
      rw [hct]; ring
    · show x.imJ = 4 / 5 * Real.sin t
      rw [hst]; ring
    · exact h3

/-- The complement of the two circles and the arc. -/
theorem mem_complement_splitArcLink_iff {x : ℍ[ℝ]} :
    x ∈ splitArcLink.complement ↔ ‖x‖ = 1 ∧ ¬ (x.re ^ 2 = 9 / 25 ∧ x.imK = 0) ∧
      ¬ (x.imJ = 0 ∧ x.imK = 0 ∧ |x.re| ≤ 3 / 5 ∧ 0 ≤ x.imI) := by
  refine and_congr_right fun hx => ?_
  have hn : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx, mul_one]
  rw [← exists_eq_splitLink_iff hx, ← not_or]
  refine not_congr (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h2, h3, h0, h1, -⟩ := mem_splitArc_iff.1 ⟨s, hs, rfl⟩
    exact ⟨h2, h3, h0, h1⟩
  · rintro ⟨h2, h3, h0, h1⟩
    obtain ⟨s, hs, e⟩ := (mem_splitArc_iff (p := !₂[x.re, x.imI, x.imJ, x.imK])).2
      ⟨h2, h3, h0, h1, by simp [h2, h3] at hn ⊢; linarith⟩
    refine ⟨s, hs, ?_⟩
    show x = toQuaternion (splitArc s)
    rw [← e]
    rfl

/-- An example: `(x₀ + x₃ i)² - 9/25` is a defining function of the split link. -/
theorem isDefiningFunction_splitFn : IsDefiningFunction splitArcLink splitFn := by
  let w : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x.re, x.imK⟩
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun c x => by apply Complex.ext <;> simp }
  have hw : ∀ x, w x = ⟨x.re, x.imK⟩ := fun x => rfl
  have hd : ∀ x, HasFDerivAt splitFn ((2 * w x) • w) x := fun x => by
    show HasFDerivAt (fun y => w y ^ 2 - 9 / 25) _ x
    refine (((w.hasFDerivAt (x := x)).pow 2).sub_const (9 / 25)).congr_fderiv ?_
    ext v
    simp
  refine ⟨SmoothOn.of_contDiff ((w.contDiff.pow 2).sub contDiff_const) subset_rfl, fun x hx => ?_,
    fun i t => ⟨0, 1, ?_⟩⟩
  · rw [exists_eq_splitLink_iff hx]
    show w x ^ 2 - 9 / 25 = 0 ↔ _
    rw [hw, sub_eq_zero, Complex.ext_iff]
    simp [sq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases mul_eq_zero.1 (show x.re * x.imK = 0 by linarith) with h | h
      · rw [h] at h1
        nlinarith [mul_self_nonneg x.imK]
      · rw [h] at h1
        exact ⟨by linarith, h⟩
    · rintro ⟨h1, h2⟩
      rw [h2]
      simp [h1]
  · set x := toQuaternion (splitArcLink.link i t)
    rw [frameDeriv_eq_of_hasFDerivAt 0 (hd x), frameDeriv_eq_of_hasFDerivAt 1 (hd x)]
    have hre : x.re = splitHeight i := rfl
    have hI : x.imI = 4 / 5 * Real.cos t := rfl
    have hJ : x.imJ = 4 / 5 * Real.sin t := rfl
    have hK : x.imK = 0 := rfl
    simp only [smul_apply, smul_eq_mul, hw, Quaternion.re_mul,
      Quaternion.imK_mul, re_imUnit, imUnit_coords, hre, hI, hJ, hK]
    simp
    nlinarith [splitHeight_sq i, Real.sin_sq_add_cos_sq t]

end SingularInstanton
