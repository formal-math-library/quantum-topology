/-
The standard framed link with given numbers of strands and meridians.
-/
import Canon.Knot.Framed
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.PageCoordinates
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The standard model of an end link

In page coordinates: `k₁` strands at radius `1/√3` whose phases lie within `1/(8000 (k₂ + 1))` of
`0`, framed by the direction of the phase, and `k₂` meridians, circles of radius `19/20` in
pages at equally spaced angles, framed by the rotation of the first coordinate of `ℂ²`.

## Main definitions

* `Lasagna.EndLinkModel.torusMap`: the torus of page coordinates of constant radius.
* `Lasagna.EndLinkModel.standardFramed`: the standard framed link.
-/

open scoped Manifold ContDiff Real
open Knot

noncomputable section

namespace Lasagna.EndLinkModel

/-- The torus of radius `s` in page coordinates, by the angle and the phase. -/
def torusMap (s : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pagePoint p.1 ⟨s * Real.cos p.2, s * Real.sin p.2⟩

/-- The radius of a point of the torus. -/
theorem norm_torusMap_lt {s : ℝ} (hs : |s| < 1) (α : ℝ) :
    ‖(⟨s * Real.cos α, s * Real.sin α⟩ : ℂ)‖ < 1 := by
  have h : ‖(⟨s * Real.cos α, s * Real.sin α⟩ : ℂ)‖ ^ 2 = s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination s ^ 2 * Real.sin_sq_add_cos_sq α
  rw [← abs_norm, ← sq_lt_one_iff_abs_lt_one, h, sq_lt_one_iff_abs_lt_one]
  exact hs

/-- The torus is smooth. -/
theorem contDiff_torusMap {s : ℝ} (hs : |s| < 1) : ContDiff ℝ ∞ (torusMap s) := by
  refine contDiff_pagePoint contDiff_fst ?_ fun p => norm_torusMap_lt hs _
  have h : (fun p : ℝ × ℝ => (⟨s * Real.cos p.2, s * Real.sin p.2⟩ : ℂ)) =
      fun p => Complex.equivRealProdCLM.symm (s * Real.cos p.2, s * Real.sin p.2) := rfl
  rw [h]
  fun_prop

/-- The torus has period `2π` in both variables. -/
theorem torusMap_add_int_mul (s : ℝ) (p : ℝ × ℝ) (k l : ℤ) :
    torusMap s (p.1 + k * (2 * π), p.2 + l * (2 * π)) = torusMap s p := by
  simp only [torusMap, pagePoint_add_int_mul, Real.cos_periodic.int_mul l p.2,
    Real.sin_periodic.int_mul l p.2]

/-- The torus is immersed. -/
theorem fderiv_torusMap_injective {s : ℝ} (hs : |s| < 1) (h0 : s ≠ 0) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (torusMap s) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hne
  have h1 : HasDerivAt (fun r : ℝ => p.1 + r * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have h2 : HasDerivAt (fun r : ℝ => p.2 + r * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
  have hz := ((contDiff_torusMap hs).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (h1.prodMk h2) (by simp)
  rw [hv] at hz
  refine deriv_pagePoint_ne_zero h1 (h2.cos.const_mul s) (h2.sin.const_mul s)
    (fun r => norm_torusMap_lt hs _) ?_ hz.deriv
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h => hne (Prod.ext hv1 h)
    right
    by_cases hc : Real.cos p.2 = 0
    · refine Or.inl ?_
      have hsin : Real.sin p.2 ≠ 0 := fun h => by
        simpa [hc, h] using Real.sin_sq_add_cos_sq p.2
      simp [h0, hv2, hsin]
    · exact Or.inr (by simp [h0, hv2, hc])
  · exact Or.inl hv1

/-- The torus is injective up to periods. -/
theorem torusMap_eq_iff {s s' : ℝ} (hs : 0 < s) (hs1 : s < 1) (hs' : 0 < s') (hs1' : s' < 1)
    {p q : ℝ × ℝ} : torusMap s p = torusMap s' q ↔
      s = s' ∧ (∃ k : ℤ, p.1 - q.1 = k * (2 * π)) ∧ ∃ l : ℤ, p.2 - q.2 = l * (2 * π) := by
  constructor
  swap
  · rintro ⟨rfl, ⟨k, hk⟩, l, hl⟩
    conv_lhs => rw [show p = (q.1 + k * (2 * π), q.2 + l * (2 * π)) from
      Prod.ext (by linarith) (by linarith)]
    exact torusMap_add_int_mul _ _ _ _
  intro h
  obtain ⟨⟨k, hk⟩, hw⟩ := (pagePoint_eq_iff (norm_torusMap_lt (abs_lt.2 ⟨by linarith, hs1⟩) _)
    (norm_torusMap_lt (abs_lt.2 ⟨by linarith, hs1'⟩) _)).1 h
  rw [Complex.ext_iff] at hw
  obtain ⟨e1, e2⟩ := hw
  have hss : s = s' := by
    refine (sq_eq_sq₀ hs.le hs'.le).1 ?_
    linear_combination (s * Real.cos p.2 + s' * Real.cos q.2) * e1 +
      (s * Real.sin p.2 + s' * Real.sin q.2) * e2 - s ^ 2 * Real.sin_sq_add_cos_sq p.2 +
      s' ^ 2 * Real.sin_sq_add_cos_sq q.2
  subst hss
  obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hs.ne' e1) (mul_left_cancel₀ hs.ne' e2))
  exact ⟨rfl, ⟨k, by linarith⟩, l, by linarith⟩

/-- A sign. -/
def signOf (b : Bool) : ℝ := if b then 1 else -1

/-- A sign is `1` or `-1`. -/
theorem signOf_eq (b : Bool) : signOf b = 1 ∨ signOf b = -1 := by cases b <;> simp [signOf]

/-- The radius of the component: `1/√3` for strands and `19/20` for meridians. -/
def componentRadius {k₁ k₂ : ℕ} : Fin k₁ ⊕ Fin k₂ → ℝ :=
  Sum.elim (fun _ => (√3)⁻¹) fun _ => 19 / 20

/-- The phase of the strand `a`, in a short interval about `0`. -/
def strandPhase (k₂ : ℕ) {k₁ : ℕ} (a : Fin k₁) : ℝ :=
  ((a : ℕ) + 1 : ℝ) / ((k₁ : ℝ) + 1) / (8000 * ((k₂ : ℝ) + 1))

/-- The angle of the page of the meridian `b`. -/
def meridianCentre {k₂ : ℕ} (b : Fin k₂) : ℝ := ((b : ℕ) + 1 : ℝ) * (2 * π) / ((k₂ : ℝ) + 1)

/-- The angle and phase along a component. -/
def componentPath {k₁ k₂ : ℕ} (σ : Fin k₁ ⊕ Fin k₂ → Bool) :
    Fin k₁ ⊕ Fin k₂ → ℝ → ℝ × ℝ
  | .inl a, θ => (signOf (σ (.inl a)) * θ, strandPhase k₂ a)
  | .inr b, θ => (meridianCentre b, -(signOf (σ (.inr b)) * θ))

/-- The direction of the field along a component. -/
def componentDirection {k₁ k₂ : ℕ} : Fin k₁ ⊕ Fin k₂ → ℝ × ℝ :=
  Sum.elim (fun _ => (0, 1)) fun _ => (1, 2)

variable {k₁ k₂ : ℕ}

/-- The radii lie in the open unit interval. -/
theorem componentRadius_mem (j : Fin k₁ ⊕ Fin k₂) :
    0 < componentRadius j ∧ componentRadius j < 1 := by
  rcases j with a | b
  · refine ⟨inv_pos.2 (Real.sqrt_pos.2 (by norm_num)), inv_lt_one_of_one_lt₀ ?_⟩
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · constructor <;> norm_num [componentRadius]

/-- The phases of the strands lie in a short interval. -/
theorem strandPhase_mem (a : Fin k₁) :
    0 < strandPhase k₂ a ∧ strandPhase k₂ a < 1 / (8000 * ((k₂ : ℝ) + 1)) := by
  refine ⟨by unfold strandPhase; positivity, div_lt_div_of_pos_right ?_ (by positivity)⟩
  rw [div_lt_one (by positivity)]
  exact_mod_cast Nat.succ_lt_succ a.2

/-- The angles of the pages of the meridians lie in one period. -/
theorem meridianCentre_mem (b : Fin k₂) : 0 < meridianCentre b ∧ meridianCentre b < 2 * π := by
  refine ⟨by unfold meridianCentre; positivity, ?_⟩
  rw [meridianCentre, div_lt_iff₀ (by positivity), mul_comm]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ b.2) (by positivity)

/-- A multiple of `2π` less than `2π` in absolute value is zero. -/
theorem eq_zero_of_abs_lt {x : ℝ} {k : ℤ} (hx : x = k * (2 * π)) (h : |x| < 2 * π) : x = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hx]
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rw [hx, abs_mul, abs_of_pos Real.two_pi_pos] at h
    nlinarith [Real.two_pi_pos]

/-- The velocity of a component in angle and phase. -/
theorem hasDerivAt_componentPath (σ : Fin k₁ ⊕ Fin k₂ → Bool) (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) :
    HasDerivAt (componentPath σ j)
      (Sum.elim (fun a => (signOf (σ (.inl a)), (0 : ℝ)))
        (fun b => ((0 : ℝ), -signOf (σ (.inr b)))) j) θ := by
  rcases j with a | b
  · exact (((hasDerivAt_id θ).const_mul (signOf (σ (.inl a)))).congr_deriv (mul_one _)).prodMk
      (hasDerivAt_const θ (strandPhase k₂ a))
  · exact (hasDerivAt_const θ (meridianCentre b)).prodMk
      ((((hasDerivAt_id θ).const_mul (signOf (σ (.inr b)))).congr_deriv (mul_one _)).neg)

/-- The velocity of a component and the direction of its field are independent. -/
theorem smul_velocity_ne_direction (σ : Fin k₁ ⊕ Fin k₂ → Bool) (j : Fin k₁ ⊕ Fin k₂) (c : ℝ) :
    componentDirection j ≠ c • Sum.elim (fun a => (signOf (σ (.inl a)), (0 : ℝ)))
      (fun b => ((0 : ℝ), -signOf (σ (.inr b)))) j := by
  rcases j with a | b <;> simp [componentDirection, Prod.ext_iff]

/-- The curves of the standard link. -/
def standardCurve (σ : Fin k₁ ⊕ Fin k₂ → Bool) (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  torusMap (componentRadius j) (componentPath σ j θ)

/-- The fields of the standard link. -/
def standardVec (σ : Fin k₁ ⊕ Fin k₂ → Bool) (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (torusMap (componentRadius j)) (componentPath σ j θ) (componentDirection j)

/-- The curves are smooth, periodic and have the derivative of the torus. -/
theorem standardCurve_props (σ : Fin k₁ ⊕ Fin k₂ → Bool) (j : Fin k₁ ⊕ Fin k₂) :
    ContDiff ℝ ∞ (componentPath σ j) ∧
      (∀ θ, ∃ k l : ℤ, componentPath σ j (θ + 2 * π) =
        ((componentPath σ j θ).1 + k * (2 * π), (componentPath σ j θ).2 + l * (2 * π))) ∧
      ∀ θ, HasDerivAt (standardCurve σ j) (fderiv ℝ (torusMap (componentRadius j))
        (componentPath σ j θ) (Sum.elim (fun a => (signOf (σ (.inl a)), (0 : ℝ)))
          (fun b => ((0 : ℝ), -signOf (σ (.inr b)))) j)) θ := by
  have hr := componentRadius_mem j
  refine ⟨?_, fun θ => ?_, fun θ => ((contDiff_torusMap (abs_lt.2 ⟨by linarith, hr.2⟩)
    ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_componentPath σ j θ)⟩
  · rcases j with a | b
    · exact (contDiff_const.mul contDiff_id).prodMk contDiff_const
    · exact contDiff_const.prodMk (contDiff_const.mul contDiff_id).neg
  · rcases j with a | b
    · refine ⟨if σ (.inl a) then 1 else -1, 0, ?_⟩
      cases h : σ (.inl a) <;> simp [componentPath, signOf, h] <;> ring
    · refine ⟨0, if σ (.inr b) then -1 else 1, ?_⟩
      cases h : σ (.inr b) <;> simp [componentPath, signOf, h] <;> ring

/-- The standard curves are disjoint and embedded. -/
theorem standardCurve_injective (σ : Fin k₁ ⊕ Fin k₂ → Bool) (i j : Fin k₁ ⊕ Fin k₂) (s t : ℝ)
    (h : standardCurve σ i s = standardCurve σ j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨hi0, hi1⟩ := componentRadius_mem i
  obtain ⟨hj0, hj1⟩ := componentRadius_mem j
  obtain ⟨hr, ⟨k, hk⟩, l, hl⟩ := (torusMap_eq_iff hi0 hi1 hj0 hj1).1 h
  have hne : (√3 : ℝ)⁻¹ ≠ 19 / 20 := fun h => by
    have h' := congrArg (· ^ 2) h
    simp only [inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] at h'
    norm_num at h'
  rcases i with a | b <;> rcases j with a' | b' <;> simp [componentPath] at hk hl
  · have hsmall : 1 / (8000 * ((k₂ : ℝ) + 1)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by nlinarith [(Nat.cast_nonneg k₂ : (0 : ℝ) ≤ k₂)])
    have h0 := eq_zero_of_abs_lt hl (abs_lt.2
      ⟨by linarith [strandPhase_mem (k₂ := k₂) a, strandPhase_mem (k₂ := k₂) a', Real.pi_gt_three],
        by linarith [strandPhase_mem (k₂ := k₂) a, strandPhase_mem (k₂ := k₂) a',
          Real.pi_gt_three]⟩)
    obtain rfl : a = a' := by
      rw [sub_eq_zero, strandPhase, strandPhase, div_left_inj' (by positivity),
        div_left_inj' (by positivity)] at h0
      exact Fin.ext (by exact_mod_cast (add_right_cancel h0 : ((a : ℕ) : ℝ) = (a' : ℕ)))
    refine ⟨rfl, ?_⟩
    rcases signOf_eq (σ (.inl a)) with e | e <;> rw [e] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · exact absurd hr hne
  · exact absurd hr.symm hne
  · have h0 := eq_zero_of_abs_lt hk (abs_lt.2
      ⟨by linarith [meridianCentre_mem b, meridianCentre_mem b'],
        by linarith [meridianCentre_mem b, meridianCentre_mem b']⟩)
    obtain rfl : b = b' := by
      rw [sub_eq_zero, meridianCentre, meridianCentre, div_left_inj' (by positivity),
        mul_left_inj' (by positivity)] at h0
      exact Fin.ext (by exact_mod_cast (add_right_cancel h0 : ((b : ℕ) : ℝ) = (b' : ℕ)))
    refine ⟨rfl, ?_⟩
    rcases signOf_eq (σ (.inr b)) with e | e <;> rw [e] at hl
    · exact ⟨-l, by push_cast; linarith⟩
    · exact ⟨l, by linarith⟩

/-- **The standard framed link**: `k₁` strands and `k₂` meridians with directions `σ`. -/
def standardFramed (k₁ k₂ : ℕ) (σ : Fin k₁ ⊕ Fin k₂ → Bool) :
    FramedLink (EuclideanSpace ℝ (Fin 3)) (k₁ + k₂) where
  toFun i := standardCurve σ (finSumFinEquiv.symm i)
  contMDiff' i := by
    have hr := componentRadius_mem (finSumFinEquiv.symm i)
    exact ((contDiff_torusMap (abs_lt.2 ⟨by linarith, hr.2⟩)).comp
      (standardCurve_props σ _).1).contMDiff
  periodic' i θ := by
    obtain ⟨k, l, h⟩ := (standardCurve_props σ (finSumFinEquiv.symm i)).2.1 θ
    simp only [standardCurve, h, torusMap_add_int_mul]
  mfderiv_ne_zero' i θ := by
    have hr := componentRadius_mem (finSumFinEquiv.symm i)
    have hd := ((standardCurve_props σ (finSumFinEquiv.symm i)).2.2 θ).deriv
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, hd]
    intro h
    have h1 := congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => f 1) h
    simp at h1
    have h2 := fderiv_torusMap_injective (abs_lt.2 ⟨by linarith, hr.2⟩) hr.1.ne' _
      (h1.trans (map_zero _).symm)
    generalize finSumFinEquiv.symm i = j at h2
    rcases j with a | b
    · cases h3 : σ (.inl a) <;> simp [Prod.ext_iff, signOf, h3] at h2
    · cases h3 : σ (.inr b) <;> simp [Prod.ext_iff, signOf, h3] at h2
  injective' i j s t h := by
    obtain ⟨h1, h2⟩ := standardCurve_injective σ _ _ s t h
    exact ⟨finSumFinEquiv.symm.injective h1, h2⟩
  framing i := standardVec σ (finSumFinEquiv.symm i)
  contDiff_framing' i := by
    have hr := componentRadius_mem (finSumFinEquiv.symm i)
    exact (((contDiff_torusMap (abs_lt.2 ⟨by linarith, hr.2⟩)).fderiv_right
      (m := ∞) (by simp)).comp (standardCurve_props σ _).1).clm_apply contDiff_const
  periodic_framing' i θ := by
    set j := finSumFinEquiv.symm i
    obtain ⟨k, l, h⟩ := (standardCurve_props σ j).2.1 θ
    have hcomp : torusMap (componentRadius j) = fun q : ℝ × ℝ =>
        torusMap (componentRadius j) (q + ((k : ℝ) * (2 * π), (l : ℝ) * (2 * π))) :=
      funext fun q => (torusMap_add_int_mul _ q k l).symm
    show standardVec σ j (θ + 2 * π) = standardVec σ j θ
    simp only [standardVec, h]
    conv_rhs => rw [hcomp, fderiv_comp_add_right]
    rfl
  not_tangent' i θ c h := by
    set j := finSumFinEquiv.symm i
    have hr := componentRadius_mem j
    rw [((standardCurve_props σ j).2.2 θ).deriv, standardVec, ← map_smul] at h
    exact smul_velocity_ne_direction σ j c
      (fderiv_torusMap_injective (abs_lt.2 ⟨by linarith, hr.2⟩) hr.1.ne' _ h)

end Lasagna.EndLinkModel
