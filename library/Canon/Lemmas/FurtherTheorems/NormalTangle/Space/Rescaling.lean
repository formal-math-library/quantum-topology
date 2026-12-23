/-
The class of a rescaled framed tangle.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Box

/-!
# The class of a rescaled framed tangle

A framed tangle that is pressed into a smaller box keeps its class, although its normal vectors are
those of the new curve.

## Main results

* `FurtherTheorems.FramedCurves.HasClass.rescale`
-/

open Set HigherFusion.Ribbon
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {a b : List Bool} {M : FramedCurves 1 a b} {g : TangleB.FramedHom a b} {α γ : ℝ}

/-- The coordinates of a rescaled vector. -/
theorem boxScale_apply (x : Space) : boxScale α γ x = !₂[α * x 0, x 1, γ * x 2] := rfl

/-- Rescaling depends continuously on the factors. -/
theorem continuous_boxScale : Continuous fun q : (ℝ × ℝ) × Space => boxScale q.1.1 q.1.2 q.2 := by
  simp only [boxScale_apply]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- A rescaled vector is not orthogonal to the vector. -/
theorem inner_boxScale_pos (hα : 0 < α) (hγ : 0 < γ) {x : Space} (hx : x ≠ 0) :
    0 < ⟪x, boxScale α γ x⟫ := by
  have h : ⟪x, boxScale α γ x⟫ = α * x 0 ^ 2 + x 1 ^ 2 + γ * x 2 ^ 2 := by
    rw [boxScale_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp
    ring
  rw [h]
  by_contra h0
  have h1 := mul_nonneg hα.le (sq_nonneg (x 0))
  have h2 := mul_nonneg hγ.le (sq_nonneg (x 2))
  have h3 := sq_nonneg (x 1)
  have h4 : α * x 0 ^ 2 = 0 := by linarith
  have h5 : x 1 ^ 2 = 0 := by linarith
  have h6 : γ * x 2 ^ 2 = 0 := by linarith
  refine hx (PiLp.ext fun i => ?_)
  fin_cases i
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h4).resolve_left hα.ne')
  · exact pow_eq_zero_iff two_ne_zero |>.1 h5
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_left hγ.ne')

/-- The vector at the ends is not changed. -/
theorem boxScale_endVector : boxScale α γ endVector = endVector := by
  refine toBox.injective ?_
  rw [toBox_boxScale, toBox_endVector]
  simp

/-- Rescaled normal vectors are normal vectors. -/
theorem isFramingField_boxScale {T : Set (EuclideanSpace ℝ (Fin (1 + 2)) × ℝ)}
    {f : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ → Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2))}
    (h : IsFamily a b T f) {α γ : ℝ → ℝ} (hα : Continuous α) (hγ : Continuous γ)
    (hα0 : ∀ u, 0 < α u) (hγ0 : ∀ u, 0 < γ u) : IsFramingField (boxPart T) 1 (boxTangent f) fun y =>
      boxScale (α y.2) (γ y.2) (boxFraming f y) := by
  have hν := isFramingField_box h
  refine ⟨?_, fun y hy _ t e => ?_, fun y hy hh => ?_⟩
  · have h1 : Continuous fun y : Space × ℝ => (α y.2, γ y.2) :=
      (hα.comp continuous_snd).prodMk (hγ.comp continuous_snd)
    have h2 := continuous_boxScale.comp_continuousOn (h1.continuousOn.prodMk hν.continuousOn)
    exact h2
  · have h1 : boxFraming f y ≠ 0 := fun h0 => hν.normal y hy ‹_› 0 (by rw [h0, zero_smul])
    have h2 := inner_boxScale_pos (hα0 y.2) (hγ0 y.2) h1
    rw [e, boxFraming, boxTangent, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, inner_left_cross, mul_zero, mul_zero, mul_zero] at h2
    exact h2.false
  · rw [hν.at_faces y hy hh, boxScale_endVector]

/-- The class for normal vectors that are rescaled. -/
theorem HasClass.reframe (hM : M.HasClass g) (hα : 0 < α) (hγ : 0 < γ) :
    IsCurveClass (slice (boxPart M.still) 0) 1 1
      (fun x => boxTangent (fun y => M.frameAt y.1) (x, 0))
      (fun x => boxScale α γ (boxFraming (fun y => M.frameAt y.1) (x, 0))) g := by
  set s := Real.smoothTransition
  have hs : Continuous s := Real.smoothTransition.continuous
  have hpos : ∀ {r : ℝ} (u : ℝ), 0 < r → 0 < 1 - s u + s u * r := fun {r} u hr => by
    have h1 : s u ≤ 1 := Real.smoothTransition.le_one u
    rcases (show 0 ≤ s u from Real.smoothTransition.nonneg u).eq_or_lt with h | h
    · rw [← h]
      norm_num
    · have := mul_pos h hr
      linarith
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  have h := M.isFamily_still
  have hμ := isFramingField_boxScale h (α := fun u => 1 - s u + s u * α)
    (γ := fun u => 1 - s u + s u * γ) (by fun_prop) (by fun_prop) (fun u => hpos u hα)
    fun u => hpos u hγ
  refine (IsCurveClass.of_family (isBoxFamily_box h) (isFibreField_box h) hμ (f := g)
    (IsCurveClass.congr hM rfl (fun _ _ _ => rfl) fun x _ _ => ?_)).congr rfl (fun _ _ _ => rfl)
    fun x _ _ => ?_
  · simp only [e0, sub_zero, zero_mul, add_zero, boxScale_one_one]
  · simp only [e1, sub_self, one_mul, zero_add]
    rfl

/-- A tangent field multiplied by a number. -/
theorem IsTangentField.smul {S : Set Space} {v : Space → Space} (hv : IsTangentField S v) {c : ℝ}
    (hc : c ≠ 0) : IsTangentField S fun x => c • v x :=
  ⟨hv.1.const_smul c, fun x hx => by
    obtain ⟨h0, k, F, hk, hF, h⟩ := hv.2 x hx
    exact ⟨smul_ne_zero hc h0, k, F, hk, hF, by rw [map_smul, h, smul_zero]⟩⟩

/-- The vector product of rescaled vectors. -/
theorem cross_boxScale (hα : α ≠ 0) (hγ : γ ≠ 0) (x y : Space) :
    cross (boxScale α⁻¹ γ⁻¹ x) (boxScale α⁻¹ γ⁻¹ y) = (α * γ)⁻¹ • boxScale α γ (cross x y) := by
  simp only [boxScale_apply]
  ext i
  fin_cases i <;> simp [cross, cross_apply] <;> field_simp

/-- The vector product is linear. -/
theorem cross_smul (r : ℝ) (x y : Space) : cross x (r • y) = r • cross x y := by
  ext i
  fin_cases i <;> simp [cross, cross_apply]

/-- **Rescaling a framed tangle.**  The curves `C` in a box of width `α` and height `γ` have the
class of `M` if they are `M` pressed into this box, and their normal vectors `A` and `B` are those
of `M` pulled back to it, up to a positive factor of the second. -/
theorem HasClass.rescale (hM : M.HasClass g) (hα : 0 < α) (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ)
    {C : Set Space} {A B : Space → Space}
    (hC : ∀ x, HigherFusion.Ribbon.height x ∈ Icc 0 γ →
      (x ∈ C ↔ toCube (boxScale α⁻¹ γ⁻¹ x) ∈ M.carrier))
    (hA : ∀ x ∈ C, HigherFusion.Ribbon.height x ∈ Icc 0 γ →
      A x = boxScale α⁻¹ γ⁻¹ (boxVec (M.frameAt (toCube (boxScale α⁻¹ γ⁻¹ x)) 0)) ∧
      B x = κ • boxScale α⁻¹ γ⁻¹ (boxVec (M.frameAt (toCube (boxScale α⁻¹ γ⁻¹ x)) 1))) :
    IsCurveClass C α γ (fun x => (-2 : ℝ) • cross (A x) (B x)) (fun x => (2 : ℝ) • A x) g := by
  have hv := (isBoxFamily_box M.isFamily_still).toIsCurveFamily.isTangentField_slice
    (isFibreField_box M.isFamily_still) 0
  have hc : 0 < κ * (α * γ)⁻¹ := by positivity
  have h1 := ((hM.reframe (inv_pos.2 (pow_pos hα 2)) (inv_pos.2 (pow_pos hγ 2))).congr_mod hv rfl
    (v' := fun x => (κ * (α * γ)⁻¹) • boxTangent (fun y => M.frameAt y.1) (x, 0))
    (fun x _ _ => ⟨_, hc, rfl⟩) fun x _ _ => ⟨0, by rw [zero_smul, add_zero]⟩).rescale
      (IsTangentField.smul hv hc.ne') hα hγ
  rw [mul_one, mul_one] at h1
  have hm : ∀ x, HigherFusion.Ribbon.height x ∈ Icc 0 γ →
      (boxScale α⁻¹ γ⁻¹ x ∈ slice (boxPart M.still) 0 ↔ x ∈ C) := fun x hx => by
    refine Iff.trans (and_iff_left ?_) (hC x hx).symm
    have e : HigherFusion.Ribbon.height (boxScale α⁻¹ γ⁻¹ x) =
      γ⁻¹ * HigherFusion.Ribbon.height x := rfl
    have h2 := mul_nonneg (inv_pos.2 hγ).le hx.1
    have h3 := (inv_mul_le_one₀ hγ).2 hx.2
    change HigherFusion.Ribbon.height (boxScale α⁻¹ γ⁻¹ x) ∈ Ioo (-1 : ℝ) 2
    rw [e]
    constructor <;> linarith
  refine h1.congr (Set.ext fun x => and_congr_left (hm x)) (fun x hx hh => ?_) fun x hx hh => ?_
  · obtain ⟨h2, h3⟩ := hA x ((hm x hh).1 hx) hh
    rw [h2, h3, cross_smul, cross_boxScale hα.ne' hγ.ne', boxTangent]
    simp only [map_smul, smul_smul]
    congr 1
    ring
  · obtain ⟨h2, -⟩ := hA x ((hm x hh).1 hx) hh
    rw [h2, boxFraming, map_smul, map_smul, boxScale_boxScale,
      show α * (α ^ 2)⁻¹ = α⁻¹ by field_simp, show γ * (γ ^ 2)⁻¹ = γ⁻¹ by field_simp]
    rfl

end FurtherTheorems.FramedCurves
