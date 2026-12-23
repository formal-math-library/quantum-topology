/-
Two paths with common ends make a closed curve.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Closed curves made of two paths

The upper and the lower half of the circle are two paths from `1` to `-1`.

## Main results

* `InstantonKnot.exists_circleMap`: two paths with common ends make a closed curve.
* `InstantonKnot.injective_of_halves`: a criterion for simple closed curves.
-/

open Set Topology Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Every point of the circle lies on the upper or on the lower half. -/
theorem exists_eq_exp_pi_mul (z : Circle) :
    ∃ s : unitInterval, z = Circle.exp (Real.pi * s) ∨ z = Circle.exp (-(Real.pi * s)) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, t ∈ Ioc (-Real.pi) Real.pi ∧ Circle.exp t = z :=
    ⟨Complex.arg z, Complex.arg_mem_Ioc _, Circle.exp_arg z⟩
  have hπ := Real.pi_pos
  refine ⟨⟨|t| / Real.pi, by positivity, (div_le_one hπ).2 (abs_le.2 ⟨ht.1.le, ht.2⟩)⟩, ?_⟩
  have h : Real.pi * (|t| / Real.pi) = |t| := by field_simp
  simp only [h]
  rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- **Two families of paths with common ends make a family of closed curves.** -/
theorem exists_circleMap {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    (F₁ F₂ : C(Z × unitInterval, X)) (h0 : ∀ y, F₁ (y, 0) = F₂ (y, 0))
    (h1 : ∀ y, F₁ (y, 1) = F₂ (y, 1)) : ∃ F : C(Z × Circle, X), ∀ y (s : unitInterval),
      F (y, Circle.exp (Real.pi * s)) = F₁ (y, s) ∧
        F (y, Circle.exp (-(Real.pi * s))) = F₂ (y, s) := by
  have hπ := Real.pi_pos
  let a : Circle → unitInterval := fun z => ⟨Real.arccos (z : ℂ).re / Real.pi,
    div_nonneg (Real.arccos_nonneg _) hπ.le, (div_le_one hπ).2 (Real.arccos_le_pi _)⟩
  have ha : Continuous a := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_arccos.comp
      (Complex.continuous_re.comp continuous_subtype_val)).div_const _
  have ha1 (s : unitInterval) (t : ℝ) (ht : |t| = Real.pi * s) : a (Circle.exp t) = s := by
    refine Subtype.ext ?_
    show Real.arccos (Circle.exp t : ℂ).re / Real.pi = s
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ht,
      Real.arccos_cos (mul_nonneg hπ.le s.2.1) (mul_le_of_le_one_right hπ.le s.2.2)]
    field_simp
  have hend (z : Circle) (hz : 0 = (z : ℂ).im) (y : Z) : F₁ (y, a z) = F₂ (y, a z) := by
    have h2 := z.normSq_coe
    rw [Complex.normSq_apply, ← hz, mul_zero, add_zero, mul_self_eq_one_iff] at h2
    rcases h2 with h2 | h2
    · have : a z = 0 := Subtype.ext (by simp [a, h2])
      rw [this, h0]
    · have : a z = 1 := Subtype.ext (by simp [a, h2, hπ.ne'])
      rw [this, h1]
  refine ⟨⟨fun x => if 0 ≤ (x.2 : ℂ).im then F₁ (x.1, a x.2) else F₂ (x.1, a x.2),
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_const (by fun_prop)
      fun x hx => hend _ hx _⟩, fun y s => ⟨?_, ?_⟩⟩
  · have h2 : 0 ≤ (Circle.exp (Real.pi * s) : ℂ).im := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le s.2.1)
        (mul_le_of_le_one_right hπ.le s.2.2)
    refine (if_pos h2).trans ?_
    rw [ha1 s _ (abs_of_nonneg (mul_nonneg hπ.le s.2.1))]
  · have h2 : (Circle.exp (-(Real.pi * s)) : ℂ).im ≤ 0 := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le s.2.1)
        (mul_le_of_le_one_right hπ.le s.2.2)
    have h3 : a (Circle.exp (-(Real.pi * s))) = s :=
      ha1 s _ (by rw [abs_neg, abs_of_nonneg (mul_nonneg hπ.le s.2.1)])
    show (if 0 ≤ (Circle.exp (-(Real.pi * s)) : ℂ).im then _ else _) = _
    split_ifs with h
    · rw [hend _ (le_antisymm h h2), h3]
    · rw [h3]

/-- A closed curve is simple if its halves are simple and meet in the ends only. -/
theorem injective_of_halves {X : Type*} {F : Circle → X} {f₁ f₂ : unitInterval → X}
    (h₁ : ∀ s : unitInterval, F (Circle.exp (Real.pi * s)) = f₁ s)
    (h₂ : ∀ s : unitInterval, F (Circle.exp (-(Real.pi * s))) = f₂ s) (i₁ : Injective f₁)
    (i₂ : Injective f₂) (h : ∀ s t, f₁ s = f₂ t → s = t ∧ (s = 0 ∨ s = 1)) : Injective F := by
  have key (s t : unitInterval) (hst : f₁ s = f₂ t) :
      Circle.exp (Real.pi * s) = Circle.exp (-(Real.pi * t)) := by
    obtain ⟨rfl, rfl | rfl⟩ := h s t hst
    · simp
    · exact Circle.exp_eq_exp.2 ⟨1, by simp; ring⟩
  intro z w hzw
  obtain ⟨s, rfl | rfl⟩ := exists_eq_exp_pi_mul z <;>
    obtain ⟨t, rfl | rfl⟩ := exists_eq_exp_pi_mul w
  · rw [h₁, h₁] at hzw
    rw [i₁ hzw]
  · rw [h₁, h₂] at hzw
    exact key s t hzw
  · rw [h₁, h₂] at hzw
    exact (key t s hzw.symm).symm
  · rw [h₂, h₂] at hzw
    rw [i₂ hzw]

end FurtherProofs.InstantonKnot
