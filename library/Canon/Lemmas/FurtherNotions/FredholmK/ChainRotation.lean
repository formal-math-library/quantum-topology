import Canon.Lemmas.FurtherNotions.FredholmK.Cut
import Canon.Lemmas.FurtherNotions.FredholmK.Rotation

/-!
# The second gradation of a chain

A function of the Fredholm family of a chain of two gradations has a second gradation that differs
from the first one at the first site alone.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.arcFamily`: the family.

## Main results

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.rotated_arcFamily`: its second gradation.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

/-- The angle of a sine in units of a right angle. -/
def arc (t : ℝ) : ℝ := 2 / Real.pi * Real.arcsin t

lemma continuous_arc : Continuous arc := by
  unfold arc
  fun_prop

lemma arc_neg (t : ℝ) : arc (-t) = -arc t := by simp [arc]

lemma arc_one : arc 1 = 1 := by
  rw [arc, Real.arcsin_one]
  field_simp

lemma cos_pi_mul_arc {t : ℝ} (ht : t ^ 2 ≤ 1) : Real.cos (Real.pi * arc t) = 1 - 2 * t ^ 2 := by
  have h := abs_le.1 (sq_le_one_iff_abs_le_one t |>.1 ht)
  have e : Real.pi * arc t = 2 * Real.arcsin t := by
    rw [arc]
    field_simp
  rw [e, Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin h.1 h.2]
  ring

lemma sin_pi_mul_arc {t : ℝ} (ht : t ^ 2 ≤ 1) :
    Real.sin (Real.pi * arc t) = 2 * (t * √(1 - t ^ 2)) := by
  have h := abs_le.1 (sq_le_one_iff_abs_le_one t |>.1 ht)
  have e : Real.pi * arc t = 2 * Real.arcsin t := by
    rw [arc]
    field_simp
  rw [e, Real.sin_two_mul, Real.sin_arcsin h.1 h.2, Real.cos_arcsin]
  ring

/-- Functions of an operator whose square differs from one by the square of a positive operator. -/
lemma cfc_arc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : 0 ≤ B) (h : A * A = 1 - B * B) :
    cfc (fun t => Real.cos (Real.pi * arc t)) A = (2 : ℝ) • (B * B) - 1 ∧
      cfc (fun t => Real.sin (Real.pi * arc t)) A = (2 : ℝ) • (A * B) := by
  have hB' : IsSelfAdjoint B := .of_nonneg hB
  have h₁ : cfc (fun t : ℝ => t ^ 2) A = 1 - B * B := by rw [cfc_pow_id A 2, pow_two, h]
  have h₂ : 0 ≤ B * B := by simpa [hB'.star_eq] using star_mul_self_nonneg B
  have hs := (cfc_le_one_iff (fun t : ℝ => t ^ 2) A (by fun_prop)).1 (h₁ ▸ sub_le_self _ h₂)
  have h₃ : cfc (fun t : ℝ => √(1 - t ^ 2)) A = B := by
    have e : cfc (fun t : ℝ => 1 - t ^ 2) A = cfc (fun t : ℝ => t ^ 2) B := by
      rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_const_one ℝ A, h₁, cfc_pow_id B 2, pow_two,
        sub_sub_cancel]
    rw [cfc_comp' Real.sqrt _ A (by fun_prop) (by fun_prop), e, ← cfc_comp' _ _ B (by fun_prop)
      (by fun_prop)]
    conv_rhs => rw [← cfc_id' ℝ B]
    exact cfc_congr fun t ht => Real.sqrt_sq (spectrum_nonneg_of_nonneg hB ht)
  constructor
  · rw [cfc_congr fun t ht => cos_pi_mul_arc (hs t ht), cfc_sub _ _ _ (by fun_prop) (by fun_prop),
      cfc_const_one ℝ A, cfc_const_mul _ _ _ (by fun_prop), h₁]
    module
  · rw [cfc_congr fun t ht => sin_pi_mul_arc (hs t ht), cfc_const_mul _ _ _ (by fun_prop),
      cfc_mul _ _ _ (by fun_prop) (by fun_prop), cfc_id' ℝ A, h₃]

/-- A positive operator at one site is positive. -/
lemma nonneg_single_comp_eval {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {c : E →L[ℂ] E} (hc : 0 ≤ c) (i : ι) :
    0 ≤ (Copies.single i).comp (c.comp (Copies.eval i)) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hc ⊢
  have h₁ (f g : Copies ι E) : ⟪(Copies.single i).comp (c.comp (Copies.eval i)) f, g⟫_ℂ =
      ⟪c (f i), g i⟫_ℂ := lp.inner_single_left i _ _
  have h₂ (f g : Copies ι E) : ⟪f, (Copies.single i).comp (c.comp (Copies.eval i)) g⟫_ℂ =
      ⟪f i, c (g i)⟫_ℂ := lp.inner_single_right i _ _
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨fun f g => (h₁ f g).trans
    ((hc.isSymmetric _ _).trans (h₂ f g).symm), fun f => ?_⟩
  rw [h₁]
  exact hc.inner_nonneg_left _

variable {τ : EquivariantTwist}

/-- The gradation of a chain at the first site. -/
lemma TwistedHilbertBundle.chainGrading_single (H : TwistedHilbertBundle τ) (x : τ.space)
    (v : H.fiber) : H.chainGrading x (Copies.single (0, false) v) =
      Copies.single (0, false) (H.grading x v) := by
  ext i
  rcases i with ⟨_ | n, _ | _⟩ <;> simp [chainGrading_apply, Copies.single_apply]

namespace TwistedHilbertBundle.SecondGradation

variable {H : TwistedHilbertBundle τ} (η : H.SecondGradation)
  (h : ∀ x, IsCompactOperator (η.neg x))

/-- A function of the Fredholm family of the chain of two gradations. -/
def arcFamily : H.chain.OddFredholm :=
  (η.hopping h).operator.map arc continuous_arc arc_neg arc_one

/-- The sine times the negative part of the cosine. -/
lemma sin_mul_neg (x : τ.space) : η.sin x * η.neg x =
    -(H.grading x * (η.neg x * η.neg x)) - η.neg x * η.toFun x := by
  have h₁ := (η.commute_neg_grading x).eq
  have h₂ : η.cos x * η.neg x = -(η.neg x * η.neg x) := by
    rw [← η.pos_sub_neg, sub_mul, η.pos_mul_neg, zero_sub]
  rw [sin, sub_mul, mul_assoc, ← h₁, ← mul_assoc, h₂, (η.commute_neg_self x).eq, neg_mul, mul_assoc,
    h₁, ← mul_assoc, h₁, mul_assoc]

/-- **The second gradation of the family differs from the first one at the first site alone.** -/
theorem rotated_arcFamily (x : τ.space) (f : Copies Site H.fiber) : (η.arcFamily h).rotated x f =
    (H.chainGrading x f + (2 : ℝ) • Copies.single (0, false) (η.neg x (η.toFun x (f (0, false)))) :
      Copies Site H.fiber) := by
  set A := (η.hopping h).chainOperator x with hA
  set B : Copies Site H.fiber →L[ℂ] Copies Site H.fiber :=
    (Copies.single (0, false)).comp ((η.neg x).comp (Copies.eval (0, false))) with hB
  have hv (v : H.fiber) : (Copies.single (0, false) v : Copies Site H.fiber) (0, false) = v := by
    simp [Copies.single_apply]
  have hBf (f : Copies Site H.fiber) :
      B f = Copies.single (0, false) (η.neg x (f (0, false))) := rfl
  have hsq : A * A = 1 - B * B := by
    have h₁ := (η.hopping h).chainOperator_sq x
    have h₂ : B * B = (Copies.single (0, false)).comp (((η.hopping h).inter x).comp
        (((η.hopping h).inter x).comp (Copies.eval (0, false)))) := by
      ext1 f
      have h₃ := DFunLike.congr_fun (grading_mul_mul (η.commute_neg_grading x) (η.neg x))
        (f (0, false))
      refine Eq.trans ?_ (congrArg (Copies.single (0, false)) h₃.symm)
      show Copies.single (0, false) (η.neg x
        ((Copies.single (0, false) (η.neg x (f (0, false))) : Copies Site H.fiber) (0, false))) = _
      rw [hv]
      rfl
    rw [h₂, sub_eq_add_neg, ← h₁]
    abel
  have hA' : IsSelfAdjoint A := (η.hopping h).operator.isSelfAdjoint x
  obtain ⟨hc, hs⟩ := cfc_arc hA'
    (nonneg_single_comp_eval (cfc_nonneg fun t _ => le_max_right _ _) _) hsq
  rw [← (η.arcFamily h).turned_id]
  show (-(H.chainGrading x (cfc (fun t => Real.cos (Real.pi * t)) (cfc arc A) f) +
      cfc (fun t => Real.sin (Real.pi * t)) (cfc arc A) f) : Copies Site H.fiber) =
    H.chainGrading x f + (2 : ℝ) • Copies.single (0, false) (η.neg x (η.toFun x (f (0, false))))
  have hcont := continuous_arc
  rw [← cfc_comp' _ _ _ (by fun_prop) (by fun_prop), ← cfc_comp' _ _ _ (by fun_prop) (by fun_prop),
    hc, hs]
  set w := η.neg x (f (0, false))
  have h₁ := H.chainGrading_single x (η.neg x w)
  have h₂ : A (Copies.single (0, false) w) = Copies.single (0, false) (η.sin x w) := by
    have h₀ : H.grading x (η.pos x w) = 0 := by
      have := DFunLike.congr_fun (η.pos_mul_neg x) (f (0, false))
      exact (congrArg _ this).trans (map_zero _)
    ext i
    rcases i with ⟨_ | n, _ | _⟩ <;>
    simp [hA, Hopping.chainOperator_apply, Copies.single_apply, Site.mate, Site.link]
    exacts [rfl, h₀]
  have h₃ : η.sin x w = -H.grading x (η.neg x w) - η.neg x (η.toFun x (f (0, false))) :=
    DFunLike.congr_fun (η.sin_mul_neg x) (f (0, false))
  have h₄ : B (B f) = Copies.single (0, false) (η.neg x w) := by
    rw [hBf, hBf, hv]
  have h₅ : (((2 : ℝ) • (B * B) - 1) f : Copies Site H.fiber) =
    (2 : ℝ) • Copies.single (0, false) (η.neg x w) - f := by rw [← h₄]; rfl
  have h₆ : (((2 : ℝ) • (A * B)) f : Copies Site H.fiber) =
    (2 : ℝ) • Copies.single (0, false) (η.sin x w) := by rw [← h₂]; rfl
  rw [h₅, h₆, map_sub, ContinuousLinearMap.map_smul_of_tower, h₁, h₃, map_sub, map_neg]
  module

/-- At the first site the second gradation of the family is the cut one. -/
lemma rotated_arcFamily_single (x : τ.space) (v : H.fiber) :
    (η.arcFamily h).rotated x (Copies.single (0, false) v : Copies Site H.fiber) =
      (Copies.single (0, false) (η.cut.toFun x v) : Copies Site H.fiber) := by
  refine (η.rotated_arcFamily h x _).trans ?_
  have e : (Copies.single (0, false) v : Copies Site H.fiber) (0, false) = v := by
    simp [Copies.single_apply]
  rw [e, chainGrading_single, cut_apply, map_add, ContinuousLinearMap.map_smul_of_tower]

/-- Away from the first site the second gradation of the family is the first one. -/
lemma rotated_arcFamily_of_eq_zero {x : τ.space} {f : Copies Site H.fiber} (hf : f (0, false) = 0) :
    (η.arcFamily h).rotated x f = H.chainGrading x f := by
  refine (η.rotated_arcFamily h x f).trans ?_
  rw [hf, map_zero, map_zero, map_zero, smul_zero, add_zero]

end TwistedHilbertBundle.SecondGradation

end FurtherNotions

end
