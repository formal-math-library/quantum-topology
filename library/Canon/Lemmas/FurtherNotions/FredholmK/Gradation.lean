import Canon.Lemmas.FurtherNotions.FredholmK.Calculus
import Canon.Lemmas.FurtherNotions.FredholmK.Chain
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The Fredholm family of two gradations

A second gradation on a twisted graded Hilbert bundle is the sum of a part that commutes with the
first gradation and a part that anticommutes with it.  If the angle between the two gradations is at
most a right angle up to compact operators, they give a chain with a Fredholm family.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.SecondGradation`: a second gradation.
* `FurtherNotions.TwistedHilbertBundle.SecondGradation.cos`: the cosine of the angle.
* `FurtherNotions.TwistedHilbertBundle.SecondGradation.hopping`: the coefficients of the chain.
-/

noncomputable section

open KTheory

namespace FurtherNotions

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle

/-- A second gradation on a twisted graded Hilbert bundle. -/
@[ext]
structure SecondGradation (H : TwistedHilbertBundle τ) where
  /-- The operators. -/
  toFun : C(τ.space, H.fiber →L[ℂ] H.fiber)
  isField : H.IsField toFun
  /-- They are involutions. -/
  mul_self : ∀ x, toFun x * toFun x = 1

namespace SecondGradation

variable {H : TwistedHilbertBundle τ} (η : H.SecondGradation)

lemma _root_.FurtherNotions.TwistedHilbertBundle.grading_mul_self (H : TwistedHilbertBundle τ)
    (x : τ.space) : H.grading x * H.grading x = 1 :=
  ContinuousLinearMap.ext (H.grading_grading x)

/-- The cosine of the angle between the two gradations. -/
def cos (x : τ.space) : H.fiber →L[ℂ] H.fiber :=
  (2⁻¹ : ℝ) • (H.grading x * η.toFun x + η.toFun x * H.grading x)

lemma continuous_cos : Continuous η.cos := by
  unfold cos
  fun_prop

lemma isSelfAdjoint_cos (x : τ.space) : IsSelfAdjoint (η.cos x) := by
  have h₁ := (H.isSelfAdjoint_grading x).star_eq
  have h₂ := (η.isField.isSelfAdjoint x).star_eq
  simp [cos, isSelfAdjoint_iff, h₁, h₂, add_comm]

lemma commute_cos_grading (x : τ.space) : Commute (η.cos x) (H.grading x) := by
  have h := H.grading_mul_self x
  simp only [commute_iff_eq, cos, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  rw [mul_assoc (η.toFun x), h, ← mul_assoc (H.grading x) (H.grading x), h, mul_assoc, add_comm,
    mul_one, one_mul]

lemma commute_cos_self (x : τ.space) : Commute (η.cos x) (η.toFun x) := by
  have h := η.mul_self x
  simp only [commute_iff_eq, cos, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  rw [mul_assoc (H.grading x), h, ← mul_assoc (η.toFun x) (η.toFun x), h, mul_assoc, add_comm,
    mul_one, one_mul]

/-- The cosine is preserved by the action. -/
lemma op_cos (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) :
    H.op e x (η.cos x v) = η.cos (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) := by
  simp only [cos, smul_apply, add_apply, mul_apply_eq_comp, map_smul, map_add, H.op_grading,
    η.isField.op_apply, smul_smul]
  rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with h | h <;> simp [h]

/-- The positive part of the cosine. -/
def pos (x : τ.space) : H.fiber →L[ℂ] H.fiber := cfc (fun t : ℝ => max t 0) (η.cos x)

/-- The negative part of the cosine. -/
def neg (x : τ.space) : H.fiber →L[ℂ] H.fiber := cfc (fun t : ℝ => max (-t) 0) (η.cos x)

lemma continuous_pos : Continuous η.pos :=
  continuous_cfc_operator η.continuous_cos η.isSelfAdjoint_cos (by fun_prop)

lemma continuous_neg : Continuous η.neg :=
  continuous_cfc_operator η.continuous_cos η.isSelfAdjoint_cos (by fun_prop)

lemma pos_sub_neg (x : τ.space) : η.pos x - η.neg x = η.cos x := by
  have h := η.isSelfAdjoint_cos x
  rw [pos, neg, ← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← cfc_id ℝ (η.cos x)]
  refine cfc_congr fun t _ => ?_
  rcases le_total t 0 with ht | ht <;> simp [ht]

lemma pos_mul_neg (x : τ.space) : η.pos x * η.neg x = 0 := by
  rw [pos, neg, ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
  refine (cfc_congr fun t _ => ?_).trans (cfc_zero ℝ (η.cos x))
  rcases le_total t 0 with ht | ht <;> simp [ht]

lemma neg_mul_pos (x : τ.space) : η.neg x * η.pos x = 0 :=
  (cfc_commute_cfc _ _ _ : Commute (η.neg x) (η.pos x)).eq.trans (η.pos_mul_neg x)

lemma op_pos (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) :
    H.op e x (η.pos x v) = η.pos (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) :=
  map_cfc_of_intertwine (η.isSelfAdjoint_cos _) (η.isSelfAdjoint_cos _) (η.op_cos e x)
    (by fun_prop) v

lemma op_neg (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) :
    H.op e x (η.neg x v) = η.neg (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) :=
  map_cfc_of_intertwine (η.isSelfAdjoint_cos _) (η.isSelfAdjoint_cos _) (η.op_cos e x)
    (by fun_prop) v

/-- The part of the second gradation that anticommutes with the first, with the opposite sign. -/
def sin (x : τ.space) : H.fiber →L[ℂ] H.fiber := η.cos x * H.grading x - η.toFun x

lemma continuous_sin : Continuous η.sin := by
  have := η.continuous_cos
  unfold sin
  fun_prop

lemma add_eq_two_smul_cos (x : τ.space) :
    H.grading x * η.toFun x + η.toFun x * H.grading x = (2 : ℝ) • η.cos x := by
  rw [cos, smul_smul]
  norm_num

lemma sin_mul_grading (x : τ.space) : η.sin x * H.grading x = -(H.grading x * η.sin x) := by
  have h := η.add_eq_two_smul_cos x
  rw [← add_eq_zero_iff_eq_neg, sin, sub_mul, mul_sub, mul_assoc, H.grading_mul_self, mul_one,
    ← mul_assoc, ← (η.commute_cos_grading x).eq, mul_assoc, H.grading_mul_self, mul_one]
  rw [two_smul] at h
  linear_combination (norm := module) -h

lemma sin_mul_self (x : τ.space) : η.sin x * η.sin x = 1 - η.cos x * η.cos x := by
  have h₁ : η.cos x * H.grading x * (η.cos x * H.grading x) = η.cos x * η.cos x := by
    rw [mul_assoc, ← mul_assoc (H.grading x), ← (η.commute_cos_grading x).eq, mul_assoc (η.cos x),
      H.grading_mul_self, mul_one]
  have h₂ : η.cos x * H.grading x * η.toFun x + η.toFun x * (η.cos x * H.grading x) =
      (2 : ℝ) • (η.cos x * η.cos x) := by
    rw [mul_assoc, ← mul_assoc (η.toFun x), ← (η.commute_cos_self x).eq, mul_assoc (η.cos x),
      ← mul_add, η.add_eq_two_smul_cos, mul_smul_comm]
  rw [sin, sub_mul, mul_sub, mul_sub, h₁, η.mul_self]
  linear_combination (norm := module) -h₂

lemma commute_pos_grading (x : τ.space) : Commute (η.pos x) (H.grading x) :=
  (η.commute_cos_grading x).cfc_real _

lemma commute_neg_grading (x : τ.space) : Commute (η.neg x) (H.grading x) :=
  (η.commute_cos_grading x).cfc_real _

lemma commute_cos_sin (x : τ.space) : Commute (η.cos x) (η.sin x) :=
  ((Commute.refl _).mul_right (η.commute_cos_grading x)).sub_right (η.commute_cos_self x)

lemma isField_sin : H.IsField ⟨η.sin, η.continuous_sin⟩ where
  isSelfAdjoint x := (((η.isSelfAdjoint_cos x).commute_iff (H.isSelfAdjoint_grading x)).1
    (η.commute_cos_grading x)).sub (η.isField.isSelfAdjoint x)
  op_apply e x v := by
    show H.op e x (η.cos x (H.grading x v) - η.toFun x v) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
        (η.cos _ (H.grading _ (H.op e x v)) - η.toFun _ (H.op e x v))
    rw [map_sub, η.op_cos, H.op_grading, η.isField.op_apply, map_smul, smul_sub]

/-- The gradation times an operator that is preserved by the action has the parity `c`. -/
lemma _root_.FurtherNotions.TwistedHilbertBundle.isField_grading_mul
    {A : τ.space → H.fiber →L[ℂ] H.fiber} (hc : Continuous fun x => H.grading x * A x)
    (hA : ∀ x, IsSelfAdjoint (A x))
    (hg : ∀ x, Commute (A x) (H.grading x))
    (hop : ∀ e x v, H.op e x (A x v) = A (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v)) :
    H.IsField ⟨fun x => H.grading x * A x, hc⟩ where
  isSelfAdjoint x := ((H.isSelfAdjoint_grading x).commute_iff (hA x)).1 (hg x).symm
  op_apply e x v := by
    show H.op e x (H.grading x (A x v)) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      H.grading _ (A _ (H.op e x v))
    rw [H.op_grading, hop]

lemma continuous_grading_mul_pos : Continuous fun x => H.grading x * η.pos x :=
  H.grading.continuous.mul η.continuous_pos

lemma continuous_grading_mul_neg : Continuous fun x => H.grading x * η.neg x :=
  H.grading.continuous.mul η.continuous_neg

/-- The gradation commutes with its products. -/
lemma grading_mul_mul {x : τ.space} {A : H.fiber →L[ℂ] H.fiber} (hA : Commute A (H.grading x))
    (B : H.fiber →L[ℂ] H.fiber) : H.grading x * A * (H.grading x * B) = A * B := by
  rw [mul_assoc, ← mul_assoc A, hA.eq, mul_assoc, ← mul_assoc, H.grading_mul_self, one_mul]

lemma sin_mul_grading_mul {x : τ.space} {A : H.fiber →L[ℂ] H.fiber} (hA : Commute A (η.sin x)) :
    η.sin x * (H.grading x * A) = -(H.grading x * A * η.sin x) := by
  rw [← mul_assoc, η.sin_mul_grading, neg_mul, mul_assoc, mul_assoc, hA.eq]

/-- The coefficients of the chain of two gradations. -/
def hopping (h : ∀ x, IsCompactOperator (η.neg x)) : H.Hopping where
  onsite := ⟨η.sin, η.continuous_sin⟩
  intra := ⟨fun x => H.grading x * η.pos x, η.continuous_grading_mul_pos⟩
  inter := ⟨fun x => H.grading x * η.neg x, η.continuous_grading_mul_neg⟩
  onsite_isField := η.isField_sin
  intra_isField := isField_grading_mul _ (fun _ => cfc_predicate _ _) η.commute_pos_grading η.op_pos
  inter_isField := isField_grading_mul _ (fun _ => cfc_predicate _ _) η.commute_neg_grading η.op_neg
  onsite_grading x := DFunLike.congr_fun (η.sin_mul_grading x)
  intra_grading x := DFunLike.congr_fun (show H.grading x * η.pos x * H.grading x =
    H.grading x * (H.grading x * η.pos x) by rw [mul_assoc, (η.commute_pos_grading x).eq])
  inter_grading x := DFunLike.congr_fun (show H.grading x * η.neg x * H.grading x =
    H.grading x * (H.grading x * η.neg x) by rw [mul_assoc, (η.commute_neg_grading x).eq])
  onsite_intra x := DFunLike.congr_fun (η.sin_mul_grading_mul ((η.commute_cos_sin x).cfc_real _))
  onsite_inter x := DFunLike.congr_fun (η.sin_mul_grading_mul ((η.commute_cos_sin x).cfc_real _))
  intra_inter x := DFunLike.congr_fun
    ((grading_mul_mul (η.commute_pos_grading x) _).trans (η.pos_mul_neg x))
  inter_intra x := DFunLike.congr_fun
    ((grading_mul_mul (η.commute_neg_grading x) _).trans (η.neg_mul_pos x))
  sum_sq x := DFunLike.congr_fun (show η.sin x * η.sin x +
      H.grading x * η.pos x * (H.grading x * η.pos x) +
      H.grading x * η.neg x * (H.grading x * η.neg x) = 1 by
    rw [grading_mul_mul (η.commute_pos_grading x), grading_mul_mul (η.commute_neg_grading x),
      η.sin_mul_self, ← η.pos_sub_neg, sub_mul, mul_sub, mul_sub, η.pos_mul_neg, η.neg_mul_pos]
    abel)
  isCompactOperator x := (h x).clm_comp (H.grading x)

/-- Where the two gradations agree up to compact operators, the cosine is positive up to compact
operators. -/
lemma isCompactOperator_neg {x : τ.space}
    (h : IsCompactOperator (η.toFun x - H.grading x : H.fiber →L[ℂ] H.fiber)) :
    IsCompactOperator (η.neg x) := by
  refine isCompactOperator_cfc (g := fun t => t - 1) (by fun_prop) (by fun_prop) ?_ fun t ht => ?_
  · have e : cfc (fun t : ℝ => t - 1) (η.cos x) =
        (-2⁻¹ : ℝ) • ((η.toFun x - H.grading x) * (η.toFun x - H.grading x)) := by
      have hc := η.isSelfAdjoint_cos x
      rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_id' ℝ (η.cos x), cfc_const_one ℝ (η.cos x),
        cos, sub_mul, mul_sub, mul_sub, η.mul_self, H.grading_mul_self]
      module
    rw [e]
    exact (h.comp_clm _).smul _
  · rw [sub_eq_zero.1 ht]
    simp

/-- The class of a second gradation. -/
def cls (h : ∀ x, IsCompactOperator (η.neg x)) : FredholmK τ := (η.hopping h).cls

/-- The class is constant along paths of gradations. -/
lemma cls_eq_of_path (η : unitInterval → H.SecondGradation)
    (hη : Continuous fun p : unitInterval × τ.space => (η p.1).toFun p.2)
    (h : ∀ t x, IsCompactOperator ((η t).neg x)) : (η 0).cls (h 0) = (η 1).cls (h 1) := by
  have hg : Continuous fun p : unitInterval × τ.space => H.grading p.2 := by fun_prop
  have hc : Continuous fun p : unitInterval × τ.space => (η p.1).cos p.2 := by
    unfold cos
    fun_prop
  have hs (p : unitInterval × τ.space) := (η p.1).isSelfAdjoint_cos p.2
  exact Hopping.cls_eq_of_path (fun t => (η t).hopping (h t)) ((hc.mul hg).sub hη)
    (hg.mul (continuous_cfc_operator hc hs (by fun_prop)))
    (hg.mul (continuous_cfc_operator hc hs (by fun_prop)))

/-- Where the cosine is nonnegative the class is zero. -/
lemma cls_eq_zero (h : ∀ x, η.neg x = 0) :
    η.cls (fun x => by rw [h]; exact isCompactOperator_zero) = 0 :=
  Hopping.cls_eq_zero _ fun x => by
    show H.grading x * η.neg x = 0
    rw [h, mul_zero]

variable {η} in
/-- Maps that carry both gradations along carry the coefficients along. -/
lemma carries_hopping {H' : TwistedHilbertBundle τ} {η' : H'.SecondGradation}
    {p : C(τ.space, H.fiber →L[ℂ] H'.fiber)} (h : ∀ x, IsCompactOperator (η.neg x))
    (h' : ∀ x, IsCompactOperator (η'.neg x))
    (hg : ∀ x v, p x (H.grading x v) = H'.grading x (p x v))
    (hη : ∀ x v, p x (η.toFun x v) = η'.toFun x (p x v)) :
    (η.hopping h).Carries p (η'.hopping h') := by
  have hc (x : τ.space) (v : H.fiber) : p x (η.cos x v) = η'.cos x (p x v) := by
    simp only [cos, smul_apply, add_apply, mul_apply_eq_comp, map_add, hg, hη,
      ContinuousLinearMap.map_smul_of_tower]
  have hf {f : ℝ → ℝ} (hf : Continuous f) (x : τ.space) (v : H.fiber) :
      p x (cfc f (η.cos x) v) = cfc f (η'.cos x) (p x v) :=
    map_cfc_of_intertwine (η.isSelfAdjoint_cos x) (η'.isSelfAdjoint_cos x)
      (W := (p x).restrictScalars ℝ) (hc x) hf v
  refine ⟨fun x v => ?_, fun x v => ?_, fun x v => ?_⟩
  · show p x (η.cos x (H.grading x v) - η.toFun x v) =
      η'.cos x (H'.grading x (p x v)) - η'.toFun x (p x v)
    rw [map_sub, hc, hg, hη]
  · exact (hg x _).trans (congrArg _ (hf (by fun_prop) x v))
  · exact (hg x _).trans (congrArg _ (hf (by fun_prop) x v))

variable {η} in
/-- The class of a sum. -/
lemma cls_eq_add {H₁ H₂ : TwistedHilbertBundle τ} (S : H.Splitting H₁ H₂) {η₁ : H₁.SecondGradation}
    {η₂ : H₂.SecondGradation} (h : ∀ x, IsCompactOperator (η.neg x))
    (h₁ : ∀ x, IsCompactOperator (η₁.neg x)) (h₂ : ∀ x, IsCompactOperator (η₂.neg x))
    (hS₁ : ∀ x v, S.fst x (η.toFun x v) = η₁.toFun x (S.fst x v))
    (hS₂ : ∀ x v, S.snd x (η.toFun x v) = η₂.toFun x (S.snd x v)) :
    η.cls h = η₁.cls h₁ + η₂.cls h₂ :=
  Hopping.cls_eq_add S (carries_hopping h h₁ S.fst_grading hS₁)
    (carries_hopping h h₂ S.snd_grading hS₂)

variable {η} in
/-- Unitarily equivalent pairs of gradations have one class. -/
lemma cls_eq_of_equiv {H' : TwistedHilbertBundle τ} {η' : H'.SecondGradation}
    (S : H.Splitting H' (.trivial τ)) (h : ∀ x, IsCompactOperator (η.neg x))
    (h' : ∀ x, IsCompactOperator (η'.neg x))
    (hS : ∀ x v, S.fst x (η.toFun x v) = η'.toFun x (S.fst x v)) : η.cls h = η'.cls h' := by
  let η₀ : (TwistedHilbertBundle.trivial τ).SecondGradation :=
    ⟨0, ⟨fun _ => .zero _, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ =>
      ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
  have h₀ (x : τ.space) : η₀.neg x = 0 := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  rw [cls_eq_add S h h' (fun x => by rw [h₀]; exact isCompactOperator_zero) hS
    fun _ _ => Subsingleton.elim _ _, η₀.cls_eq_zero h₀, add_zero]

/-- Where the two gradations agree, the cosine is one. -/
lemma neg_eq_zero {x : τ.space} (h : η.toFun x = H.grading x) : η.neg x = 0 := by
  have e : η.cos x = 1 := by
    rw [cos, h, H.grading_mul_self]
    module
  rw [neg, e, cfc_apply_one]
  simp

end SecondGradation

end TwistedHilbertBundle

end FurtherNotions

end
