import Canon.Lemmas.FurtherNotions.FredholmK.Rotation

/-!
# Families of invertible operators

A Fredholm family of invertible operators has class zero: it is joined to its phase, which is a
family of involutions.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.OddFredholm.phase`: the phase of an invertible family.

## Main results

* `FurtherNotions.FredholmK.mk_eq_zero_of_isUnit`: invertible families have class zero.
-/

noncomputable section

open KTheory

namespace FurtherNotions

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle.OddFredholm

variable {H : TwistedHilbertBundle τ} (F : H.OddFredholm)

/-- The absolute value of the operator at a point. -/
def absAt (x : τ.space) : H.fiber →L[ℂ] H.fiber := cfc (fun t : ℝ => |t|) (F.toFun x)

lemma absAt_mul_self (x : τ.space) : F.absAt x * F.absAt x = F.toFun x * F.toFun x := by
  have hF := F.isSelfAdjoint x
  rw [absAt, ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
  simp only [abs_mul_abs_self]
  rw [cfc_mul _ _ _ (by fun_prop) (by fun_prop), cfc_id' ℝ (F.toFun x)]

lemma commute_absAt (x : τ.space) : Commute (F.toFun x) (F.absAt x) := by
  have h := cfc_commute_cfc (fun t : ℝ => t) (fun t : ℝ => |t|) (F.toFun x)
  rwa [cfc_id' ℝ (F.toFun x) (F.isSelfAdjoint x)] at h

lemma isUnit_absAt {x : τ.space} (h : IsUnit (F.toFun x)) : IsUnit (F.absAt x) :=
  ((Commute.refl (F.absAt x)).isUnit_mul_iff.1 (F.absAt_mul_self x ▸ h.mul h)).1

/-- The inverse of the absolute value. -/
def invAbs (x : τ.space) : H.fiber →L[ℂ] H.fiber := Ring.inverse (F.absAt x)

variable {F}

lemma invAbs_mul {x : τ.space} (h : IsUnit (F.toFun x)) :
    F.invAbs x * F.absAt x = 1 ∧ F.absAt x * F.invAbs x = 1 :=
  ⟨Ring.inverse_mul_cancel _ (F.isUnit_absAt h), Ring.mul_inverse_cancel _ (F.isUnit_absAt h)⟩

/-- What intertwines the absolute values intertwines their inverses. -/
lemma map_invAbs {x y : τ.space} (hx : IsUnit (F.toFun x)) (hy : IsUnit (F.toFun y))
    {p : H.fiber → H.fiber} (hp : ∀ v, p (F.absAt x v) = F.absAt y (p v)) (v : H.fiber) :
    p (F.invAbs x v) = F.invAbs y (p v) := by
  have h₁ := DFunLike.congr_fun (invAbs_mul hx).2 v
  have h₂ := DFunLike.congr_fun (invAbs_mul hy).1 (p (F.invAbs x v))
  exact h₂.symm.trans (congrArg (F.invAbs y) ((hp _).symm.trans (congrArg p h₁)))

lemma phase_mul_self {x : τ.space} (h : IsUnit (F.toFun x)) :
    F.toFun x * F.invAbs x * (F.toFun x * F.invAbs x) = 1 := by
  have hc : Commute (F.toFun x) (F.invAbs x) := ContinuousLinearMap.ext fun v =>
    map_invAbs h h (fun v => DFunLike.congr_fun (F.commute_absAt x) v) v
  have h₁ := invAbs_mul h
  rw [hc.symm.mul_mul_mul_comm, ← F.absAt_mul_self, mul_assoc, ← mul_assoc (F.absAt x) (F.invAbs x),
    h₁.2, one_mul, h₁.2]

/-- The phase of a family of invertible operators. -/
def phase (h : ∀ x, IsUnit (F.toFun x)) : H.OddFredholm where
  toFun := ⟨fun x => F.toFun x * F.invAbs x, F.toFun.continuous.mul
    (continuous_iff_continuousAt.2 fun x => by
      have := NormedRing.inverse_continuousAt (F.isUnit_absAt (h x)).unit
      exact ContinuousAt.comp (f := F.absAt) this (F.continuous_cfc (by fun_prop)).continuousAt)⟩
  isSelfAdjoint x := by
    have hA : IsSelfAdjoint (F.absAt x) := cfc_predicate _ _
    have hB : IsSelfAdjoint (F.invAbs x) :=
      (Ring.inverse_star _).symm.trans (congrArg Ring.inverse hA.star_eq)
    exact ((F.isSelfAdjoint x).commute_iff hB).1 (ContinuousLinearMap.ext fun v =>
      map_invAbs (h x) (h x) (fun v => DFunLike.congr_fun (F.commute_absAt x) v) v)
  odd x v := by
    have h₁ := map_invAbs (p := H.grading x) (h x) (h x) (fun v => DFunLike.congr_fun
      (F.commute_cfc_grading (f := fun t => |t|) (by fun_prop) abs_neg x).symm v) v
    show F.toFun x (F.invAbs x _) = -H.grading x (F.toFun x (F.invAbs x v))
    rw [← h₁, F.odd]
  isCompactOperator x := by
    have h₁ : IsCompactOperator (F.toFun x * F.invAbs x * (F.toFun x * F.invAbs x) - 1 :
        H.fiber →L[ℂ] H.fiber) := by
      rw [phase_mul_self (h x), sub_self]
      exact isCompactOperator_zero
    exact h₁
  op_toFun e x v := by
    have h₁ := map_invAbs (p := H.op e x) (h x) (h _) (F.op_cfc_of_even (by fun_prop) abs_neg e x) v
    show H.op e x (F.toFun x (F.invAbs x v)) = _ • F.toFun _ (F.invAbs _ (H.op e x v))
    rw [← h₁, F.op_toFun]

end TwistedHilbertBundle.OddFredholm

/-- **A family of invertible operators has class zero.** -/
theorem FredholmK.mk_eq_zero_of_isUnit {P : TwistedFredholm τ}
    (h : ∀ x, IsUnit (P.operator.toFun x)) : mk P = 0 := by
  obtain ⟨H, F⟩ := P
  refine (mk_eq_of_isCompactOperator_sub F (.phase h) fun x => ?_).trans
    (mk_eq_zero fun x => TwistedHilbertBundle.OddFredholm.phase_mul_self (h x))
  have hF := F.isSelfAdjoint x
  have h₁ := F.isCompactOperator_cfc (f := fun t => 1 - |t|) (by fun_prop) (by simp) (by simp) x
  rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_const_one ℝ (F.toFun x)] at h₁
  have e : F.toFun x * F.invAbs x - F.toFun x = F.toFun x * F.invAbs x * (1 - F.absAt x) := by
    rw [mul_sub, mul_one, mul_assoc _ _ (F.absAt x),
      (TwistedHilbertBundle.OddFredholm.invAbs_mul (h x)).1, mul_one]
  have h₂ : IsCompactOperator (F.toFun x * F.invAbs x - F.toFun x : H.fiber →L[ℂ] H.fiber) := by
    rw [e]
    exact h₁.clm_comp (F.toFun x * F.invAbs x)
  exact h₂

end FurtherNotions

end
