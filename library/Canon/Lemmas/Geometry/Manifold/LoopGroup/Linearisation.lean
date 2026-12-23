/-
The linearisation of the gauge action at the constant loop one.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.GaugeAction

/-!
# Linearised gauge action

Along exponentials of functions `v` the derivative of the action at the constant loop one is
`v a - a v - v'`.  The law of an action turns this derivative at a transform of a connection into
the derivative at the connection, conjugated.

## Main definitions

* `LoopGauge.expVec`: exponentials of functions; `LoopGauge.infAct`: the infinitesimal action.

## Main results

* `LoopGauge.hasFDerivAt_act_expVec`: the derivative.
* `LoopGauge.infAct_act`: conjugation.
-/

open Filter Function Topology NormedSpace SobolevCircle
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ}

omit [FiniteDimensional ℝ A] in
/-- The exponential is smooth. -/
theorem contDiff_exp : ContDiff ℝ ∞ (exp : A → A) :=
  contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

variable (T) in
/-- The exponential of a function. -/
def expVec (hs : 1 / 2 < s) (v : Vec A s) : Vec A s :=
  Vec.compMap (T := T) hs (contDiff_exp (A := A)) v

/-- The values of an exponential. -/
@[simp] theorem vals_expVec (hs : 1 / 2 < s) (v : Vec A s) (x : AddCircle T) :
    Vec.vals hs (expVec T hs v) x = exp (Vec.vals hs v x) :=
  Vec.vals_compMap hs _ v x

/-- The exponential of zero is one. -/
@[simp] theorem expVec_zero (hs : 1 / 2 < s) : expVec T hs (0 : Vec A s) = Vec.const T 1 :=
  Vec.ext_vals (T := T) hs fun x => by simp

/-- Exponentials depend smoothly on the function. -/
theorem contDiff_expVec (hs : 1 / 2 < s) : ContDiff ℝ ∞ (expVec T hs : Vec A s → Vec A s) :=
  Vec.contDiff_compMap (T := T) hs (contDiff_exp (A := A))

/-- The derivative of the exponential at zero is the identity. -/
theorem hasFDerivAt_expVec (hs : 1 / 2 < s) :
    HasFDerivAt (expVec T hs : Vec A s → Vec A s) (ContinuousLinearMap.id ℝ (Vec A s)) 0 := by
  refine (((contDiff_expVec (T := T) hs).differentiable (by simp) 0).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v => Vec.ext_vals (T := T) hs fun x => ?_)
  let ev : Vec A s →L[ℝ] A := (ContinuousMap.evalCLM ℝ x).comp (Vec.vals hs)
  have h₁ : HasFDerivAt (fun w => ev (expVec T hs w)) (ev.comp
      (fderiv ℝ (expVec T hs) 0)) (0 : Vec A s) :=
    ev.hasFDerivAt.comp 0 ((contDiff_expVec (T := T) hs).differentiable (by simp) 0).hasFDerivAt
  have he : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (ev 0) := by
    rw [map_zero]
    exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt
  have h₂ : HasFDerivAt (fun w => ev (expVec T hs w)) ((1 : A →L[ℝ] A).comp ev) (0 : Vec A s) :=
    (he.comp 0 ev.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w => vals_expVec hs w x)
  exact DFunLike.congr_fun (h₁.unique h₂) v

variable (T) in
/-- The infinitesimal action `a v⋆ + v a - v'` of a function `v` on `a`. -/
def infAct (hs : 1 / 2 < s) (a : Vec A (s - 1)) : Vec A s →L[ℝ] Vec A (s - 1) :=
  ((Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs)).flip a).comp (Vec.map (starMap A)) +
    (Vec.bilin (mulMap A) hs (abs_sub_one_le hs)).flip a - Vec.deriv T

/-- The infinitesimal action at a function. -/
theorem infAct_apply (hs : 1 / 2 < s) (a : Vec A (s - 1)) (v : Vec A s) :
    infAct T hs a v = Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs) (Vec.map (starMap A) v) a +
      Vec.bilin (mulMap A) hs (abs_sub_one_le hs) v a - Vec.deriv T v := rfl

/-- The derivative of `v ↦ R (e v) (L (e v))` for linear `R`, `L` at a point where the derivative
of `e` is the identity. -/
theorem hasFDerivAt_apply_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : X →L[ℝ] Y →L[ℝ] Z) (L : X →L[ℝ] Y) {e : X → X} {x₀ : X}
    (he : HasFDerivAt e (ContinuousLinearMap.id ℝ X) x₀) :
    HasFDerivAt (fun v => R (e v) (L (e v))) ((R (e x₀)).comp L + R.flip (L (e x₀))) x₀ := by
  refine ((R.hasFDerivAt.comp x₀ he).clm_apply (L.hasFDerivAt.comp x₀ he)).congr_fderiv ?_
  simp

/-- **The derivative of the action** at the constant loop one. -/
theorem hasFDerivAt_act_expVec (hs : 1 / 2 < s) (a : Vec A (s - 1)) :
    HasFDerivAt (fun v => act T hs (expVec T hs v) a) (infAct T hs a) 0 := by
  have h := hasFDerivAt_apply_comp
    ((Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs)).comp (Vec.map (starMap A)))
    ((Vec.bilin (mulMap A) hs (abs_sub_one_le hs)).flip a - Vec.deriv T)
    (hasFDerivAt_expVec (T := T) hs)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hone : Vec.map (starMap A) (Vec.const T 1 : Vec A s) = Vec.const T 1 :=
    Vec.ext_vals (T := T) hs fun x => by simp
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.sub_apply, expVec_zero, hone, mul_right_one, mul_left_one,
    Vec.deriv_const T hs (abs_sub_one_le hs), sub_zero, infAct_apply]
  abel

/-- The exponential of a skew-adjoint function is unitary. -/
theorem expVec_mem_unitary (hs : 1 / 2 < s) {v : Vec A s} (hv : Vec.map (starMap A) v = -v)
    (x : AddCircle T) : Vec.vals hs (expVec T hs v) x ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have h := congrArg (fun w : Vec A s => Vec.vals (T := T) hs w x) hv
  simp only [Vec.vals_map, starMap_apply, map_neg, ContinuousMap.neg_apply] at h
  refine UnitaryEquation.mem_unitary_of_mul_star_eq_one ?_
  rw [vals_expVec, star_exp, h, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    exp_zero]

/-- The action is affine in the connection. -/
theorem act_eq_add (hs : 1 / 2 < s) (g : Vec A s) (y : Vec A (s - 1)) :
    act T hs g y = act T hs g 0 + Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs)
      (Vec.map (starMap A) g) (Vec.bilin (mulMap A) hs (abs_sub_one_le hs) g y) := by
  simp [act, sub_eq_add_neg, add_comm]

/-- The exponential of a conjugate. -/
theorem expVec_conj {hs : 1 / 2 < s} {g : Vec A s}
    (hg : ∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) (w : Vec A s) :
    Vec.bilin (mulMap A) hs (abs_self_le hs) (expVec T hs (Vec.bilin (mulMap A).flip hs
        (abs_self_le hs) (Vec.map (starMap A) g) 
          (Vec.bilin (mulMap A) hs (abs_self_le hs) g w))) g =
      Vec.bilin (mulMap A) hs (abs_self_le hs) g (expVec T hs w) :=
  Vec.ext_vals (T := T) hs fun x => by
    let u : Aˣ := ⟨Vec.vals hs g x, star (Vec.vals hs g x), (Unitary.mem_iff.1 (hg x)).2,
      (Unitary.mem_iff.1 (hg x)).1⟩
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    simp only [Vec.vals_bilin _ _ _ hs, vals_expVec, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply, Vec.vals_map, starMap_apply]
    rw [show Vec.vals hs g x * Vec.vals hs w x * star (Vec.vals hs g x) =
      (u : A) * Vec.vals hs w x * (↑u⁻¹ : A) by simp [u], exp_units_conj]
    simp [u, mul_assoc, (Unitary.mem_iff.1 (hg x)).1]

/-- The derivative of the action along a line of exponentials. -/
theorem hasDerivAt_act_expVec (hs : 1 / 2 < s) (a : Vec A (s - 1)) (v : Vec A s) :
    HasDerivAt (fun δ : ℝ => act T hs (expVec T hs (δ • v)) a) (infAct T hs a v) 0 :=
  (hasFDerivAt_act_expVec hs a).comp_hasDerivAt_of_eq 0
    (((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul _ v)) (zero_smul ℝ v).symm

/-- **Conjugation**: at a transform by a unitary `g` the infinitesimal action of the conjugate of a
skew-adjoint `w` is the conjugate of that of `w`. -/
theorem infAct_act {hs : 1 / 2 < s} {g : Vec A s}
    (hg : ∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) (c : Vec A (s - 1)) {w : Vec A s}
    (hw : Vec.map (starMap A) w = -w) :
    infAct T hs (act T hs g c) (Vec.bilin (mulMap A).flip hs (abs_self_le hs)
        (Vec.map (starMap A) g)
        (Vec.bilin (mulMap A) hs (abs_self_le hs) g w)) =
      Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs) (Vec.map (starMap A) g)
        (Vec.bilin (mulMap A) hs (abs_sub_one_le hs) g (infAct T hs c w)) := by
  refine (hasDerivAt_act_expVec (T := T) hs _ _).unique ?_
  have h := (((Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs) (Vec.map (starMap A) g)).comp
    (Vec.bilin (mulMap A) hs (abs_sub_one_le hs) g)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_act_expVec (T := T) hs c w)).const_add (act T hs g 0)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun δ => ?_)
  have hwu : ∀ x : AddCircle T, Vec.vals hs (expVec T hs (δ • w)) x ∈ unitary A :=
    fun x => expVec_mem_unitary hs (by rw [map_smul, hw, smul_neg]) x
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [← act_mul hg, ← map_smul, ← map_smul, expVec_conj hg, act_mul hwu, act_eq_add]

end LoopGauge
