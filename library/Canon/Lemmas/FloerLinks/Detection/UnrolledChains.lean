/-
The reduced Khovanov complex with the action of a second point as matrices.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Khovanov.ReducedDiagonal

/-!
# The reduced complex with a second point

The reduced complex at an arc `a` is the quotient of the Khovanov complex by the image of the
action of `a`.  The action of another arc `b` descends to it; both maps are given here by
matrices acting on rows.

## Main results

* `FloerLinks.Detection.reducedMatrix_sq`, `FloerLinks.Detection.pointMatrix_sq`: squares
  vanish;
* `FloerLinks.Detection.reducedMatrix_mul_pointMatrix`: they commute;
* `FloerLinks.Detection.sign_mul_reducedMatrix`: the sign of the height anticommutes with the
  differential.
-/

namespace FloerLinks.Detection

open KhovanovB Diagram Matrix

variable (R : Type) [CommRing R] {D : PD}

/-- The matrix of the differential of the complex reduced at `a`, acting on rows. -/
abbrev reducedMatrix (a : D.Edge) : Matrix (ReducedState D a) (ReducedState D a) R :=
  Matrix.of fun x y => (incidence D x.1 y.1 : R)

/-- The matrix of multiplication by `x` at `b` on the complex reduced at `a`, acting on rows. -/
abbrev pointMatrix (a b : D.Edge) : Matrix (ReducedState D a) (ReducedState D a) R :=
  Matrix.of fun x y =>
    if y.1.label (D.circleOf y.1.state b) = true ∧
        x.1 = ⟨y.1.state, Function.update y.1.label (D.circleOf y.1.state b) false⟩ then 1 else 0

/-- The diagonal matrix of the sign of the height. -/
abbrev signMatrix (a : D.Edge) : Matrix (ReducedState D a) (ReducedState D a) R :=
  Matrix.diagonal fun x => (-1 : R) ^ x.1.height.toNat

/-- Restriction of chains to the states of the reduced complex. -/
abbrev restrict (a : D.Edge) : (EnhancedState D → R) →ₗ[R] (ReducedState D a → R) :=
  LinearMap.funLeft R R Subtype.val

/-- Extension by zero of reduced chains. -/
abbrev extend (a : D.Edge) (m : ReducedState D a → R) : EnhancedState D → R :=
  fun x => if h : x.label (D.circleOf x.state a) = false then m ⟨x, h⟩ else 0

/-- Multiplication by `x` at `a`, from reduced chains to chains. -/
abbrev lift (a : D.Edge) : (ReducedState D a → R) →ₗ[R] (EnhancedState D → R) :=
  markedLift R D a

/-- Restriction undoes extension by zero. -/
theorem restrict_extend (a : D.Edge) (m : ReducedState D a → R) :
    restrict R a (extend R a m) = m :=
  funext fun x => dif_pos x.2

variable {R}

/-- The value of the lift at a state. -/
theorem lift_apply (a : D.Edge) (g : ReducedState D a → R) (y : EnhancedState D) :
    lift R a g y = if _h : y.label (D.circleOf y.state a) = true then
      g ⟨⟨y.state, Function.update y.label (D.circleOf y.state a) false⟩,
        Function.update_self ..⟩ else 0 :=
  (markedLift_reduced_apply R a g y).trans (by split_ifs <;> rfl)

/-- The reduced matrix is that of the differential of the reduced complex, acting on rows. -/
theorem reducedDifferential_eq_vecMul (a : D.Edge) (f : ReducedState D a → R) :
    reducedDifferential R D a f = f ᵥ* reducedMatrix R a :=
  funext fun y => by
    rw [reducedDifferential_apply]
    rfl

/-- Restriction is a chain map. -/
theorem restrict_differential (hD : D.IsPlanar) (a : D.Edge) (f : EnhancedState D → R) :
    restrict R a (differential R D f) = restrict R a f ᵥ* reducedMatrix R a :=
  (differential_comp_val hD a (reducedMatrix R a).vecMulLinear (fun _ _ => rfl) f).symm

/-- The action of `b` after restriction is the point matrix. -/
theorem restrict_basepointMap (a b : D.Edge) (f : EnhancedState D → R) :
    restrict R a (basepointMap R D b f) = restrict R a f ᵥ* pointMatrix R a b := by
  classical
  funext y
  show basepointMap R D b f y.1 = ∑ x : ReducedState D a, f x.1 * pointMatrix R a b x y
  rw [basepointMap_apply]
  by_cases hy : y.1.label (D.circleOf y.1.state b) = true
  · have hne : D.circleOf y.1.state a ≠ D.circleOf y.1.state b := fun h => by
      have h' := y.2
      rw [h, hy] at h'
      exact Bool.noConfusion h'
    let x₀ : ReducedState D a :=
      ⟨⟨y.1.state, Function.update y.1.label (D.circleOf y.1.state b) false⟩,
        (Function.update_of_ne hne _ _).trans y.2⟩
    rw [if_pos hy, Finset.sum_eq_single x₀]
    · show f x₀.1 = f x₀.1 * if _ ∧ x₀.1 = x₀.1 then 1 else 0
      rw [if_pos ⟨hy, rfl⟩, mul_one]
    · intro x _ hx
      show f x.1 * (if _ then 1 else 0) = 0
      rw [if_neg fun h => hx (Subtype.ext h.2), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg hy]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    show f x.1 * (if _ then 1 else 0) = 0
    rw [if_neg fun h => hy h.1, mul_zero]

/-- The action of `a` factors through restriction. -/
theorem lift_restrict (a : D.Edge) (f : EnhancedState D → R) :
    lift R a (restrict R a f) = basepointMap R D a f :=
  rfl

/-- The lift is a chain map. -/
theorem lift_reducedMatrix (hD : D.IsPlanar) (a : D.Edge) (m : ReducedState D a → R) :
    lift R a (m ᵥ* reducedMatrix R a) = differential R D (lift R a m) :=
  (differential_markedLift hD a (reducedMatrix R a).vecMulLinear (fun _ _ => rfl) m).symm

/-- The lift is one to one. -/
theorem lift_injective (a : D.Edge) {m m' : ReducedState D a → R}
    (h : lift R a m = lift R a m') : m = m' := by
  funext z
  have hz := congrFun h ⟨z.1.state, Function.update z.1.label (D.circleOf z.1.state a) true⟩
  rw [lift_apply, lift_apply, dif_pos (Function.update_self ..),
    dif_pos (Function.update_self ..)] at hz
  have e : Function.update z.1.label (D.circleOf z.1.state a) false = z.1.label :=
    Function.update_eq_iff.2 ⟨z.2.symm, fun _ _ => rfl⟩
  refine ((congrArg m (Subtype.ext ?_)).trans hz).trans (congrArg m' (Subtype.ext ?_)) <;>
    show (_ : EnhancedState D) = _ <;>
    simp only [Function.update_idem, e]

/-- The lift vanishes on the states of the reduced complex. -/
theorem restrict_lift (a : D.Edge) (m : ReducedState D a → R) :
    restrict R a (lift R a m) = 0 :=
  funext fun z => markedLift_reduced_apply_val R a m z

variable (R)

/-- The reduced differential squares to zero. -/
theorem reducedMatrix_sq (hD : D.IsPlanar) (a : D.Edge) :
    reducedMatrix R a * reducedMatrix R a = 0 := by
  refine ext_iff_vecMul.2 fun m => ?_
  rw [← restrict_extend R a m, ← vecMul_vecMul, ← restrict_differential hD,
    ← restrict_differential hD, ← LinearMap.comp_apply (differential R D),
    differential_comp_differential R hD, LinearMap.zero_apply, map_zero, vecMul_zero]

/-- The point matrix squares to zero. -/
theorem pointMatrix_sq (a b : D.Edge) : pointMatrix R a b * pointMatrix R a b = 0 := by
  refine ext_iff_vecMul.2 fun m => ?_
  rw [← restrict_extend R a m, ← vecMul_vecMul, ← restrict_basepointMap,
    ← restrict_basepointMap, ← Module.End.mul_apply, basepointMap_sq, LinearMap.zero_apply,
    map_zero, vecMul_zero]

/-- The reduced differential commutes with the point matrix. -/
theorem reducedMatrix_mul_pointMatrix (hD : D.IsPlanar) (a b : D.Edge) :
    reducedMatrix R a * pointMatrix R a b = pointMatrix R a b * reducedMatrix R a := by
  refine ext_iff_vecMul.2 fun m => ?_
  rw [← restrict_extend R a m, ← vecMul_vecMul, ← vecMul_vecMul, ← restrict_differential hD,
    ← restrict_basepointMap, ← restrict_basepointMap, ← restrict_differential hD,
    differential_basepointMap]

/-- The sign of the height squares to one. -/
theorem signMatrix_sq (a : D.Edge) : signMatrix R a * signMatrix R a = 1 := by
  rw [diagonal_mul_diagonal]
  refine (congrArg diagonal (funext fun x => ?_)).trans diagonal_one
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- The sign of the height anticommutes with the differential. -/
theorem sign_mul_reducedMatrix (hD : D.IsPlanar) (a : D.Edge) :
    signMatrix R a * reducedMatrix R a = -(reducedMatrix R a * signMatrix R a) := by
  ext x y
  rw [diagonal_mul, Matrix.neg_apply, mul_diagonal]
  show _ * (incidence D x.1 y.1 : R) = -((incidence D x.1 y.1 : R) * _)
  by_cases h : incidence D x.1 y.1 = 0
  · rw [h, Int.cast_zero, mul_zero, zero_mul, neg_zero]
  · have h1 := (incidence_ne_zero hD h).1
    have h0 : 0 ≤ x.1.height := Int.natCast_nonneg _
    rw [show y.1.height.toNat = x.1.height.toNat + 1 by omega, pow_succ]
    ring

/-- The sign of the height commutes with the point matrix. -/
theorem sign_mul_pointMatrix (a b : D.Edge) :
    signMatrix R a * pointMatrix R a b = pointMatrix R a b * signMatrix R a := by
  ext x y
  rw [diagonal_mul, mul_diagonal]
  show _ * (if _ then (1 : R) else 0) = (if _ then (1 : R) else 0) * _
  by_cases h : y.1.label (D.circleOf y.1.state b) = true ∧
      x.1 = ⟨y.1.state, Function.update y.1.label (D.circleOf y.1.state b) false⟩
  · rw [if_pos h, mul_one, one_mul, h.2]
    rfl
  · rw [if_neg h, mul_zero, zero_mul]

end FloerLinks.Detection
