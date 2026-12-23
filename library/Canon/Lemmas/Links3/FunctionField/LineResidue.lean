/-
The differential `dX` on the line.
-/
import Canon.Lemmas.AlgebraicSet.RatFuncPlaces
import Canon.Lemmas.Links3.FunctionField.Coordinate
import Canon.Lemmas.Links3.FunctionField.ResidueTheorem
import Canon.Published3.FunctionField.Divisor

/-!
# The differential `dX` on the line

* `Published3.FunctionField.smul_D_X_mem_regularForms`: it has at most a double pole at infinity.
* `Published3.FunctionField.residue_placeAt_zero`: the residue of `dX / X` at the origin is one.
* `Published3.FunctionField.residue_placeInfty`: the residue at infinity is minus one.
-/

namespace Published3.FunctionField

open AlgebraicSet CurveField KaehlerDifferential Polynomial

variable {k : Type*} [Field k]

/-- The inverse of the variable has a simple zero at infinity. -/
theorem ord_placeInfty_inv_X : (placeInfty k).ord (RatFunc.X : RatFunc k)⁻¹ = 1 := by
  rw [Place.ord_inv, ord_placeInfty, RatFunc.intDegree_X, neg_neg]

/-- The differential `dX` in the coordinate at infinity. -/
theorem D_X_eq : D k (RatFunc k) RatFunc.X =
    (-(RatFunc.X : RatFunc k) ^ 2) • D k (RatFunc k) (RatFunc.X)⁻¹ := by
  have h := (D k (RatFunc k)).leibniz_inv (RatFunc.X : RatFunc k)⁻¹
  rwa [inv_inv] at h

/-- The differential `f dX` is regular if `f` has no pole on the affine line and a double zero at
infinity. -/
theorem smul_D_X_mem_regularForms {x : Place k (RatFunc k)} {f : RatFunc k}
    (hf : f ∈ divisorLattice (Finsupp.single (placeInfty k) (-2)) x) :
    f • D k (RatFunc k) RatFunc.X ∈ regularForms x := by
  rcases hf with rfl | hf
  · rw [zero_smul]
    exact zero_mem _
  by_cases hx : x = placeInfty k
  · subst hx
    rw [Finsupp.single_eq_same, neg_neg] at hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    have hX := ord_placeInfty_inv_X (k := k)
    rw [D_X_eq, smul_smul]
    refine Submodule.subset_span ⟨_, (Place.ord_nonneg_iff _).1 ?_, _,
      (Place.ord_nonneg_iff _).1 (by omega), rfl⟩
    rw [mul_neg, Place.ord_neg, Place.ord_mul _ hf0 (pow_ne_zero 2 RatFunc.X_ne_zero),
      Place.ord_pow]
    rw [Place.ord_inv] at hX
    push_cast
    omega
  · rw [Finsupp.single_eq_of_ne hx, neg_zero] at hf
    exact Submodule.subset_span ⟨f, x.ord_nonneg_iff.1 hf, _, X_mem_ring_of_ne_placeInfty hx, rfl⟩

variable [IsAlgClosed k]

/-- The residue of `t⁻¹ dt` is one for an element `t` of order one. -/
theorem residue_inv_smul_D {K : Type*} [Field K] [Algebra k K] [IsCurveField k K] (x : Place k K)
    {t : K} (ht : x.ord t = 1) : residue x (t⁻¹ • D k K t) = 1 := by
  have : IsFunctionField k K := isFunctionField
  rw [← placeResidue_inv_smul_D x ht, residue_smul_D, placeResidue_smul_D]
  rfl

/-- The residue of `X⁻¹ dX` at the origin is one. -/
theorem residue_placeAt_zero :
    residue (placeAt 0) ((RatFunc.X : RatFunc k)⁻¹ • D k (RatFunc k) RatFunc.X) = 1 := by
  have := isCurveField_ratFunc k
  have h := ord_placeOfPrime_generator (idealXSubC (0 : k)) rfl
  rw [C_0, sub_zero, RatFunc.algebraMap_X] at h
  exact residue_inv_smul_D _ h

/-- The residue of `X⁻¹ dX` at infinity is minus one. -/
theorem residue_placeInfty :
    residue (placeInfty k) ((RatFunc.X : RatFunc k)⁻¹ • D k (RatFunc k) RatFunc.X) = -1 := by
  have := isCurveField_ratFunc k
  have h := residue_inv_smul_D _ (ord_placeInfty_inv_X (k := k))
  rw [inv_inv] at h
  rw [D_X_eq, smul_smul, mul_neg, sq, inv_mul_cancel_left₀ RatFunc.X_ne_zero, neg_smul, map_neg, h]

end Published3.FunctionField
