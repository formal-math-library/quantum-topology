import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.TransferHom
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCoordinates
import Mathlib.RingTheory.Flat.Basic

/-!
# The transfer module of a map of smooth affine schemes

For a map `A → B` of algebras over `k` the differential operators from `A` to `B` are a module
over the operators of `B`, acting after, and over the opposite of the operators of `A`, acting
before. In coordinates on both it is a transfer module in the sense of frames: free over `B` on
the monomials in the derivations of `A` applied to the structure map.

## Main results

* `DerivedGeometry.transferOperators`: the operators from `A` to `B`, with both actions.
* `DerivedGeometry.CoordinateSystem.isTransferModule`: it is a transfer module.
-/

noncomputable section

open MulOpposite MvPolynomial

universe u

namespace DerivedGeometry

variable (k A B : Type u) [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-- The differential operators of finite order from `A` to `B`. -/
def transferOperators : Submodule B (A →ₗ[k] B) where
  carrier := {P | ∃ n, IsDifferentialOperatorLE A n P}
  zero_mem' := ⟨0, .zero 0⟩
  add_mem' := by
    rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩
    exact ⟨max m n, (hP.mono (le_max_left m n)).add (hQ.mono (le_max_right m n))⟩
  smul_mem' b P := fun ⟨n, hP⟩ => ⟨0 + n, show IsDifferentialOperatorLE A (0 + n)
    (Algebra.lsmul k k B b ∘ₗ P) from IsDifferentialOperatorLE.comp (fun a x => smul_comm b a x) hP⟩

variable {k A B}

/-- An operator of `B` is one over `A`. -/
theorem IsDifferentialOperatorLE.of_tower {n : ℕ} {P : Module.End k B}
    (hP : IsDifferentialOperatorLE B n P) : IsDifferentialOperatorLE A n P := by
  induction n generalizing P with
  | zero =>
    intro a x
    rw [← algebraMap_smul B a x, hP, algebraMap_smul]
  | succ n ih =>
    intro a
    have h : scalarCommutator P a = scalarCommutator P (algebraMap A B a) :=
      LinearMap.ext fun x => by simp only [scalarCommutator_apply, algebraMap_smul]
    rw [h]
    exact ih (hP _)

/-- Operators of `B` act on the transfer module after. -/
instance : Module (differentialOperators k B) (transferOperators k A B) where
  smul Q P := ⟨Q.1 ∘ₗ P.1, by
    obtain ⟨⟨m, hQ⟩, n, hP⟩ := Q.2, P.2
    exact ⟨m + n, hQ.of_tower.comp hP⟩⟩
  one_smul P := Subtype.ext (LinearMap.ext fun _ => rfl)
  mul_smul Q Q' P := Subtype.ext (LinearMap.ext fun _ => rfl)
  smul_zero Q := Subtype.ext (LinearMap.comp_zero _)
  smul_add Q P P' := Subtype.ext (LinearMap.comp_add _ _ _)
  add_smul Q Q' P := Subtype.ext (LinearMap.add_comp _ _ _)
  zero_smul P := Subtype.ext (LinearMap.zero_comp _)

/-- Operators of `A` act on the transfer module before. -/
instance : Module (differentialOperators k A)ᵐᵒᵖ (transferOperators k A B) where
  smul Q P := ⟨P.1 ∘ₗ Q.unop.1, by
    obtain ⟨⟨m, hQ⟩, n, hP⟩ := Q.unop.2, P.2
    exact ⟨n + m, hP.comp hQ⟩⟩
  one_smul P := Subtype.ext (LinearMap.ext fun _ => rfl)
  mul_smul Q Q' P := Subtype.ext (LinearMap.ext fun _ => rfl)
  smul_zero Q := Subtype.ext (LinearMap.zero_comp _)
  smul_add Q P P' := Subtype.ext (LinearMap.add_comp _ _ _)
  add_smul Q Q' P := Subtype.ext (LinearMap.comp_add _ _ _)
  zero_smul P := Subtype.ext (LinearMap.comp_zero _)

instance : SMulCommClass (differentialOperators k B) (differentialOperators k A)ᵐᵒᵖ
    (transferOperators k A B) :=
  ⟨fun _ _ _ => Subtype.ext (LinearMap.comp_assoc _ _ _).symm⟩

instance : SMulCommClass (differentialOperators k A)ᵐᵒᵖ (differentialOperators k B)
    (transferOperators k A B) :=
  SMulCommClass.symm _ _ _

instance : SMulCommClass B (differentialOperators k A)ᵐᵒᵖ (transferOperators k A B) :=
  ⟨fun _ _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)⟩

variable (k A B) in
/-- The structure map, as an element of the transfer module. -/
def transferUnit : transferOperators k A B :=
  ⟨(IsScalarTower.toAlgHom k A B).toLinearMap, 0, fun a x => by simp [Algebra.smul_def]⟩

end DerivedGeometry

namespace DerivedGeometry.CoordinateSystem

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] {n d : ℕ}
  {ι : Type*} [Finite ι]

variable (B) in
/-- The transfer module is free over the functions of the source on the monomials. -/
def transferEquiv (c : CoordinateSystem k A ι) :
    MvPolynomial ι B ≃ₗ[B] transferOperators k A B :=
  LinearEquiv.ofBijective
    ((c.transferOperator B).codRestrict (transferOperators k A B) fun _ =>
      ⟨_, c.isDifferentialOperatorLE_transferOperator B le_rfl⟩)
    ⟨fun _ _ h => c.transferOperator_injective B (congrArg Subtype.val h),
      fun P => (c.exists_transferOperator_eq B P.2.choose_spec).imp fun _ h => Subtype.ext h⟩

variable (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k B (Fin d))

include c in
theorem flat_transferOperators : Module.Flat B (transferOperators k A B) :=
  Module.Flat.of_linearEquiv (c.transferEquiv B).symm

/-- **The operators from `A` to `B` form a transfer module in coordinates.** -/
theorem isTransferModule :
    DifferentialFrame.IsTransferModule c'.differentialFrame c.differentialFrame.transpose
      (transferOperators k A B) (algebraMap A B) (transferUnit k A B) where
  coeff_smul b P := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul a := Subtype.ext (LinearMap.ext fun x => map_mul (algebraMap A B) a x)
  span_eq_top := by
    refine Submodule.eq_top_iff'.2 fun P => ?_
    obtain ⟨p, rfl⟩ := (c.transferEquiv B).surjective P
    induction p using MvPolynomial.induction_on' with
    | monomial m b =>
      have hm : c.differentialFrame.transpose.opMonomial m • transferUnit k A B =
          (-1 : ℤ) ^ m.degree • c.transferEquiv B (monomial m 1) := by
        refine Subtype.ext ?_
        show _ ∘ₗ (DifferentialFrame.monomialHom c.differentialFrame.transposeOp
          c.differentialFrame.transposeOp_commute (Multiplicative.ofAdd m)).unop.1 =
            (-1 : ℤ) ^ m.degree • c.transferOperator B (monomial m 1)
        rw [c.differentialFrame.unop_monomialHom_transpose, transferOperator_monomial, one_smul,
          AddSubgroupClass.coe_zsmul, LinearMap.comp_smul]
        exact congrArg (fun Q => (-1 : ℤ) ^ m.degree • (_ ∘ₗ Q)) (c.coe_monomialHom m)
      have hb : c.transferEquiv B (monomial m b) = ((-1 : ℤ) ^ m.degree • b) •
            (c.differentialFrame.transpose.opMonomial m • transferUnit k A B) := by
        rw [hm, smul_assoc, smul_comm b, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
          one_smul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
      rw [hb]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add p q hp hq => simpa only [map_add] using add_mem hp hq
  op_smul := by
    refine ⟨fun i l => -c'.deriv i (algebraMap A B (c.coord l)), fun i => Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum]
    refine (derivation_comp_algebraMap c (c'.deriv i)).trans (Finset.sum_congr rfl fun l _ => ?_)
    show _ = -c'.deriv i (algebraMap A B (c.coord l)) •
      ((IsScalarTower.toAlgHom k A B).toLinearMap ∘ₗ (-(c.deriv l : A →ₗ[k] A)))
    rw [LinearMap.comp_neg, smul_neg, neg_smul, neg_neg]

/-- Constants of the opposite operators are the constant functions. -/
theorem transpose_coeff_algebraMap (r : k) :
    c.differentialFrame.transpose.coeff (algebraMap k A r) =
      algebraMap k (differentialOperators k A)ᵐᵒᵖ r :=
  MulOpposite.unop_injective ((mulOperator (k := k)).commutes r)

/-- The frame of an algebra with coordinates is one of coordinates. -/
theorem isCoordinate_differentialFrame : c.differentialFrame.IsCoordinate k :=
  ⟨fun i r => (c.deriv i).map_algebraMap r, c.span_range_deriv⟩

end DerivedGeometry.CoordinateSystem

end
