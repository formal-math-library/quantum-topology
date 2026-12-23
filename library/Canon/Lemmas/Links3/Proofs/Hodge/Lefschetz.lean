/-
The Lefschetz operators in coordinates.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.CoordMul
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Kahler
import Canon.Published3.Hodge.Lefschetz
import Canon.Published3.Lie.WeylLift

/-!
# The Lefschetz operators in coordinates

The proofs write a form over a ring `R` of functions by its coefficients at the increasing monomials
in a basis of the one-forms.  These are the coefficients in a basis of the exterior algebra, and the
operators of the proofs are the official ones: the product with the two-form of a matrix, the
contraction with the bivector of a matrix, the degree operator, and the Weyl element of a pair of
such operators.

## Main results

* `Published3.Links.Lefschetz.form_quadWedge`: the Lefschetz operator.
* `Published3.Links.Lefschetz.form_quadContract`: the contraction with a bivector.
* `Published3.Links.Lefschetz.form_degreeOp`: the degree operator.
* `Published3.Links.Lefschetz.reflection_eq_weylElement`: the Weyl element.
-/

open ExteriorAlgebra HodgeRiemann Module

noncomputable section

namespace Published3.Links.Lefschetz

variable {σ : Type*} [LinearOrder σ] [Fintype σ] {R M : Type*} [CommRing R] [Algebra ℝ R]
  [AddCommGroup M] [Module R M] (b : Basis σ R M)

/-- The form with given coefficients at the increasing monomials in a basis of the one-forms. -/
def form : (Finset σ → R) ≃ₗ[R] ExteriorAlgebra R M := b.ExteriorAlgebra.equivFun.symm

omit [Algebra ℝ R] in
/-- The form with a single coefficient is a monomial. -/
theorem form_single (s : Finset σ) : form b (Pi.single s 1) = b.ExteriorAlgebra s := by
  simp [form, Pi.single_apply]

omit [LinearOrder σ] [Fintype σ] in
/-- A function multiplies every coefficient. -/
theorem coeffMul_apply (r : R) (f : Finset σ → R) : Coord.coeffMul σ r f = r • f :=
  rfl

/-- An operator that is linear over the functions is determined by its values on the monomials. -/
theorem form_apply_of_single {T : End ℝ (Finset σ → R)} (hT : ∀ r, Commute (Coord.coeffMul σ r) T)
    {G : End R (ExteriorAlgebra R M)}
    (h : ∀ s, form b (T (Pi.single s 1)) = G (b.ExteriorAlgebra s)) (f : Finset σ → R) :
    form b (T f) = G (form b f) := by
  have hf : f = ∑ s, f s • (Pi.single s 1 : Finset σ → R) := funext fun s => by
    simp [Pi.single_apply]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [map_sum, ← coeffMul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← End.mul_apply, ← (hT _).eq, End.mul_apply, coeffMul_apply, coeffMul_apply, map_smul,
    map_smul, map_smul, h, form_single]

/-- The exterior product with a coordinate differential. -/
theorem form_wedgeOne (a : σ) (f : Finset σ → R) :
    form b (Coord.wedgeOne R a f) = ι R (b a) * form b f := by
  refine form_apply_of_single b (fun r => Coord.commute_coeffMul_wedgeOne r a)
    (G := LinearMap.mulLeft R (ι R (b a))) (fun s => ?_) f
  have hs : ∀ s : Finset σ, Coord.mapHom σ (Algebra.ofId ℝ R) (Pi.single s 1) = Pi.single s 1 :=
    fun s => funext fun t => by
      change Algebra.ofId ℝ R ((Pi.single s 1 : Finset σ → ℝ) t) =
        (Pi.single s 1 : Finset σ → R) t
      rw [Pi.single_apply, Pi.single_apply, apply_ite (Algebra.ofId ℝ R), map_one, map_zero]
  rw [← hs, ← Coord.mapHom_wedgeOne, Form.wedgeOne_single, LinearMap.mulLeft_apply,
    Form.ι_mul_basis]
  split_ifs
  · rw [map_zero, map_zero]
  · rw [map_zsmul, hs, map_zsmul, form_single]

/-- The contraction with a coordinate field. -/
theorem form_contract (a : σ) (f : Finset σ → R) :
    form b (Coord.contract R a f) = Hodge.contraction R M (ι R (b.coord a)) (form b f) := by
  have hι : Hodge.contraction R M (ι R (b.coord a)) = CliffordAlgebra.contractLeft (b.coord a) :=
    lift_ι_apply R _ _ _
  rw [hι]
  refine form_apply_of_single b (fun r => Coord.commute_coeffMul_contract r a) (fun s => ?_) f
  induction s using Finset.induction_on_min with
  | empty =>
    have h0 : Coord.contract R a (Pi.single ∅ 1) = 0 := funext fun S => by
      rw [Coord.contract_apply]
      simp
    have h1 : b.ExteriorAlgebra ∅ = 1 := by simp [Form.basis_eq_prod]
    rw [h0, map_zero, h1]
    exact (CliffordAlgebra.contractLeft_one _ _).symm
  | insert m s hm ih =>
    have hb : b.ExteriorAlgebra (insert m s) = ι R (b m) * b.ExteriorAlgebra s := by
      rw [Form.ι_mul_basis, if_neg fun h => lt_irrefl m (hm m h), Coord.placeSign,
        Finset.filter_false_of_mem fun x hx => (hm x hx).not_gt, Finset.card_empty, pow_zero,
        one_smul]
    have hs : Pi.single (insert m s) 1 = Coord.wedgeOne R m (Pi.single s 1) := by
      apply (form b).injective
      rw [form_wedgeOne, form_single, form_single, hb]
    have h := congrArg (form b)
      (LinearMap.congr_fun (Coord.wedgeOne_mul_contract (R := R) m a) (Pi.single s 1))
    rw [LinearMap.add_apply, map_add, End.mul_apply, End.mul_apply, form_wedgeOne, ih, ← hs] at h
    rw [hb, eq_sub_of_add_eq' h]
    refine Eq.trans ?_ (CliffordAlgebra.contractLeft_ι_mul _ _ _).symm
    rw [b.coord_apply, b.repr_self, Finsupp.single_apply]
    refine congrArg₂ (· - ·) ?_ rfl
    split_ifs
    · rw [End.one_apply, form_single, one_smul]
    · rw [LinearMap.zero_apply, map_zero, zero_smul]

/-- **The Lefschetz operator.**  The wedge with a matrix `A` is the official Lefschetz operator of
the two-form `∑ A a c e_a ∧ e_c`. -/
theorem form_quadWedge (A : σ → σ → R) (f : Finset σ → R) :
    form b (Coord.quadWedge A f) =
      Hodge.lefschetzOperator (∑ a, ∑ c, A a c • (ι R (b a) * ι R (b c))) (form b f) := by
  simp only [Coord.quadWedge, LinearMap.sum_apply, End.mul_apply, map_sum, coeffMul_apply, map_smul,
    form_wedgeOne, Hodge.lefschetzOperator, LinearMap.mulLeft_apply, Finset.sum_mul, smul_mul_assoc,
    mul_assoc]

/-- **The dual Lefschetz operator.**  The double contraction with a matrix `P` is the official
contraction with the bivector `∑ P a c e_a* ∧ e_c*`. -/
theorem form_quadContract (P : σ → σ → R) (f : Finset σ → R) :
    form b (Coord.quadContract P f) =
      Hodge.contraction R M (∑ a, ∑ c, P a c • (ι R (b.coord a) * ι R (b.coord c))) (form b f) := by
  simp only [Coord.quadContract, LinearMap.sum_apply, End.mul_apply, map_sum, coeffMul_apply,
    map_smul, form_contract, map_mul, LinearMap.smul_apply]

/-- **The degree operator.**  The sum of the operators `e_a ∧ ι_a` is the official degree
operator. -/
theorem form_degreeOp (f : Finset σ → R) :
    form b (Coord.degreeOp σ R f) = Hodge.degreeOperator R M (form b f) := by
  refine form_apply_of_single b (T := Coord.degreeOp σ R) (fun r => .sum_right _ _ _ fun a _ =>
    (Coord.commute_coeffMul_wedgeOne r a).mul_right (Coord.commute_coeffMul_contract r a))
    (fun s => ?_) f
  have hmem : b.ExteriorAlgebra s ∈ ⋀[R]^s.card M := by
    rw [basis_apply_ofCard b rfl]
    exact ιMulti_range R _ ⟨_, rfl⟩
  have h1 : Coord.degreeOp σ R (Pi.single s 1) = (s.card : R) • Pi.single s 1 := funext fun S => by
    have h : ∀ a, Coord.wedgeOne R a (Coord.contract R a (Pi.single s 1)) S =
        if a ∈ S then (Pi.single s 1 : Finset σ → R) S else 0 := fun a => by
      rw [Coord.wedgeOne_apply]
      split_ifs with ha
      · rw [Coord.contract_apply, if_neg (Finset.notMem_erase a S), Finset.insert_erase ha,
          Coord.placeSign_erase ha, if_neg (lt_irrefl a), one_mul, smul_smul,
          Coord.placeSign_mul_self, one_smul]
      · rfl
    rw [Coord.degreeOp, LinearMap.sum_apply, Finset.sum_apply]
    simp only [End.mul_apply, h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
    rw [Pi.smul_apply, Pi.single_apply]
    split_ifs with hS
    · simp [hS]
    · simp
  rw [h1, map_smul, form_single, Hodge.degreeOperator, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (fun k : ℕ => ⋀[R]^k M) hmem, DirectSum.lmap_of]
  exact (DirectSum.decompose_symm_of (fun k : ℕ => ⋀[R]^k M)
    ((s.card : R) • (⟨b.ExteriorAlgebra s, hmem⟩ : ⋀[R]^s.card M))).symm

/-- **The Weyl element.**  The reflection of a pair of operators `L` and `Λ` is the official element
`exp L · exp (-Λ) · exp L`. -/
theorem reflection_eq_weylElement [Module ℚ (End ℝ (Finset σ → R))] (A P : σ → σ → R) :
    Coord.reflection A P = weylElement (Coord.quadWedge A) (Coord.quadContract P) := by
  rw [weylElement, Coord.reflection]
  congr! <;> exact Subsingleton.elim _ _

end Published3.Links.Lefschetz
