import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Published.QuantumGroup.LusztigGenerators

/-!
# Generators and binomial elements of Lusztig's integral form

The quantum group over `ℚ(q)` of the root lattice of a Cartan datum exists twice in the library, as
`QuantumGroup.Uq` and as `Canon.GenericQuantumGroup`, and `QuantumGroup.Uq.genericEquiv` is an
isomorphism of the two. Every Cartan datum `Canon.CartanDatum` is of the form `C.toOther`, so the
results hold for all of them.

* `Canon.lusztigGenerators` is the image of `Published.QuantumGroup.lusztigGenerators`, taken at the
  variable `q` and the root lattice, under this isomorphism.
* `Canon.lusztigForm` is the integral form over `ℚ[q, q⁻¹]`. It is the restricted quantum group
  `QuantumGroup.RestrictedUq` over the ring of Laurent polynomials at the parameter `T`, by an
  isomorphism that takes the element `QuantumGroup.RestrictedUq.kBinomial` to
  `Canon.lusztigForm.kBinom`.

## Main results

* `Published.Links.LusztigForm.image_lusztigGenerators`: the sets of generators agree.
* `Published.Links.LusztigForm.restrictedEquiv`: the restricted quantum group over the ring of
  Laurent polynomials is the integral form.
* `Published.Links.LusztigForm.restrictedEquiv_kBinomial`: the binomial elements agree.
-/

noncomputable section

open QuantumGroup TensorProduct

namespace Published.Links.LusztigForm

variable {I : Type*} (C : CartanDatum I)

/-- **Generators of Lusztig's integral form.** The isomorphism of the two quantum groups over `ℚ(q)`
maps the set `Published.QuantumGroup.lusztigGenerators` of generators onto the set
`Canon.lusztigGenerators`. -/
theorem image_lusztigGenerators :
    Uq.genericEquiv C '' Published.QuantumGroup.lusztigGenerators (genericParameter ℚ)
      (RootDatum.rootLattice C) = Canon.lusztigGenerators C.toOther := by
  ext y
  constructor
  · rintro ⟨_, (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨(i, n), (Uq.genericEquiv_dividedPower_E C i n).symm⟩)
    · exact Or.inl (Or.inr ⟨(i, n), (Uq.genericEquiv_dividedPower_F C i n).symm⟩)
    · exact Or.inr ⟨μ, (Uq.genericEquiv_K C μ).symm⟩
  · rintro ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl ⟨i, n, rfl⟩), Uq.genericEquiv_dividedPower_E C i n⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, n, rfl⟩), Uq.genericEquiv_dividedPower_F C i n⟩
    · exact ⟨_, Or.inr ⟨μ, rfl⟩, Uq.genericEquiv_K C μ⟩

/-- The variable `T` of the ring of Laurent polynomials, as a unit. -/
def unitT : (LaurentPolynomial ℚ)ˣ :=
  ⟨.T 1, .T (-1), (LaurentPolynomial.T_add 1 (-1)).symm, (LaurentPolynomial.T_add (-1) 1).symm⟩

/-- The powers of the variable. -/
theorem coe_unitT_zpow (n : ℤ) :
    ((unitT ^ n : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) = .T n := by
  cases n with
  | ofNat n => simp [unitT]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, Int.negSucc_eq]
    exact (LaurentPolynomial.T_pow (-1) (n + 1)).trans (by simp)

section

-- `ℚ(q)` gets its `ℚ`-algebra structure from polynomials, as in the definition of `ℚ[q, q⁻¹]`.
attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- The map `q ↦ T` from `ℚ[q, q⁻¹]` to the ring of Laurent polynomials is the identification of the
two rings. -/
theorem genericLaurentEquiv_symm_eq (a : genericLaurent ℚ) :
    genericLaurentEquiv.symm a =
      adjoinUnitEval (genericParameter ℚ) RatFunc.transcendental_X unitT a := by
  obtain ⟨f, rfl⟩ := genericLaurentEquiv.surjective a
  rw [RingEquiv.symm_apply_apply]
  refine Eq.trans ?_ (adjoinUnitEval_laurentEquivAdjoin _ _ unitT f).symm
  induction f using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, ← hp, ← hr]
  | C_mul_T n a =>
    rw [map_mul, laurentAEval_T, laurentAEval_C, coe_unitT_zpow]
    rfl

end

/-- The restricted quantum group over the ring of Laurent polynomials at the parameter `T` is the
integral form `Canon.lusztigForm`. -/
def restrictedEquiv :
    RestrictedUq (RootDatum.rootLattice C) (LaurentPolynomial ℚ) unitT ≃ₐ[LaurentPolynomial ℚ]
      Canon.lusztigForm C.toOther :=
  letI := fieldSpecializationAlgebra ℚ (LaurentPolynomial ℚ) unitT
  ((RestrictedUq.rationalEquiv (RootDatum.rootLattice C) (LaurentPolynomial ℚ) unitT).trans
    (Algebra.TensorProduct.semilinearCongr genericLaurentEquiv.symm genericLaurentEquiv_symm_eq
      (Uq.lusztigFormOtherEquiv C) (Uq.lusztigFormOtherEquiv_algebraMap C) :)).trans
    (Algebra.TensorProduct.lid (LaurentPolynomial ℚ) (Canon.lusztigForm C.toOther))

/-- On elements of the integral form over `ℤ[q, q⁻¹]` the isomorphism is that of the two quantum
groups over `ℚ(q)`. -/
theorem coe_restrictedEquiv_ofLusztigForm (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    (restrictedEquiv C (RestrictedUq.ofLusztigForm _ _ unitT x) :
      Canon.GenericQuantumGroup C.toOther) = Uq.genericEquiv C x := by
  let _ := specializationAlgebra (LaurentPolynomial ℚ) unitT
  let _ := fieldSpecializationAlgebra ℚ (LaurentPolynomial ℚ) unitT
  refine congrArg Subtype.val (a₂ := Uq.lusztigFormOtherEquiv C
    ⟨x.1, Uq.lusztigForm_le_of_algebra ℤ ℚ _ x.2⟩) ?_
  refine (congrArg (fun z => Algebra.TensorProduct.lid (LaurentPolynomial ℚ)
    (Canon.lusztigForm C.toOther) (Algebra.TensorProduct.semilinearCongr genericLaurentEquiv.symm
      genericLaurentEquiv_symm_eq (Uq.lusztigFormOtherEquiv C)
      (Uq.lusztigFormOtherEquiv_algebraMap C) z))
    (RestrictedUq.rationalEquiv_tmul (RootDatum.rootLattice C) _ unitT 1 x)).trans ?_
  refine (congrArg (Algebra.TensorProduct.lid (LaurentPolynomial ℚ) (Canon.lusztigForm C.toOther))
    (Algebra.TensorProduct.semilinearCongr_tmul _ _ _ _ _ _)).trans ?_
  exact (Algebra.TensorProduct.lid_tmul _ _).trans (one_smul _ _)

/-- The isomorphism takes the divided powers of `E_i` to those of `E_i`. -/
theorem restrictedEquiv_E (i : I) (n : ℕ) :
    restrictedEquiv C (RestrictedUq.E _ _ unitT i n) = Canon.lusztigForm.dividedE C.toOther i n :=
  Subtype.ext ((coe_restrictedEquiv_ofLusztigForm C
    ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩).trans (Uq.genericEquiv_dividedPower_E C i n))

/-- The isomorphism takes the divided powers of `F_i` to those of `F_i`. -/
theorem restrictedEquiv_F (i : I) (n : ℕ) :
    restrictedEquiv C (RestrictedUq.F _ _ unitT i n) = Canon.lusztigForm.dividedF C.toOther i n :=
  Subtype.ext ((coe_restrictedEquiv_ofLusztigForm C
    ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩).trans (Uq.genericEquiv_dividedPower_F C i n))

/-- The isomorphism takes `K_μ` to `K_μ`. -/
theorem restrictedEquiv_K (μ : I →₀ ℤ) :
    restrictedEquiv C (RestrictedUq.K _ _ unitT μ) = Canon.lusztigForm.K C.toOther μ :=
  Subtype.ext ((coe_restrictedEquiv_ofLusztigForm C ⟨_, Uq.K_mem_lusztigForm μ⟩).trans
    (Uq.genericEquiv_K C μ))

/-- **Binomial elements of Lusztig's integral form.** The isomorphism of the integral form with the
restricted quantum group over the ring of Laurent polynomials takes
`QuantumGroup.RestrictedUq.kBinomial` to `Canon.lusztigForm.kBinom`. -/
theorem restrictedEquiv_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    restrictedEquiv C (RestrictedUq.kBinomial _ _ unitT i c t) =
      Canon.lusztigForm.kBinom C.toOther i c t :=
  Subtype.ext ((coe_restrictedEquiv_ofLusztigForm C ⟨_, Uq.kBinom_mem_lusztigForm_laurent
    (genericParameter ℚ) (RootDatum.rootLattice C) ℤ i
    (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') c t⟩).trans
      (Uq.genericEquiv_kBinom C i c t))

end Published.Links.LusztigForm
