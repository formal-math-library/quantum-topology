import Canon.Lemmas.FloerLinks.Webster.BoxVectors
import Canon.Lemmas.KacMoody.HalfDecategorificationFactorial
import Canon.Lemmas.KacMoody.HalfSerreGeneral
import Canon.Lemmas.KLR.Gamma.BaseChange
import Canon.Lemmas.KLR.ParameterPolynomials
import Canon.Lemmas.QuantumGroup.GabberKac.Main

/-!
# Functionals on Lusztig's algebra from the category of quiver Hecke algebras

The classes of the generators in the split Grothendieck ring of Rouquier's category `B` satisfy the
quantum Serre relations, so a functional on this ring gives one on Lusztig's algebra `f`, and on its
quotient `V(λ)` if it is zero on the relations of this module.

## Main results

* `FurtherTheory.Webster.exists_functional`: the functional on Lusztig's algebra.
* `FurtherTheory.Webster.exists_functional_monomialVector`: the functional on `V(λ)`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.Webster

open QuantumGroup KLR KacMoody.B MulOpposite

variable {I : Type u} {C : CartanDatum I} {k : Type w} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The split Grothendieck ring of the graded category `B`. -/
abbrev halfRing (hQ : IsParameterPolynomials C Q) : AlgCat (LaurentPolynomial ℤ) :=
  gradedK0 k Q C fun i j _ => hQ.isWeightedHomogeneous_pairing i j

/-- The class of a word. -/
abbrev wordClass (hQ : IsParameterPolynomials C Q) (L : List I) : halfRing hQ :=
  gradedK0.of k Q C (fun i j _ => hQ.isWeightedHomogeneous_pairing i j) (word k Q L) 0

/-- The quantum factorial at a power of the variable. -/
theorem qFactorial_unit_T_pow (d n : ℕ) :
    (qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d) n : LaurentPolynomial ℤ) =
      ∏ j ∈ Finset.range n, ∑ r ∈ Finset.range (j + 1),
        LaurentPolynomial.T (((j : ℤ) - 2 * (r : ℤ)) * (d : ℤ)) := by
  have hT : ∀ m : ℤ, ((((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d) ^ m :
      (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (m * d) := fun m => by
    have h1 : ∀ n : ℕ, LaurentPolynomial.T (R := ℤ) 1 ^ n = LaurentPolynomial.T n := fun n => by
      rw [LaurentPolynomial.T_pow, mul_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm (d : ℤ)]
    rcases m * d with n | n
    · exact (Units.val_pow_eq_pow_val _ _).trans (h1 n)
    · rw [zpow_negSucc, Units.inv_eq_of_mul_eq_one_right]
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, h1, ← LaurentPolynomial.T_add,
        ← LaurentPolynomial.T_zero]
      congr 1
      omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ, Finset.prod_range_succ, ← ih]
    congr 1
    refine (qInt_natCast _ (n + 1)).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [hT]
    push_cast
    congr 1
    ring

variable (hQ : IsParameterPolynomials C Q)

/-- The classes of the generators satisfy the quantum Serre relations, with the products
reversed. -/
theorem qSerre_wordClass {i j : I} (hij : i ≠ j) :
    qSerre (LaurentPolynomial ℤ) ((LaurentPolynomial.isUnit_T 1).unit ^ C.d i) (C.serreExp i j)
      (op (wordClass hQ [i])) (op (wordClass hQ [j])) = 0 := by
  set m := (-C.cartan i j).toNat with hm
  have hc : C.cartan i j = -(m : ℤ) := by
    have := C.cartan_nonpos i j hij
    omega
  have hN : C.serreExp i j = m + 1 := by
    rw [CartanDatum.serreExp, hc]
    omega
  have h := gradedK0.sum_neg_one_pow_smul_gradedDivClass_mul_of_E_mul_gradedDivClass k Q C
    (fun i j _ => hQ.isWeightedHomogeneous_pairing i j) hij m hc (hQ.symm i j)
    (hQ.isUnit_coeff i j hij) (fun mon hmon => by
      have h0 := MvPolynomial.mem_support_iff.1 hmon
      have h1 := hQ.le_of_coeff_ne_zero h0
      rcases eq_or_ne (mon 0 : ℤ) (-C.cartan i j) with h2 | h2
      · exact .inl (hQ.eq_single_of_coeff_ne_zero h0 (hQ.eq_zero_of_coeff_ne_zero h0 h2))
      · right
        omega)
  have hpow : ∀ n, wordClass hQ [i] ^ n =
      (qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) n : LaurentPolynomial ℤ) •
        gradedDivClass k Q C (fun i j _ => hQ.isWeightedHomogeneous_pairing i j) i n := fun n => by
    rw [qFactorial_unit_T_pow]
    exact gradedK0.of_E_pow k Q C _ i n
  set v := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i
  have h' := congrArg ((qFactorial v (m + 1) : LaurentPolynomial ℤ) • ·) h
  simp only [smul_zero, Finset.smul_sum] at h'
  refine unop_injective ?_
  rw [qSerre, hN, unop_zero, ← h', ← opAddEquiv_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [opAddEquiv_symm_apply, unop_smul, unop_mul, unop_pow, unop_op]
  rw [hpow, hpow, ← qBinomial_mul_qFactorial v (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)),
    ← Int.cast_smul_eq_zsmul (LaurentPolynomial ℤ)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  push_cast
  ring

/-- **A functional on the split Grothendieck ring of the category `B` that is linear for `T ↦ q`
gives one on Lusztig's algebra with the same values on words**, the products being reversed. -/
theorem exists_functional (ρ : halfRing hQ →+ RatFunc ℚ)
    (hρ : ∀ (r : LaurentPolynomial ℤ) (x : halfRing hQ), ρ (r • x) =
      ((KLRAlgebra.laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) * ρ x) :
    ∃ ℓ : LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ, ∀ L : List I,
      ℓ ((L.map (LusztigAlgebraB.theta C)).prod) = ρ (wordClass hQ L.reverse) := by
  let _ : Algebra (LaurentPolynomial ℤ) (RatFunc ℚ) :=
    (laurentAEval (R₀ := ℤ) (genericParameter ℚ)).toRingHom.toAlgebra
  have hmap : ∀ r : LaurentPolynomial ℤ, algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) r =
      ((KLRAlgebra.laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) := fun _ => rfl
  let ι : (halfRing hQ)ᵐᵒᵖ →+* RatFunc ℚ ⊗[LaurentPolynomial ℤ] (halfRing hQ)ᵐᵒᵖ :=
    (Algebra.TensorProduct.includeRight : (halfRing hQ)ᵐᵒᵖ →ₐ[LaurentPolynomial ℤ]
      RatFunc ℚ ⊗[LaurentPolynomial ℤ] (halfRing hQ)ᵐᵒᵖ).toRingHom
  have hι : ∀ (r : LaurentPolynomial ℤ) (x : (halfRing hQ)ᵐᵒᵖ),
      ι (r • x) = ((KLRAlgebra.laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) • ι x := by
    intro r x
    change (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] (r • x) =
      _ • ((1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] x)
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← hmap,
      Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
  obtain ⟨φ, hφ, -⟩ := LusztigAlgebraB.existsUnique_algHom_of_qSerre C
    (fun i => ι (op (wordClass hQ [i]))) fun i j hij => by
      rw [← KLRAlgebra.map_qSerre_of_laurentEquiv_smul ι hι, qSerre_wordClass hQ hij, map_zero]
  let ρ' : (halfRing hQ)ᵐᵒᵖ →ₗ[LaurentPolynomial ℤ] RatFunc ℚ :=
    { toFun x := ρ (unop x)
      map_add' x y := map_add ρ (unop x) (unop y)
      map_smul' r x := (hρ r (unop x)).trans (Algebra.smul_def r (ρ (unop x))).symm }
  have h : ∀ L : List I,
      φ (L.map (LusztigAlgebraB.theta C)).prod = ι (op (wordClass hQ L.reverse)) := by
    intro L
    induction L with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one, ← map_one ι]
      exact congrArg (fun x => ι (op x)) (gradedK0.one_eq k Q C _)
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hφ, ih, ← map_mul, ← op_mul]
      refine congrArg (fun x => ι (op x)) ((gradedK0.of_mul_of k Q C _ _ _ 0 0).trans ?_)
      rw [add_zero, List.reverse_cons]
      rfl
  refine ⟨ρ'.liftBaseChange (RatFunc ℚ) ∘ₗ φ.toLinearMap, fun L => ?_⟩
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h]
  exact (LinearMap.liftBaseChange_tmul (RatFunc ℚ) ρ' 1 _).trans (one_smul _ _)

/-- **It gives one on the module `V(λ)` with the same values on words**, if it is zero on words that
begin with `λ_i + 1` letters `i`. -/
theorem exists_functional_monomialVector (n : I → ℕ) (ρ : halfRing hQ →+ RatFunc ℚ)
    (hρ : ∀ (r : LaurentPolynomial ℤ) (x : halfRing hQ), ρ (r • x) =
      ((KLRAlgebra.laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) * ρ x)
    (h0 : ∀ (i : I) (L : List I), ρ (wordClass hQ (List.replicate (n i + 1) i ++ L)) = 0) :
    ∃ ℓ : IntegrableModule.RootForm C n →ₗ[RatFunc ℚ] RatFunc ℚ, ∀ L : List I,
      ℓ (FloerLinks.Webster.monomialVector C n L) = ρ (wordClass hQ L) := by
  obtain ⟨ℓ, hℓ⟩ := exists_functional hQ ρ hρ
  have hw : ∀ L : List I, LusztigAlgebraB.mk C (LusztigFree.word L) =
      (L.map (LusztigAlgebraB.theta C)).prod := fun L =>
    (map_list_prod _ _).trans (congrArg List.prod List.map_map)
  have hker : ∀ x ∈ IntegrableModule.relations C n, ∀ a, ℓ (a * x) = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro a
      refine LusztigAlgebraB.induction_on C (P := fun a => ℓ (a * LusztigAlgebraB.theta C i ^
        (n i + 1)) = 0) a fun a => ?_
      induction a using LusztigFree.induction_word with
      | hw L =>
        have h := hℓ (L ++ List.replicate (n i + 1) i)
        rwa [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          List.reverse_append, List.reverse_replicate, h0, ← hw] at h
      | hadd x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_zero]
      | hsmul a x hx => rw [map_smul, smul_mul_assoc, map_smul, hx, smul_zero]
    | zero => simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc, hx]
  refine ⟨Submodule.liftQ ((IntegrableModule.relations C n).restrictScalars (RatFunc ℚ)) ℓ
    fun x hx => (congrArg ℓ (one_mul x)).symm.trans (hker x hx 1), fun L => ?_⟩
  have hL : FloerLinks.Webster.monomialVector C n L =
      Submodule.Quotient.mk ((L.reverse.map (LusztigAlgebraB.theta C)).prod) := by
    induction L using List.reverseRecOn with
    | nil => rfl
    | append_singleton L i ih =>
      rw [FloerLinks.Webster.monomialVector_concat, ih, List.reverse_concat, List.map_cons,
        List.prod_cons]
      rfl
  rw [hL]
  exact (hℓ L.reverse).trans (by rw [List.reverse_reverse])

end FurtherTheory.Webster
