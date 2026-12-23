/-
Base change of a torsion-free algebra over `ℤ[T; T⁻¹]` to the field `ℚ(q)`.
-/
import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral

/-!
# Base change from `ℤ[T; T⁻¹]` to `ℚ(q)`

The Grothendieck ring `K₀(R)` of the algebras `R(ν)` is an algebra over the ring `ℤ[T; T⁻¹]` of
Laurent polynomials, while Lusztig's algebra `f` lives over the field `ℚ(q)`.  To map `f` to
`K₀(R)` one passes to `ℚ(q) ⊗ K₀(R)`, in which `K₀(R)` embeds when it has no torsion.  This file
does this for any torsion-free ring `K` over `ℤ[T; T⁻¹]`.

## Main results

* `KLRAlgebra.exists_coe_laurentEquiv_div`: `ℚ(q)` is the field of fractions of `ℤ[q, q⁻¹]`.
* `KLRAlgebra.exists_ratFunc_algebra_of_torsionFree`: a torsion-free ring over `ℤ[T; T⁻¹]`
  embeds in an algebra over `ℚ(q)`, semilinearly for the evaluation `T ↦ q`.
* `KLRAlgebra.coe_laurentEquiv_qBinomial`: the evaluation `T ↦ q` carries Gaussian binomial
  coefficients at `T ^ d` to those at `q ^ d`.
* `KLRAlgebra.map_qSerre_of_laurentEquiv_smul`: a ring homomorphism that is semilinear for the
  evaluation `T ↦ q` carries quantum Serre elements to quantum Serre elements.
-/

open scoped TensorProduct

namespace KLRAlgebra

open QuantumGroup

/-- The image in `ℚ(q)` of a polynomial with integer coefficients. -/
theorem coe_laurentEquiv_toLaurent (p : Polynomial ℤ) :
    ((laurentEquiv (Polynomial.toLaurent p) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  rw [coe_laurentEquiv]
  change LaurentPolynomial.eval₂ _ _ _ = _
  rw [LaurentPolynomial.eval₂_toLaurent]
  have h : (Polynomial.eval₂RingHom (algebraMap ℤ (RatFunc ℚ)) (RatFunc.X : RatFunc ℚ)) =
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    refine Polynomial.ringHom_ext (fun n => ?_) ?_
    · simp
    · simp
  exact congrArg (fun f : Polynomial ℤ →+* RatFunc ℚ => f p) h

/-- The image in `ℚ(q)` of a constant Laurent polynomial. -/
theorem coe_laurentEquiv_C (n : ℤ) :
    ((laurentEquiv (LaurentPolynomial.C n) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = n := by
  rw [coe_laurentEquiv, laurentAEval_C]
  simp

/-- Evaluation at `q` is injective on Laurent polynomials with integer coefficients. -/
theorem coe_laurentEquiv_eq_zero_iff (r : LaurentPolynomial ℤ) :
    ((laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = 0 ↔ r = 0 := by
  rw [← ZeroMemClass.coe_zero (laurentSubalgebra ℤ ℚ), Subtype.coe_inj,
    map_eq_zero_iff _ laurentEquiv.injective]

/-- The field `ℚ(q)` is the field of fractions of `ℤ[q, q⁻¹]`: every rational function is a
quotient of two Laurent polynomials with integer coefficients. -/
theorem exists_coe_laurentEquiv_div (z : RatFunc ℚ) :
    ∃ x y : LaurentPolynomial ℤ,
      z = ((laurentEquiv x : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) /
        ((laurentEquiv y : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) := by
  have key : ∀ p : Polynomial ℚ, ∃ (b : ℤ) (p' : Polynomial ℤ), b ≠ 0 ∧
      ((laurentEquiv (Polynomial.toLaurent p') : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
        (b : RatFunc ℚ) * algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
    intro p
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
    refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors ℤ) p,
      nonZeroDivisors.ne_zero hb, ?_⟩
    rw [coe_laurentEquiv_toLaurent]
    have h' : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p).map
        (Int.castRingHom ℚ) = b • p := h
    rw [h', zsmul_eq_mul, map_mul, map_intCast]
  obtain ⟨p, s, hs⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (Polynomial ℚ)) z
  obtain ⟨b, p', hb, hp'⟩ := key p
  obtain ⟨c, s', hc, hs'⟩ := key s
  refine ⟨LaurentPolynomial.C c * Polynomial.toLaurent p',
    LaurentPolynomial.C b * Polynomial.toLaurent s', ?_⟩
  have hs0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero s.2)
  have hb' : (b : RatFunc ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hc' : (c : RatFunc ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [← hs, IsFractionRing.mk'_eq_div, map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
    hp', hs', coe_laurentEquiv_C, coe_laurentEquiv_C]
  field_simp


/-- Evaluation at `q` carries the unit `T ^ d` of `ℤ[T; T⁻¹]` to the unit `q ^ d` of `ℚ(q)`. -/
theorem map_laurentAEval_unit_T_pow (d : ℕ) :
    Units.map ((laurentAEval (R₀ := ℤ) (genericParameter ℚ)).toRingHom :
        LaurentPolynomial ℤ →* RatFunc ℚ) ((LaurentPolynomial.isUnit_T 1).unit ^ d) =
      Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d := by
  rw [map_pow]
  congr 1
  refine Units.ext ?_
  change laurentAEval (R₀ := ℤ) (genericParameter ℚ) (LaurentPolynomial.T 1) = RatFunc.X
  rw [laurentAEval_T, zpow_one]
  rfl

/-- The value at `q` of the Gaussian binomial coefficient at `T ^ d`. -/
theorem coe_laurentEquiv_qBinomial (d n l : ℕ) :
    ((laurentEquiv (qBinomial ((LaurentPolynomial.isUnit_T 1).unit ^ d) n l) :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) n l := by
  rw [coe_laurentEquiv, ← map_laurentAEval_unit_T_pow]
  exact map_qBinomial _ (laurentAEval (R₀ := ℤ) (genericParameter ℚ)).toRingHom n l

/-- A ring homomorphism from an algebra over `ℤ[T; T⁻¹]` to an algebra over `ℚ(q)` that turns
the action of a Laurent polynomial into the action of its value at `q` carries the quantum Serre
elements at `T ^ d` to the quantum Serre elements at `q ^ d`. -/
theorem map_qSerre_of_laurentEquiv_smul {K A : Type*} [Ring K] [Algebra (LaurentPolynomial ℤ) K]
    [Ring A] [Algebra (RatFunc ℚ) A] (j : K →+* A)
    (hj : ∀ (r : LaurentPolynomial ℤ) (x : K),
      j (r • x) = ((laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) • j x)
    (d n : ℕ) (x y : K) :
    j (qSerre (LaurentPolynomial ℤ) ((LaurentPolynomial.isUnit_T 1).unit ^ d) n x y) =
      qSerre (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) n (j x)
        (j y) := by
  unfold qSerre
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hj, map_mul, map_pow, map_neg, map_one, Subalgebra.coe_mul, Subalgebra.coe_pow,
    NegMemClass.coe_neg, OneMemClass.coe_one, coe_laurentEquiv_qBinomial, map_mul, map_mul,
    map_pow, map_pow]

universe w

/-- **Base change to `ℚ(q)`.**  A ring `K` that is a torsion-free algebra over the ring
`ℤ[T; T⁻¹]` of Laurent polynomials embeds in an algebra over the field `ℚ(q)`, the embedding
turning the action of a Laurent polynomial into the action of its value at `q`. -/
theorem exists_ratFunc_algebra_of_torsionFree {K : Type w} [Ring K]
    [Algebra (LaurentPolynomial ℤ) K]
    (htf : ∀ (r : LaurentPolynomial ℤ) (x : K), r ≠ 0 → r • x = 0 → x = 0) :
    ∃ (A : Type w) (_ : Ring A) (_ : Algebra (RatFunc ℚ) A) (j : K →+* A),
      Function.Injective j ∧ ∀ (r : LaurentPolynomial ℤ) (x : K),
        j (r • x) = ((laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) • j x := by
  let _ : Algebra (LaurentPolynomial ℤ) (RatFunc ℚ) :=
    (laurentAEval (R₀ := ℤ) (genericParameter ℚ)).toRingHom.toAlgebra
  have hmap : ∀ r : LaurentPolynomial ℤ, algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) r =
      ((laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) := fun _ => rfl
  have : FaithfulSMul (LaurentPolynomial ℤ) (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      ((injective_iff_map_eq_zero _).mpr fun r hr => (coe_laurentEquiv_eq_zero_iff r).mp hr)
  have : IsFractionRing (LaurentPolynomial ℤ) (RatFunc ℚ) :=
    IsFractionRing.of_field _ _ exists_coe_laurentEquiv_div
  refine ⟨RatFunc ℚ ⊗[LaurentPolynomial ℤ] K, inferInstance, inferInstance,
    (Algebra.TensorProduct.includeRight :
      K →ₐ[LaurentPolynomial ℤ] RatFunc ℚ ⊗[LaurentPolynomial ℤ] K).toRingHom, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ) K 1 x = 0 := hx
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (LaurentPolynomial ℤ))
      (TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ) K 1)).mp hx'
    exact htf s x (nonZeroDivisors.ne_zero s.2) hs
  · intro r x
    change (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] (r • x) =
      _ • ((1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] x)
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← hmap,
      Algebra.smul_def, mul_one, smul_eq_mul, mul_one]

end KLRAlgebra
