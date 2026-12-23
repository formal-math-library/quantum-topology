/-
Ring homomorphisms out of Lusztig's integral form.
-/
import Canon.Lemmas.KLR.Gamma.BaseChange
import Canon.Lemmas.QuantumGroup.GabberKac.Main
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# Ring homomorphisms out of Lusztig's integral form

Lusztig's integral form `A_f` is generated over `ℤ[q, q⁻¹]` by the divided powers `θ_i^(n)`, and
the algebra `f` over `ℚ(q)` is presented by the quantum Serre relations (the quantum Gabber–Kac
theorem).  Consequently a family `p i n` of elements of a torsion-free `ℤ[T; T⁻¹]`-algebra `K`
that behaves like divided powers, `[n]_{T^{d_i}}! p i n = (p i 1)^n`, and satisfies the quantum
Serre relations, is the image of the divided powers under a ring homomorphism `A_f → K` that is
linear over `ℤ[T; T⁻¹] ≃ ℤ[q, q⁻¹]`.

## Main statements

* `KLRAlgebra.exists_ringHom_integralForm_of_injective`: the homomorphism, for an algebra `K`
  with a semilinear embedding into an algebra over `ℚ(q)`.
* `KLRAlgebra.exists_ringHom_integralForm_of_qSerre`: the homomorphism, for a torsion-free
  algebra `K` over `ℤ[T; T⁻¹]`.
-/

universe u

namespace KLRAlgebra

open QuantumGroup

/-- The isomorphism `ℤ[T; T⁻¹] ≃ ℤ[q, q⁻¹]` carries the quantum factorial `[n]!` at `T ^ d` to
the quantum factorial at `q ^ d`. -/
theorem coe_laurentEquiv_qFactorial (d n : ℕ) :
    ((laurentEquiv (qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ d) n) :
      laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) n := by
  rw [coe_laurentEquiv, ← map_laurentAEval_unit_T_pow]
  exact map_qFactorial _ (laurentAEval (R₀ := ℤ) (genericParameter ℚ)).toRingHom n

variable {I : Type u} (C : CartanDatum I)

/-- A family `p i n` of elements of a ring `K` with a `ℤ[T; T⁻¹]`-algebra structure and an
injective ring homomorphism `ι` into an algebra over `ℚ(q)`, semilinear over
`ℤ[T; T⁻¹] ≃ ℤ[q, q⁻¹]`, such that `[n]! p i n = (p i 1)^n` at `T ^ d_i` and the images of the
`p i 1` satisfy the quantum Serre relations: there is a ring homomorphism from Lusztig's integral
form `A_f` to `K`, linear over `ℤ[q, q⁻¹] ≃ ℤ[T; T⁻¹]`, sending `θ_i^(n)` to `p i n`. -/
theorem exists_ringHom_integralForm_of_injective {K : Type*} [Ring K]
    [Algebra (LaurentPolynomial ℤ) K] {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (ι : K →+* A)
    (hι : Function.Injective ι)
    (hsemi : ∀ (r : LaurentPolynomial ℤ) (x : K),
      ι (r • x) = ((laurentEquiv r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) • ι x)
    (p : I → ℕ → K)
    (hfac : ∀ i n, (qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ C.d i) n :
      LaurentPolynomial ℤ) • p i n = p i 1 ^ n)
    (hserre : ∀ i j, i ≠ j → qSerre (RatFunc ℚ)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j) (ι (p i 1)) (ι (p j 1)) =
        0) :
    ∃ γ : LusztigAlgebraB.integralForm C →+* K,
      (∀ (s : laurentSubalgebra ℤ ℚ) (x : LusztigAlgebraB.integralForm C),
        γ (s • x) = laurentEquiv.symm s • γ x) ∧
      ∀ (i : I) (n : ℕ) (x : LusztigAlgebraB.integralForm C),
        (x : LusztigAlgebraB C) = dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n → γ x = p i n := by
  obtain ⟨φ, hφ, -⟩ := LusztigAlgebraB.existsUnique_algHom_of_qSerre C (fun i => ι (p i 1)) hserre
  -- the images of the divided powers
  have hdp : ∀ i n, φ (dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) n) = ι (p i n) := by
    intro i n
    rw [map_dividedPower, hφ]
    refine (eq_dividedPower_of_qFactorial_smul_eq _ _
      (qFactorial_X_pow_ne_zero (C.d_pos i) n).isUnit ?_).symm
    rw [← coe_laurentEquiv_qFactorial, ← hsemi, hfac, map_pow]
  -- the image of the integral form lies in the image of `ι`
  have hrange : ∀ x ∈ LusztigAlgebraB.integralForm C, φ x ∈ ι.range := by
    intro x hx
    refine Algebra.adjoin_induction (p := fun x _ => φ x ∈ ι.range) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨i, n, rfl⟩
      exact ⟨p i n, (hdp i n).symm⟩
    · intro s
      refine ⟨laurentEquiv.symm s • 1, ?_⟩
      rw [hsemi, RingEquiv.apply_symm_apply, map_one]
      change (s : RatFunc ℚ) • (1 : A) = φ (algebraMap (RatFunc ℚ) _ (s : RatFunc ℚ))
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy
      rw [map_add]
      exact ι.range.add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact ι.range.mul_mem hx hy
  -- the inverse of `ι` on its image
  obtain ⟨e, he⟩ : ∃ e : K ≃+* ι.range, ∀ k, ((e k : ι.range) : A) = ι k :=
    ⟨RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b h => hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : LusztigAlgebraB.integralForm C →+* ι.range,
      ∀ x, ((ψ x : ι.range) : A) = φ x :=
    ⟨((φ : LusztigAlgebraB C →+* A).comp
      ((LusztigAlgebraB.integralForm C).val : _ →+* LusztigAlgebraB C)).codRestrict ι.range
        fun x => hrange x x.2, fun _ => rfl⟩
  have hγ : ∀ x : LusztigAlgebraB.integralForm C,
      ι ((e.symm : ι.range →+* K).comp ψ x) = φ x := by
    intro x
    rw [← hψ, ← he]
    exact congrArg Subtype.val (e.apply_symm_apply (ψ x))
  refine ⟨(e.symm : ι.range →+* K).comp ψ, fun s x => hι ?_, fun i n x hx => hι ?_⟩
  · rw [hγ, hsemi, hγ, RingEquiv.apply_symm_apply]
    change φ ((s : RatFunc ℚ) • (x : LusztigAlgebraB C)) = _
    rw [map_smul]
  · rw [hγ, hx, hdp]

/-- A torsion-free algebra `K` over `ℤ[T; T⁻¹]` with elements `p i n` such that
`[n]! p i n = (p i 1)^n` at `T ^ d_i` and the `p i 1` satisfy the quantum Serre relations
receives Lusztig's integral form `A_f`: there is a ring homomorphism `A_f → K`, linear over
`ℤ[q, q⁻¹] ≃ ℤ[T; T⁻¹]`, sending the divided power `θ_i^(n)` to `p i n`. -/
theorem exists_ringHom_integralForm_of_qSerre {K : Type*} [Ring K]
    [Algebra (LaurentPolynomial ℤ) K]
    (htf : ∀ (r : LaurentPolynomial ℤ) (x : K), r ≠ 0 → r • x = 0 → x = 0)
    (p : I → ℕ → K)
    (hfac : ∀ i n, (qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ C.d i) n :
      LaurentPolynomial ℤ) • p i n = p i 1 ^ n)
    (hserre : ∀ i j, i ≠ j → qSerre (LaurentPolynomial ℤ)
      ((LaurentPolynomial.isUnit_T 1).unit ^ C.d i) (C.serreExp i j) (p i 1) (p j 1) = 0) :
    ∃ γ : LusztigAlgebraB.integralForm C →+* K,
      (∀ (s : laurentSubalgebra ℤ ℚ) (x : LusztigAlgebraB.integralForm C),
        γ (s • x) = laurentEquiv.symm s • γ x) ∧
      ∀ (i : I) (n : ℕ) (x : LusztigAlgebraB.integralForm C),
        (x : LusztigAlgebraB C) = dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n → γ x = p i n := by
  obtain ⟨A, _, _, ι, hι, hsemi⟩ := exists_ratFunc_algebra_of_torsionFree htf
  refine exists_ringHom_integralForm_of_injective C ι hι hsemi p hfac fun i j hij => ?_
  rw [← map_qSerre_of_laurentEquiv_smul ι hsemi, hserre i j hij, map_zero]

end KLRAlgebra
