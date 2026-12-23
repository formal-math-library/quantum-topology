import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Monomials

/-!
# Modules with the canonical basis as a basis

Let `K` be a module over `ℤ[T;T⁻¹]` with a basis that is indexed by the canonical basis of Lusztig's
algebra `f`. It is isomorphic to the integral form of `f`, where `q` acts on the integral form as
`T⁻¹` does on `K`. We show when this isomorphism respects a given product on `K` and that it is then
the only one with given values at the divided powers.

## Main definitions

* `basisEquiv β`: the isomorphism.

## Main results

* `basisEquiv_mul`: products of divided powers determine the product.
* `eq_basisEquiv`: uniqueness.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

open QuantumGroup LusztigAlgebraB FurtherTheorems.CanonicalBasis LaurentPolynomial

/-- The isomorphism of `ℤ[q, q⁻¹]` with `ℤ[T;T⁻¹]` that sends `q` to `T⁻¹`. -/
noncomputable def laurentInvert : laurentSubalgebra ℤ ℚ ≃+* ℤ[T;T⁻¹] :=
  KLRAlgebra.laurentEquiv.symm.trans (LaurentPolynomial.invert (R := ℤ)).toRingEquiv

/-- The Laurent polynomial that corresponds to `T^n` is `q^(-n)`. -/
theorem coe_laurentInvert_symm_T (n : ℤ) :
    ((laurentInvert.symm (T n) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = RatFunc.X ^ (-n) := by
  rw [← KLRAlgebra.coe_laurentEquiv_T]
  refine congrArg _ ((RingEquiv.symm_apply_eq _).2 ?_)
  rw [laurentInvert, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  exact ((invert_T (R := ℤ) (-n)).trans (by rw [neg_neg])).symm

variable {I : Type*} (C : CartanDatum I)

/-- The canonical basis as a basis of the integral form. -/
noncomputable def integralBasis :
    Module.Basis (canonicalBasis C) (laurentSubalgebra ℤ ℚ) (integralForm C) :=
  (Module.Basis.span (isCanonicalBasisUpToSign_canonicalBasis C).1).map (LinearEquiv.ofEq _
    (Subalgebra.toSubmodule (integralForm C))
      ((congrArg _ Subtype.range_coe).trans (isCanonicalBasisUpToSign_canonicalBasis C).2.1))

variable {C}

/-- The members of the basis of the integral form are the elements of the canonical basis. -/
theorem coe_integralBasis (b : canonicalBasis C) :
    (integralBasis C b : LusztigAlgebraB C) = b :=
  (congrArg Subtype.val (Module.Basis.map_apply _ _ _)).trans
    (Module.Basis.coe_span_apply (isCanonicalBasisUpToSign_canonicalBasis C).1 b)

variable {K : Type*} [AddCommGroup K] [Module ℤ[T;T⁻¹] K]
  (β : Module.Basis (canonicalBasis C) ℤ[T;T⁻¹] K)

/-- The isomorphism of the integral form with a module that has a basis indexed by the canonical
basis. It sends each member of the canonical basis to the basis vector with this index, and `q` acts
as `T⁻¹`. -/
noncomputable def basisEquiv : integralForm C ≃+ K :=
  (integralBasis C).repr.toAddEquiv.trans
    ((Finsupp.mapRange.addEquiv laurentInvert.toAddEquiv).trans β.repr.symm.toAddEquiv)

/-- The isomorphism is semilinear over the exchange of `q` and `T⁻¹`. -/
theorem basisEquiv_smul (a : laurentSubalgebra ℤ ℚ) (x : integralForm C) :
    basisEquiv β (a • x) = laurentInvert a • basisEquiv β x := by
  have h : Finsupp.mapRange.addEquiv (ι := canonicalBasis C) laurentInvert.toAddEquiv
      ((integralBasis C).repr (a • x)) = laurentInvert a •
        Finsupp.mapRange.addEquiv laurentInvert.toAddEquiv ((integralBasis C).repr x) := by
    ext b
    simp
  exact (congrArg β.repr.symm h).trans (map_smul β.repr.symm _ _)

/-- The element `q` acts as `T⁻¹`. -/
theorem T_smul_basisEquiv {x y : integralForm C} (h : x.1 = (RatFunc.X : RatFunc ℚ) • y.1) :
    (T 1 : ℤ[T;T⁻¹]) • basisEquiv β x = basisEquiv β y := by
  rw [← laurentInvert.apply_symm_apply (T 1), ← basisEquiv_smul]
  refine congrArg _ (Subtype.ext ?_)
  change ((laurentInvert.symm (T 1) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) • x.1 = y.1
  rw [h, coe_laurentInvert_symm_T, smul_smul, zpow_neg_one, inv_mul_cancel₀ RatFunc.X_ne_zero,
    one_smul]

/-- The isomorphism sends an element of the canonical basis to the basis vector with this index. -/
theorem basisEquiv_integralBasis (b : canonicalBasis C) :
    basisEquiv β (integralBasis C b) = β b := by
  simp [basisEquiv]

variable (C) in
/-- The products of divided powers span the integral form. -/
theorem span_range_prod_dividedPower :
    Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun l : List (I × ℕ) => (l.map (dividedPower C)).prod) = ⊤ := by
  have h := congrArg Subalgebra.toSubmodule (adjoin_range_dividedPower C)
  rw [Algebra.adjoin_eq_span, ← FreeMonoid.mrange_lift, MonoidHom.coe_mrange] at h
  exact (congrArg _ (congrArg Set.range (funext fun l => (FreeMonoid.lift_apply _ _).symm))).trans h

/-- Every member of the canonical basis occurs in a product of divided powers. -/
theorem exists_coord_prod_dividedPower_ne_zero (b : canonicalBasis C) : ∃ l : List (I × ℕ),
    (basis C).coord b ((l.map (dividedPower C)).prod : integralForm C) ≠ 0 := by
  by_contra! h
  have h₁ (x : integralForm C) : (basis C).coord b (x : LusztigAlgebraB C) = 0 := by
    induction (span_range_prod_dividedPower C).ge (show x ∈ ⊤ from trivial) using
      Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact h l
    | zero => rw [ZeroMemClass.coe_zero, map_zero]
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      change (basis C).coord b ((a : RatFunc ℚ) • (x : LusztigAlgebraB C)) = 0
      rw [map_smul, hx, smul_zero]
  refine one_ne_zero (α := RatFunc ℚ) ?_
  rw [← coord_self b, ← coe_integralBasis, h₁]

/-- The isomorphism respects a product on the module if it does so on products of divided powers. -/
theorem basisEquiv_mul {mul : K →ₗ[ℤ[T;T⁻¹]] K →ₗ[ℤ[T;T⁻¹]] K}
    (h : ∀ l l' : List (I × ℕ), basisEquiv β ((l ++ l').map (dividedPower C)).prod = mul
      (basisEquiv β (l.map (dividedPower C)).prod) (basisEquiv β (l'.map (dividedPower C)).prod))
    (x y : integralForm C) : basisEquiv β (x * y) = mul (basisEquiv β x) (basisEquiv β y) := by
  have hmem (x : integralForm C) : x ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun l : List (I × ℕ) => (l.map (dividedPower C)).prod) :=
    (span_range_prod_dividedPower C).ge trivial
  induction hmem x, hmem y using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    rw [← h, List.map_append, List.prod_append]
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x x' y hx hx' hy h h' =>
    rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, h, h']
  | add_right x y y' hx hy hy' h h' => rw [mul_add, map_add, map_add, map_add, h, h']
  | smul_left r x y hx hy h =>
    rw [smul_mul_assoc, basisEquiv_smul, basisEquiv_smul, map_smul, LinearMap.smul_apply, h]
  | smul_right r x y hx hy h =>
    rw [mul_smul_comm, basisEquiv_smul, basisEquiv_smul, map_smul, h]

/-- An additive map on the integral form for which `q` acts as `T⁻¹` is semilinear. -/
theorem map_smul_of_X_smul {Φ : integralForm C →+ K}
    (h : ∀ x y : integralForm C, x.1 = (RatFunc.X : RatFunc ℚ) • y.1 →
      (T 1 : ℤ[T;T⁻¹]) • Φ x = Φ y) (a : laurentSubalgebra ℤ ℚ) (x : integralForm C) :
    Φ (a • x) = laurentInvert a • Φ x := by
  have h1 (y : integralForm C) : Φ (laurentInvert.symm (T 1) • y) = (T 1 : ℤ[T;T⁻¹]) • Φ y := by
    refine (h _ _ ?_).symm
    change _ = _ • ((laurentInvert.symm (T 1) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) • y.1
    rw [coe_laurentInvert_symm_T, smul_smul, zpow_neg_one, mul_inv_cancel₀ RatFunc.X_ne_zero,
      one_smul]
  have h2 (n : ℤ) (y : integralForm C) :
      Φ (laurentInvert.symm (T n) • y) = (T n : ℤ[T;T⁻¹]) • Φ y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih => rw [T_add, map_mul, mul_smul, ih, h1, mul_smul]
    | pred n ih =>
      have h3 := h1 (laurentInvert.symm (T (-n - 1)) • y)
      rw [← mul_smul, ← map_mul, ← T_add, add_sub_cancel, ih] at h3
      have h4 := congrArg ((T (-1) : ℤ[T;T⁻¹]) • ·) h3
      simp only [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul] at h4
      rw [← h4, sub_eq_add_neg, add_comm]
  obtain ⟨f, rfl⟩ := laurentInvert.symm.surjective a
  rw [RingEquiv.apply_symm_apply]
  induction f using LaurentPolynomial.induction_on' generalizing x with
  | add f g hf hg => rw [map_add, add_smul, map_add, hf, hg, add_smul]
  | C_mul_T n a =>
    rw [eq_intCast LaurentPolynomial.C a, map_mul, map_intCast, mul_smul, mul_smul,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, h2]

/-- The isomorphism is the only one that respects the product and the action of `q` and has its
values at the divided powers. -/
theorem eq_basisEquiv {mul : K →ₗ[ℤ[T;T⁻¹]] K →ₗ[ℤ[T;T⁻¹]] K}
    (hmul : ∀ x y, basisEquiv β (x * y) = mul (basisEquiv β x) (basisEquiv β y))
    {Φ : integralForm C ≃+ K} (h₁ : ∀ x y, Φ (x * y) = mul (Φ x) (Φ y))
    (h₂ : ∀ x y : integralForm C, x.1 = (RatFunc.X : RatFunc ℚ) • y.1 →
      (T 1 : ℤ[T;T⁻¹]) • Φ x = Φ y)
    (h₃ : ∀ p, Φ (dividedPower C p) = basisEquiv β (dividedPower C p)) : Φ = basisEquiv β := by
  have hone : Φ 1 = basisEquiv β 1 := by
    obtain ⟨x, hx⟩ := Φ.surjective (basisEquiv β 1)
    obtain ⟨y, hy⟩ := (basisEquiv β).surjective (Φ 1)
    calc Φ 1 = mul (Φ 1) (basisEquiv β 1) := by rw [← hy, ← hmul, mul_one]
      _ = basisEquiv β 1 := by rw [← hx, ← h₁, one_mul]
  have hlist (l : List (I × ℕ)) : Φ (l.map (dividedPower C)).prod =
      basisEquiv β (l.map (dividedPower C)).prod := by
    induction l with
    | nil => exact hone
    | cons p l ih => rw [List.map_cons, List.prod_cons, h₁, hmul, h₃, ih]
  refine AddEquiv.ext fun x => ?_
  induction (span_range_prod_dividedPower C).ge (show x ∈ ⊤ from trivial) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hlist l
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [basisEquiv_smul, ← hx]
    exact map_smul_of_X_smul (Φ := Φ.toAddMonoidHom) h₂ a x

end ComparisonTheorems.GeometricCanonicalBasis
