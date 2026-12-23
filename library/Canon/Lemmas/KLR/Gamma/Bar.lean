/-
The homomorphism `γ` of Khovanov and Lauda and the bar involutions.
-/
import Canon.Lemmas.KLR.Gamma.Semilinear
import Canon.Lemmas.KLR.K0.Bar
import Canon.Lemmas.QuantumGroup.LusztigIntegralWords

/-!
# The homomorphism `γ` and the bar involutions

Let `G` be a graph on `I` and `k` a field.  Lusztig's algebra `f` of the graph has the bar
involution, the ring automorphism that fixes the generators `θ_i` and sends `q` to `q⁻¹`; it
preserves the integral form `A_f`.  The Grothendieck ring `K₀(R)` of the algebras `R(ν)` of the
graph has the bar involution induced by the duality of graded projective modules, which is
antilinear for the shift of the grading.  A ring homomorphism `γ : A_f → K₀(R)` with the property
`KLRAlgebra.IsGamma G k γ` that is semilinear for the identification of `ℤ[q, q⁻¹]` with
`ℤ[T; T⁻¹]` intertwines the two involutions: both fix the products of divided powers and their
classes, and these span `A_f` over `ℤ[q, q⁻¹]`.

## Main results

* `KLRAlgebra.ratFuncBar_laurentAEval`, `KLRAlgebra.laurentEquiv_symm_ratFuncBar`: the bar
  involution of `ℤ[q, q⁻¹]` is the substitution `T ↦ T⁻¹` of `ℤ[T; T⁻¹]`.
* `KLRAlgebra.K0.bar_smul`: the bar involution of `K₀(R)` is semilinear for `T ↦ T⁻¹`.
* `KLRAlgebra.IsGamma.bar_eq`: `γ (bar x) = bar (γ x)` for `x` in `A_f`.
-/

universe u v

open scoped DirectSum

namespace KLRAlgebra

open QuantumGroup

/-- The bar involution of `ℚ(q)` on the values at `q` of the Laurent polynomials over `ℤ`: it is
the substitution `T ↦ T⁻¹`. -/
theorem ratFuncBar_laurentAEval (f : LaurentPolynomial ℤ) :
    ratFuncBar (laurentAEval (genericParameter ℚ) f) =
      laurentAEval (genericParameter ℚ) (LaurentPolynomial.invert f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | C_mul_T n a =>
    simp only [map_mul, LaurentPolynomial.invert_T, laurentAEval_T, eq_intCast, map_intCast,
      Units.val_zpow_eq_zpow_val]
    congr 1
    exact ratFuncBar_X_zpow n

/-- The bar involution of `ℤ[q, q⁻¹]` corresponds to the substitution `T ↦ T⁻¹` of
`ℤ[T; T⁻¹]`. -/
theorem laurentEquiv_symm_ratFuncBar (s : laurentSubalgebra ℤ ℚ)
    (hs : ratFuncBar (s : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ) :
    laurentEquiv.symm ⟨ratFuncBar (s : RatFunc ℚ), hs⟩ =
      LaurentPolynomial.invert (laurentEquiv.symm s) := by
  apply laurentEquiv.injective
  rw [RingEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_laurentEquiv, ← ratFuncBar_laurentAEval, ← coe_laurentEquiv,
    RingEquiv.apply_symm_apply]

section Bar

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [Fact (∀ i j, c i j = c j i)]

/-- The bar involution of `K₀(R)` is semilinear for the substitution `T ↦ T⁻¹`:
`bar (f x) = f(T⁻¹) bar x`. -/
theorem K0.bar_smul (f : LaurentPolynomial ℤ) (x : ⨁ ν, K₀ c Q ν) :
    K0.bar c Q (f • x) = LaurentPolynomial.invert f • K0.bar c Q x := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    have h : ∀ m : ℤ, (LaurentPolynomial.C a * LaurentPolynomial.T m : LaurentPolynomial ℤ) =
        a • LaurentPolynomial.T m := fun m => by
      rw [zsmul_eq_mul]
      rfl
    rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, h, h, smul_assoc,
      smul_assoc, map_zsmul, K0.bar_T_smul]

end Bar

/-- The bar involution of `f` fixes the products of divided powers. -/
theorem bar_prod_dividedPower {I : Type u} (C : CartanDatum I) (w : List (I × ℕ)) :
    LusztigAlgebraB.bar C (w.map fun p => dividedPowerB (genericParameter ℚ ^ C.d p.1)
      (LusztigAlgebraB.theta C p.1) p.2).prod =
    (w.map fun p => dividedPowerB (genericParameter ℚ ^ C.d p.1)
      (LusztigAlgebraB.theta C p.1) p.2).prod := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, map_one]
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih]
    congr 1
    exact LusztigAlgebraB.bar_dividedPower_theta C p.1 p.2

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- A homomorphism `γ : A_f → K₀(R)` with the property `IsGamma` that is semilinear for the
identification of `ℤ[q, q⁻¹]` with `ℤ[T; T⁻¹]` takes the bar involution of `A_f` to the bar
involution of `K₀(R)`: for `x` in `A_f` the element `bar x` of `f` lies in `A_f`, and
`γ (bar x) = bar (γ x)`. -/
theorem IsGamma.bar_eq_of_map_smul
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν}
    (hγ : IsGamma G k γ)
    (hsemi : ∀ (s : laurentSubalgebra ℤ ℚ) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)),
      γ (s • x) = laurentEquiv.symm s • γ x)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G)) :
    ∃ y : LusztigAlgebraB.integralForm (graphCartanDatum G),
      (y : LusztigAlgebraB (graphCartanDatum G)) =
        LusztigAlgebraB.bar (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) ∧
      γ y = K0.bar (graphForm G) (graphDatum G) (γ x) := by
  have key : ∀ z ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun w : List (I × ℕ) => (w.map fun p =>
        dividedPowerB (genericParameter ℚ ^ (graphCartanDatum G).d p.1)
          (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod),
      ∃ (hz : z ∈ LusztigAlgebraB.integralForm (graphCartanDatum G))
        (y : LusztigAlgebraB.integralForm (graphCartanDatum G)),
        (y : LusztigAlgebraB (graphCartanDatum G)) = LusztigAlgebraB.bar (graphCartanDatum G) z ∧
        γ y = K0.bar (graphForm G) (graphDatum G) (γ ⟨z, hz⟩) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      have hmem : (w.map fun p =>
          dividedPowerB (genericParameter ℚ ^ (graphCartanDatum G).d p.1)
            (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod ∈
          LusztigAlgebraB.integralForm (graphCartanDatum G) := by
        refine list_prod_mem fun y hy => ?_
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
        exact Algebra.subset_adjoin ⟨p.1, p.2, rfl⟩
      refine ⟨hmem, ⟨_, hmem⟩, (bar_prod_dividedPower (graphCartanDatum G) w).symm, ?_⟩
      have hw : γ ⟨_, hmem⟩ = K0.divClass (graphForm G) (graphDatum G) w := by
        refine hγ.2 w _ ?_
        show (w.map fun p => dividedPowerB (genericParameter ℚ ^ 1)
          (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod = _
        simp only [pow_one]
      rw [hw, K0.bar_divClass_graph]
    | zero =>
      refine ⟨zero_mem _, 0, ?_, ?_⟩
      · rw [ZeroMemClass.coe_zero, map_zero]
      · have h0 : (⟨0, zero_mem _⟩ : LusztigAlgebraB.integralForm (graphCartanDatum G)) = 0 := rfl
        rw [h0, map_zero, map_zero]
    | add a b _ _ iha ihb =>
      obtain ⟨ha, ya, hya, hγa⟩ := iha
      obtain ⟨hb, yb, hyb, hγb⟩ := ihb
      refine ⟨add_mem ha hb, ya + yb, ?_, ?_⟩
      · rw [AddMemClass.coe_add, hya, hyb, map_add]
      · have hab : (⟨a + b, add_mem ha hb⟩ : LusztigAlgebraB.integralForm (graphCartanDatum G)) =
            ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [hab, map_add, map_add, map_add, hγa, hγb]
    | smul s a _ iha =>
      obtain ⟨ha, ya, hya, hγa⟩ := iha
      have hs : ratFuncBar (s : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
        ratFuncBar_mem_laurentSubalgebra_int s.2
      refine ⟨Subalgebra.smul_mem _ ha s,
        (⟨ratFuncBar (s : RatFunc ℚ), hs⟩ : laurentSubalgebra ℤ ℚ) • ya, ?_, ?_⟩
      · show ratFuncBar (s : RatFunc ℚ) • (ya : LusztigAlgebraB (graphCartanDatum G)) = _
        rw [hya]
        exact (LusztigAlgebraB.bar_smul (graphCartanDatum G) (s : RatFunc ℚ) a).symm
      · have hsa : (⟨s • a, Subalgebra.smul_mem _ ha s⟩ :
            LusztigAlgebraB.integralForm (graphCartanDatum G)) = s • ⟨a, ha⟩ := rfl
        rw [hsa, hsemi, hsemi, hγa, K0.bar_smul, laurentEquiv_symm_ratFuncBar]
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Subalgebra.toSubmodule (LusztigAlgebraB.integralForm (graphCartanDatum G)) := hx
  rw [LusztigAlgebraB.integralForm_toSubmodule_eq_span] at hx'
  obtain ⟨_, y, hy, hγy⟩ := key x hx'
  exact ⟨y, hy, hγy⟩

/-- **Khovanov–Lauda, Proposition 3.4 (bar involutions).** The homomorphism `γ : A_f → K₀(R)`
takes the bar involution of `A_f` to the bar involution of `K₀(R)`: for `x` in `A_f` the element
`bar x` of `f` lies in `A_f`, and `γ (bar x) = bar (γ x)`. -/
theorem IsGamma.bar_eq
    {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν}
    (hγ : IsGamma G k γ) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)) :
    ∃ y : LusztigAlgebraB.integralForm (graphCartanDatum G),
      (y : LusztigAlgebraB (graphCartanDatum G)) =
        LusztigAlgebraB.bar (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) ∧
      γ y = K0.bar (graphForm G) (graphDatum G) (γ x) :=
  hγ.bar_eq_of_map_smul G k (hγ.map_smul G k) x

end KLRAlgebra
