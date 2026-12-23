import Canon.Homfly.HalfPowerExpansion
import Canon.Soergel.Singular.Hochschild
import Canon.Soergel.Singular.Hochschild.EulerSeries

/-!
# The Euler series of the second page of a coloured diagram

The second page of a weight filtration for a coloured diagram is coloured homology after a change of
the indices. The graded Euler characteristics then differ by a sign and a monomial, and so do their
images under a substitution of monomials.

## Main results

* `Homfly.IsMonomialSubstitution.single_mul`
* `FurtherNotions.WebsterWilliamson.isEulerSeries_of_page_equiv`
-/

open LaurentPolynomial Soergel.Singular WebsterWilliamson

noncomputable section

/-- **Substitution of monomials** in a series times a signed monomial. -/
theorem Homfly.IsMonomialSubstitution.single_mul {σ τ : ℤˣ × ℤ × ℤ}
    {χ : LaurentSeries (LaurentPolynomial ℤ)} {S : LaurentSeries (RatFunc ℚ)}
    (h : IsMonomialSubstitution σ τ χ S) (ε : ℤˣ) (j k : ℤ) :
    IsMonomialSubstitution σ τ (HahnSeries.single j ((ε : ℤ) • T k) * χ)
      (HahnSeries.single (σ.2.2 * j + τ.2.2 * k)
        ((((ε * (σ.1 ^ j * τ.1 ^ k) : ℤˣ) : ℤ) : RatFunc ℚ) *
          RatFunc.X ^ (σ.2.1 * j + τ.2.1 * k)) * S) := by
  let φ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.addRight (j, k)
  have hc (x : ℤ × ℤ) : ((HahnSeries.single j ((ε : ℤ) • T k) * χ).coeff (φ x).1).coeff (φ x).2 =
      ε * (χ.coeff x.1).coeff x.2 := by
    rw [show (φ x).1 = x.1 + j from rfl, HahnSeries.coeff_single_mul_add, smul_mul_assoc,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T, AddMonoidAlgebra.coeff_single_mul_apply,
      show -k + (φ x).2 = x.2 from neg_add_cancel_comm_assoc _ _, one_mul, smul_eq_mul]
  intro e
  have he (x : ℤ × ℤ) : σ.2.2 * (φ x).1 + τ.2.2 * (φ x).2 = e ↔
      σ.2.2 * x.1 + τ.2.2 * x.2 = e - (σ.2.2 * j + τ.2.2 * k) := by
    simp only [φ, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add]
    constructor <;> intro h <;> linarith
  obtain ⟨h₁, h₂⟩ := h (e - (σ.2.2 * j + τ.2.2 * k))
  refine ⟨(h₁.image φ).subset fun p hp ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective p
    exact ⟨x, ⟨(he x).1 hp.1, fun hx ↦ hp.2 ((hc x).trans (by rw [hx, mul_zero]))⟩, rfl⟩
  have hr : (((ε * (σ.1 ^ j * τ.1 ^ k) : ℤˣ) : ℤ) : RatFunc ℚ) *
      RatFunc.X ^ (σ.2.1 * j + τ.2.1 * k) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) (zpow_ne_zero _ RatFunc.X_ne_zero)
  rw [HahnSeries.coeff_single_mul, h₂]
  refine .trans ?_ (finsum_comp_equiv φ)
  refine ((AddMonoidHom.mulLeft _).map_finsum_of_injective (mul_right_injective₀ hr) _).trans
    (finsum_congr fun x ↦ ((AddMonoidHom.mulLeft _).map_finsum_of_injective
      (mul_right_injective₀ hr) _).trans (finsum_congr_Prop (propext (he x).symm) fun _ ↦ ?_))
  rw [hc x]
  simp only [φ, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, AddMonoidHom.coe_mulLeft, mul_add,
    zpow_add, zpow_add₀ (RatFunc.X_ne_zero (K := ℚ)), Units.val_mul, Int.cast_mul]
  ring

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {h : endColours w μ = μ}
  {Fq F : Type} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F] [IsAlgClosure Fq F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : Fq)] {S : QuotientStack Fq} [S.IsAlgebraic]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : Adic.RationalComplex S F E} {W : Adic.PureFiltration K}

/-- **The Euler series of the second page**, if this page is coloured homology. -/
theorem isEulerSeries_of_page_equiv {a b c : ℤ} (e : ∀ j k l, Nonempty (W.page 2 j k l
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ w h (a - l) (b + j - k) (c - k)))
    {χ : LaurentSeries (LaurentPolynomial ℤ)}
    (hχ : IsColouredEulerSeries (AlgebraicClosure ℚ_[ℓ]) μ w h χ) :
    W.IsEulerSeries (HahnSeries.single (c - b) ((a.negOnePow : ℤ) • T c) * χ) := by
  obtain ⟨h₁, ⟨j₀, h₂⟩, h₃, h₄⟩ := hχ
  let φ : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.prodComm ℤ ℤ).trans
    ((Equiv.subLeft a).prodCongr (Equiv.subRight c))
  have e' (j : ℤ) (p : ℤ × ℤ) : Nonempty (W.page 2 j p.1 p.2
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]] colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ w h (φ p).1
        (j - (c - b) - (φ p).2) (-(φ p).2)) := by
    have h := e j p.1 p.2
    rwa [show b + j - p.1 = j - (c - b) - (φ p).2 by simp [φ]; ring,
      show c - p.1 = -(φ p).2 by simp [φ]] at h
  refine ⟨fun j k l ↦ ?_, fun j ↦ ?_, ⟨j₀ + (c - b), fun j hj k l ↦ ?_⟩, fun j ↦ ?_⟩
  · have := h₁ (φ (k, l)).1 (j - (c - b) - (φ (k, l)).2) (-(φ (k, l)).2)
    exact .equiv (e' j (k, l)).some.symm
  · refine ((h₃ (j - (c - b))).preimage φ.injective.injOn).subset fun p hp ↦ ?_
    have : Nontrivial (W.page 2 j p.1 p.2) := hp
    exact (e' j p).some.symm.toEquiv.nontrivial
  · have := h₂ (j - (c - b)) (by lia) (φ (k, l)).1 (φ (k, l)).2
    exact (e' j (k, l)).some.toEquiv.subsingleton
  · rw [HahnSeries.coeff_single_mul, h₄, ← finsum_comp_equiv φ]
    refine ((AddMonoidHom.mulLeft _).map_finsum_of_injective
      ((isUnit_T c).smul a.negOnePow).mul_right_injective _).trans (finsum_congr fun p ↦ ?_)
    rw [← (e' j p).some.finrank_eq, AddMonoidHom.coe_mulLeft, Units.smul_def, smul_mul_smul_comm,
      ← T_add, show c + (φ p).2 = p.1 by simp [φ], ← mul_assoc, ← Units.val_mul,
      ← Int.negOnePow_add, (Int.negOnePow_eq_iff _ _).2 (?_ : Even (a + (φ p).1 - p.2))]
    exact ⟨a - p.2, by simp [φ]; ring⟩

end FurtherNotions.WebsterWilliamson
