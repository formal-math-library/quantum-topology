import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# Constant systems of rank one

## Main definitions

* `WebsterWilliamson.Adic.rankOneSystem S F u`: the constant `ℓ`-adic sheaf of rank one on which
  the geometric Frobenius automorphism acts by the unit `u`.

## Main results

* `WebsterWilliamson.Adic.constructibleComplex_rankOneSystem`: it is constructible.
-/

open CategoryTheory DerivedCategory Opposite WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

/-- If the number `ℓ` kills an element of `R / ℓ ^ (m + 1)`, then the element vanishes in
`R / ℓ ^ m`. -/
theorem map_eq_zero_of_nsmul_eq_zero {R : Type} [CommRing R] [IsDomain R] [CharZero R] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) (m : ℕ) {x : (adicQuotients ℓ R).obj (op (m + 1))} (hx : ℓ • x = 0) :
    (adicQuotients ℓ R).map (homOfLE m.le_succ).op x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(ℓ : R)} ^ (m + 1)) x
  have h : (ℓ : R) * a ∈ Ideal.span {(ℓ : R)} ^ (m + 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul]
    exact hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ'] at h
  have h' : a ∈ Ideal.span {(ℓ : R)} ^ m := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 hℓ)).1 h
  exact Ideal.Quotient.eq_zero_iff_mem.2 h'

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} (u : (IntegerRing E)ˣ)

/-- The constant `ℓ`-adic sheaf of rank one on which the geometric Frobenius automorphism acts by
the unit `u`. -/
def rankOneSystem : ModuleSystem S F E :=
  ⟨Weil.constantSystem S F (scalarAut (adicQuotients ℓ (IntegerRing E)) u), fun m ↦
    (Weil.constantSheaf S F _).nsmul_id_obj_eq_zero (smul_id_ringModIdeals ℓ m)⟩

theorem isTorsionFree_rankOneSystem : IsTorsionFree (rankOneSystem S F u) :=
  fun m p (s : LocallyConstant (PrimeSpectrum p.unop.ring) _) hs ↦ LocallyConstant.ext fun P ↦
    map_eq_zero_of_nsmul_eq_zero (Fact.out : ℓ.Prime).ne_zero m (x := s P)
      (DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum p.unop.ring) _) hs P)

variable [FiniteDimensional ℚ_[ℓ] E]

theorem isConstructible_rankOneSystem :
    Weil.IsConstructible ℓ (rankOneSystem S F u).obj.obj.a :=
  Weil.isConstructible_comp_constantSheaf S F (finite_quotient_span_pow ℓ (IntegerRing E))
    (fun m ↦ (surjective_quotients ℓ m.le_succ).1) fun m ↦ (surjective_quotients ℓ m.le_succ).2

variable [S.IsAlgebraic] [NeZero (ℓ : k)]

theorem constructibleComplex_rankOneSystem :
    constructibleComplex S F E ((Plus.singleFunctor _ 0).obj (rankOneSystem S F u)) :=
  ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _
    ⟨isConstructible_rankOneSystem S F u, isTorsionFree_rankOneSystem S F u⟩)

end WebsterWilliamson.Adic
