import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.TensorProduct

/-!
# Open and closed subsets come from a finite level

An integral algebra `V` over a ring `A` is the union of its finite subalgebras `A'`. An open and
closed subset of a base change of `Spec V` comes from the base change of `Spec A'` for some `A'`.
If `A` is a noetherian domain and `V` its integral closure in an algebraic extension of the field of
fractions, then `A'` may be chosen generically étale over `A`.

## Main results

* `exists_finset_mem_iff`: open and closed subsets come from a finitely generated subalgebra.
* `exists_etale_away`: finite extensions of domains with separable elements are generically étale.
-/

universe u

open TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {A V B : Type*} [CommRing A] [CommRing V] [CommRing B] [Algebra A V] [Algebra A B]

/-- The Frobenius homomorphism of an algebra over a domain of characteristic exponent `p` is
additive. -/
theorem sum_pow_expChar_pow {R ι : Type*} [CommRing R] [Algebra A R] (p n : ℕ) [hp : ExpChar A p]
    (s : Finset ι) (f : ι → R) : (∑ i ∈ s, f i) ^ p ^ n = ∑ i ∈ s, f i ^ p ^ n := by
  obtain h | h := subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  cases hp with
  | zero => simp
  | prime hp =>
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
      rw [← map_natCast (algebraMap A R), CharP.cast_eq_zero, map_zero]
    have := ExpChar.prime (R := R) hp
    exact sum_pow_char_pow _ _ _ _

/-- An open and closed subset of the spectrum of `B ⊗[A] V` comes from a finitely generated
subalgebra of `V`. The generators may be replaced by their powers with exponents a power of the
characteristic exponent. -/
theorem exists_finset_mem_iff (p : ℕ) [ExpChar A p] {D : Set (PrimeSpectrum (B ⊗[A] V))}
    (hD : IsClopen D) : ∃ S : Finset V, ∀ (n : ℕ) (A' : Subalgebra A V),
      (∀ s ∈ S, s ^ p ^ n ∈ A') → ∀ y y' : PrimeSpectrum (B ⊗[A] V),
        y.comap (Algebra.TensorProduct.map (.id A B) A'.val).toRingHom =
          y'.comap (Algebra.TensorProduct.map (.id A B) A'.val).toRingHom → (y ∈ D ↔ y' ∈ D) := by
  classical
  obtain ⟨ε, ε', h₁, h₂, rfl⟩ := PrimeSpectrum.isClopen_iff_mul_add.1 hD
  have hε : IsIdempotentElem ε := (IsIdempotentElem.of_mul_add h₁ h₂).1
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset ε
  refine ⟨t.image Prod.snd, fun n A' hA y y' hy ↦ ?_⟩
  have hp : p ^ n ≠ 0 := pow_ne_zero _ (expChar_pos A p).ne'
  let a : B ⊗[A] A' :=
    ∑ i : t, (i.1.1 ^ p ^ n) ⊗ₜ ⟨i.1.2 ^ p ^ n, hA _ (Finset.mem_image_of_mem _ i.2)⟩
  have ha : Algebra.TensorProduct.map (.id A B) A'.val a = ε := by
    rw [map_sum, ← hε.pow_eq hp, ht, sum_pow_expChar_pow (A := A)]
    simpa using Finset.sum_coe_sort t fun i ↦ (i.1 ⊗ₜ[A] i.2) ^ p ^ n
  have h (z : PrimeSpectrum (B ⊗[A] V)) : z ∈ (PrimeSpectrum.basicOpen ε : Set _) ↔
      a ∉ (z.comap (Algebra.TensorProduct.map (.id A B) A'.val).toRingHom).asIdeal := by
    rw [← ha]
    rfl
  rw [h, h, hy]

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

/-- Finitely many elements of an algebraic extension have powers in the separable closure. -/
theorem exists_pow_mem_separableClosure {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (p : ℕ) [ExpChar K p] (S : Finset Ω) :
    ∃ n, ∀ s ∈ S, s ^ p ^ n ∈ separableClosure K Ω := by
  choose n y hy using (isPurelyInseparable_iff_pow_mem (separableClosure K Ω) (E := Ω) p).1
    inferInstance
  refine ⟨S.sup n, fun s hs ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hs)
  rw [hk, pow_add, pow_mul, ← hy]
  exact pow_mem (y s).2 _

attribute [local instance] FractionRing.liftAlgebra in
/-- A finite extension of a noetherian domain whose elements are separable over the field of
fractions is étale over a nonempty open subset. -/
theorem exists_etale_away [IsNoetherianRing A] {Ω : Type*} [Field Ω] [Algebra A Ω]
    [Algebra (FractionRing A) Ω] [IsScalarTower A (FractionRing A) Ω] {A' : Type u} [CommRing A']
    [IsDomain A'] [Algebra A A'] [Module.Finite A A'] {ι : A' →ₐ[A] Ω}
    (hι : Function.Injective ι) (h : ∀ x, IsSeparable (FractionRing A) (ι x)) :
    ∃ a : A, a ≠ 0 ∧ Algebra.Etale A (Localization.Away (algebraMap A A' a)) := by
  let K := FractionRing A
  let L := FractionRing A'
  have : FaithfulSMul A Ω := .trans A K Ω
  have : FaithfulSMul A A' := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    .of_comp (f := ι) (by
      convert FaithfulSMul.algebraMap_injective A Ω
      exact funext ι.commutes)
  have : FaithfulSMul A L := .trans A A' L
  let φ : L →+* Ω := IsFractionRing.lift (g := ι.toRingHom) hι
  have hφ (x : A') : φ (algebraMap A' L x) = ι x := IsFractionRing.lift_algebraMap hι x
  have hφ' : φ.comp (algebraMap K L) = algebraMap K Ω := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a ↦ ?_)
    change φ (algebraMap K L (algebraMap A K a)) = algebraMap K Ω (algebraMap A K a)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A A' L, hφ, ι.commutes]
  let ψ : L →ₐ[K] Ω := { φ with commutes' := RingHom.congr_fun hφ' }
  have hL : Algebra.IsSeparable K L := ⟨fun x ↦ IsSeparable.of_algHom ψ (by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A') x
    change IsSeparable K (φ _)
    rw [map_div₀, hφ, hφ, ← mem_separableClosure_iff]
    exact div_mem (mem_separableClosure_iff.2 (h a)) (mem_separableClosure_iff.2 (h b)))⟩
  have : Algebra.FormallyEtale K L := .of_isSeparable K L
  have : Algebra.FormallyEtale A K := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale A L := .comp A K L
  have : Algebra.IsEtaleAt A (⊥ : Ideal A') := by
    have : IsLocalization (nonZeroDivisors A') (Localization.AtPrime (⊥ : Ideal A')) := by
      simpa [Ideal.primeCompl_bot] using
        Localization.isLocalization (M := (⊥ : Ideal A').primeCompl)
    exact .of_equiv ((IsLocalization.algEquiv (nonZeroDivisors A') L
      (Localization.AtPrime (⊥ : Ideal A'))).restrictScalars A)
  have : Algebra.FinitePresentation A A' := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨f, hf, h⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) (⊥ : Ideal A')
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.comap_ne_bot_of_integral_mem (R := A) hf (Ideal.mem_span_singleton_self f)
      (Algebra.IsIntegral.isIntegral f))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ha
  refine ⟨a, ha', Algebra.basicOpen_subset_etaleLocus_iff_etale.1
    (subset_trans ?_ (Algebra.basicOpen_subset_etaleLocus_iff_etale.2 h))⟩
  rw [hc]
  exact PrimeSpectrum.basicOpen_mul_le_left f c

end

end ComparisonTheorems.GeometricCanonicalBasis
