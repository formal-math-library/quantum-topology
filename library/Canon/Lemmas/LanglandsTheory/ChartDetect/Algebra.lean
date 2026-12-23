import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# The algebra of detection at smooth quasi-finite charts

Let `p, q : A → B` be two maps into an algebra of finite type from a domain `A` of finite type
over a field.  Either, over a non-empty open of `A`, only finitely many rational points pair with
a given one through `B`, or some point of `B` is generic for `p` and lies for `q` in a proper
closed subset.  Besides, a domain of finite type over a perfect field is smooth on a non-empty
open, and maps out of a smooth algebra lift through reduced quotients.

## Main results

* `LanglandsTheory.finite_or_exists_generic_special`: the dichotomy.
* `LanglandsTheory.exists_ne_zero_and_smooth_away`: smoothness on a non-empty open.
* `LanglandsTheory.exists_lift_nilradicalQuotient`: the lifts.
* `LanglandsTheory.exists_extension_pair`: two extensions of a field have a common one.
-/

universe u

open Polynomial
open scoped TensorProduct

namespace LanglandsTheory

/-- The image of a map of finite presentation to a domain that reaches the generic point contains
a non-empty basic open. -/
theorem exists_ne_zero_forall_mem_range_comap {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    {f : R →+* S} (hf : f.FinitePresentation)
    (hbot : (⊥ : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap f)) :
    ∃ h : R, h ≠ 0 ∧ ∀ P : PrimeSpectrum R, h ∉ P.asIdeal →
      P ∈ Set.range (PrimeSpectrum.comap f) := by
  obtain ⟨D, hD⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2
    (PrimeSpectrum.isConstructible_range_comap hf)
  rw [← hD] at hbot ⊢
  obtain ⟨C, hC, hC₁, hC₂⟩ : ∃ C ∈ D, Set.range C.g ⊆ {0} ∧ C.f ≠ 0 := by
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at hbot
    obtain ⟨C, hC, h₁, h₂⟩ := hbot
    exact ⟨C, hC, fun x hx => h₁ hx, fun h => h₂ (by simp [h])⟩
  refine ⟨C.f, hC₂, fun P hP => Set.mem_iUnion₂.2 ⟨C, hC, fun x hx => ?_, fun h => ?_⟩⟩
  · rw [Set.mem_singleton_iff.1 (hC₁ hx)]
    exact P.asIdeal.zero_mem
  · exact hP (h (Set.mem_singleton C.f))

variable {k : Type u} [Field k]

/-- A domain of finite type over a perfect field is smooth away from one non-zero element. -/
theorem exists_ne_zero_and_smooth_away [PerfectField k] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ g : A, g ≠ 0 ∧ ∀ g' : A, Algebra.Smooth k (Localization.Away (g * g')) := by
  have := Algebra.FinitePresentation.of_finiteType.1 (inferInstance : Algebra.FiniteType k A)
  have hbot : (⊥ : PrimeSpectrum A) ∈ Algebra.smoothLocus k A := by
    have hle : (⊥ : PrimeSpectrum A).asIdeal.primeCompl = nonZeroDivisors A := by
      ext x
      simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
    let L := Localization.AtPrime (⊥ : PrimeSpectrum A).asIdeal
    have : IsLocalization (nonZeroDivisors A) L := hle ▸ Localization.isLocalization
    let _ : Field L := IsFractionRing.toField A (K := L)
    have : Algebra.EssFiniteType A L :=
      Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors A)
    have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k A L
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨U, ⟨g, rfl⟩, hgU, hgs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hbot Algebra.isOpen_smoothLocus
  refine ⟨g, fun h => hgU (by simp [h]), fun g' => ?_⟩
  exact Algebra.basicOpen_subset_smoothLocus_iff_smooth.1
    ((SetLike.coe_subset_coe.2 (PrimeSpectrum.basicOpen_mul_le_left g g')).trans hgs)

/-- A map from a smooth algebra to a reduced quotient lifts. -/
theorem exists_lift_nilradicalQuotient {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B ⧸ nilradical B) :
    ∃ g : A →ₐ[k] B, (Ideal.Quotient.mkₐ k (nilradical B)).comp g = f := by
  obtain ⟨n, π, hπ, hker⟩ := ‹Algebra.Smooth k A›.finitePresentation.out
  choose b hb using fun i => Ideal.Quotient.mk_surjective (f (π (MvPolynomial.X i)))
  let ψ : MvPolynomial (Fin n) k →ₐ[k] B := MvPolynomial.aeval b
  have hψ : (Ideal.Quotient.mkₐ k (nilradical B)).comp ψ = f.comp π :=
    MvPolynomial.algHom_ext fun i => by simpa [ψ] using hb i
  let J : Ideal B := (RingHom.ker π).map ψ
  have hJ : J ≤ nilradical B := Ideal.map_le_iff_le_comap.2 fun x hx => by
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (AlgHom.congr_fun hψ x).trans ((congrArg f (RingHom.mem_ker.1 hx)).trans (map_zero f))
  have hJnil : IsNilpotent J := (hker.map _).isNilpotent_iff_le_nilradical.2 hJ
  have hle : RingHom.ker π ≤ RingHom.ker ((Ideal.Quotient.mkₐ k J).comp ψ) := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)
  let φ : A →ₐ[k] B ⧸ J := AlgHom.liftOfSurjective π hπ _ hle
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift J hJnil φ
  refine ⟨g, AlgHom.ext fun a => ?_⟩
  obtain ⟨p, rfl⟩ := hπ a
  have h₁ : Ideal.Quotient.mk J (g (π p)) = Ideal.Quotient.mk J (ψ p) :=
    (AlgHom.congr_fun hg (π p)).trans (AlgHom.liftOfSurjective_apply π hπ _ hle p)
  exact (Ideal.Quotient.eq.2 (hJ (Ideal.Quotient.eq.1 h₁))).trans (AlgHom.congr_fun hψ p)

/-- Two field extensions of a field embed in a common one. -/
theorem exists_extension_pair {A : Type u} [CommRing A] [Algebra k A] {L M : Type u} [Field L]
    [Algebra k L] [Field M] [Algebra k M] (γ : A →ₐ[k] L) (δ : A →ₐ[k] M)
    (hγ : Function.Injective γ) (hδ : Function.Injective δ) :
    ∃ (N : Type u) (_ : Field N) (_ : Algebra k N) (g : L →ₐ[k] N) (h : M →ₐ[k] N),
      g.comp γ = h.comp δ := by
  have : IsDomain A := hγ.isDomain γ.toRingHom
  let K := FractionRing A
  let γ' : K →ₐ[k] L := IsFractionRing.liftAlgHom (A := A) (L := L) hγ
  let δ' : K →ₐ[k] M := IsFractionRing.liftAlgHom (A := A) (L := M) hδ
  let _ := γ'.toRingHom.toAlgebra
  let _ := δ'.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun x => (γ'.commutes x).symm
  have : IsScalarTower k K M := .of_algebraMap_eq fun x => (δ'.commutes x).symm
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[K] M)
  let := Ideal.Quotient.field m
  refine ⟨_, inferInstance, inferInstance,
    (Ideal.Quotient.mkₐ k m).comp
      ((Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] M).restrictScalars k),
    (Ideal.Quotient.mkₐ k m).comp
      ((Algebra.TensorProduct.includeRight : M →ₐ[K] L ⊗[K] M).restrictScalars k),
    AlgHom.ext fun a => congrArg (Ideal.Quotient.mk m) ?_⟩
  have h := (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := L) (B := M)).commutes
    (algebraMap A K a)
  have h' := (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := M)).commutes
    (algebraMap A K a)
  have eγ : γ' (algebraMap A K a) = γ a := IsFractionRing.lift_algebraMap hγ a
  have eδ : δ' (algebraMap A K a) = δ a := IsFractionRing.lift_algebraMap hδ a
  exact (congrArg _ eγ.symm).trans ((h.trans h'.symm).trans (congrArg _ eδ))

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The rational points that pair with a given one through `B`. -/
abbrev pairedPoints (p q : A →ₐ[k] B) (y : A →ₐ[k] k) : Set (A →ₐ[k] k) :=
  {y' | ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (r : B →ₐ[k] L),
    r.comp p = (Algebra.ofId k L).comp y ∧ r.comp q = (Algebra.ofId k L).comp y'}

/-- **Either the pairs are generically finite, or a point is generic for one map and special for
the other.** -/
theorem finite_or_exists_generic_special [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] (p q : A →ₐ[k] B) :
    (∃ g : A, g ≠ 0 ∧ ∀ y : A →ₐ[k] k, y g ≠ 0 → (pairedPoints p q y).Finite) ∨
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (r : B →ₐ[k] L),
        Function.Injective (r.comp p) ∧ ∃ x : A, x ≠ 0 ∧ r (q x) = 0 := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  by_cases h : ∀ x ∈ s, ∃ P : A[X], P ≠ 0 ∧ IsNilpotent (P.eval₂ p.toRingHom (q x))
  · refine .inl ?_
    choose P hP₀ hP using h
    refine ⟨∏ x ∈ s.attach, (P x.1 x.2).leadingCoeff, Finset.prod_ne_zero_iff.2 fun x _ =>
      leadingCoeff_ne_zero.2 (hP₀ x.1 x.2), fun y hy => ?_⟩
    have hne : ∀ x : s, (P x.1 x.2).map y.toRingHom ≠ 0 := fun x hx => by
      refine hy ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_attach _ x) ?_
      have := congrArg (fun Q => Q.coeff (P x.1 x.2).natDegree) hx
      simpa [coeff_map] using this
    let T : Set (s → k) := Set.univ.pi fun x => {t | ((P x.1 x.2).map y.toRingHom).IsRoot t}
    have hT : T.Finite := Set.Finite.pi fun x => finite_setOfPred_isRoot (hne x)
    refine Set.Finite.of_finite_image (f := fun y' (x : s) => y' x.1) (hT.subset ?_) ?_
    · rintro _ ⟨y', ⟨L, _, _, r, hr, hr'⟩, rfl⟩ x -
      have hz : r ((P x.1 x.2).eval₂ p.toRingHom (q x.1)) = 0 :=
        ((hP x.1 x.2).map r).eq_zero
      have hz' := (Polynomial.hom_eval₂ _ p.toRingHom r.toRingHom (q x.1)).symm.trans hz
      have e₁ : r.toRingHom.comp p.toRingHom = (algebraMap k L).comp y.toRingHom :=
        congrArg AlgHom.toRingHom hr
      have e₂ : r (q x.1) = algebraMap k L (y' x.1) := AlgHom.congr_fun hr' x.1
      rw [e₁, show r.toRingHom (q x.1) = algebraMap k L (y' x.1) from e₂,
        ← Polynomial.eval₂_map, Polynomial.eval₂_at_apply] at hz'
      exact (map_eq_zero_iff _ (algebraMap k L).injective).1 hz'
    · intro y₁ _ y₂ _ e
      exact AlgHom.ext_of_adjoin_eq_top hs fun x hx => congrFun e ⟨x, hx⟩
  · refine .inr ?_
    push Not at h
    obtain ⟨x, -, hx⟩ := h
    let φ : A[X] →+* B := Polynomial.eval₂RingHom p.toRingHom (q x)
    have hφ : φ.FinitePresentation := by
      have hft : φ.FiniteType := by
        refine RingHom.FiniteType.of_comp_finiteType (f := Polynomial.C.comp (algebraMap k A)) ?_
        have : φ.comp (Polynomial.C.comp (algebraMap k A)) = algebraMap k B :=
          RingHom.ext fun a => by simp [φ]
        rw [this]
        exact RingHom.finiteType_algebraMap.2 inferInstance
      have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
      exact RingHom.FinitePresentation.of_finiteType.1 hft
    obtain ⟨P₀, hP₀, hP₀'⟩ : ∃ P : Ideal B, P.IsPrime ∧ P.comap φ = ⊥ := by
      obtain ⟨P, hP, -, hdisj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal B)
        ((nonZeroDivisors A[X]).map φ) (by
          rw [Set.disjoint_left]
          rintro b hb ⟨Q, hQ, rfl⟩
          exact hx Q (nonZeroDivisors.ne_zero hQ) ⟨1, (pow_one _).trans hb⟩)
      refine ⟨P, hP, eq_bot_iff.2 fun Q hQ => by_contra fun hne => ?_⟩
      exact Set.disjoint_left.1 hdisj hQ ⟨Q, mem_nonZeroDivisors_of_ne_zero hne, rfl⟩
    obtain ⟨h₀, hh₀, hrange⟩ := exists_ne_zero_forall_mem_range_comap hφ
      ⟨⟨P₀, hP₀⟩, PrimeSpectrum.ext hP₀'⟩
    obtain ⟨c, hc⟩ : ∃ c : k, h₀.eval (algebraMap k A c) ≠ 0 := by
      by_contra! hall
      exact hh₀ (Polynomial.eq_zero_of_infinite_isRoot h₀
        ((Set.infinite_range_of_injective (algebraMap k A).injective).mono
          (Set.range_subset_iff.2 hall)))
    let e : A[X] →+* A := Polynomial.evalRingHom (algebraMap k A c)
    obtain ⟨Q, hQ⟩ := hrange ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ hc
    have hQ' : ∀ F : A[X], φ F ∈ Q.asIdeal ↔ F.eval (algebraMap k A c) = 0 := fun F =>
      SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal hQ) F
    let K := FractionRing (B ⧸ Q.asIdeal)
    let r : B →ₐ[k] K :=
      (IsScalarTower.toAlgHom k (B ⧸ Q.asIdeal) K).comp (Ideal.Quotient.mkₐ k Q.asIdeal)
    have hr : ∀ b, r b = 0 ↔ b ∈ Q.asIdeal := fun b =>
      (map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ Q.asIdeal) K)).trans
        Ideal.Quotient.eq_zero_iff_mem
    refine ⟨K, inferInstance, inferInstance, r, (injective_iff_map_eq_zero _).2 fun a ha => ?_,
      x - algebraMap k A c, fun he => ?_, ?_⟩
    · have := (hQ' (Polynomial.C a)).1 (by simpa [φ] using (hr _).1 ha)
      simpa using this
    · refine hx (Polynomial.X - Polynomial.C (algebraMap k A c)) (X_sub_C_ne_zero _) ?_
      simp [sub_eq_zero.1 he]
    · rw [hr, map_sub]
      have := (hQ' (Polynomial.X - Polynomial.C (algebraMap k A c))).2 (by simp)
      simpa [φ] using this

end LanglandsTheory
