/-
Direct images from closed subschemes of a projective line over a domain.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.FiniteFibres
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLineIntegral
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Closed subschemes of a projective line

A closed subset of a projective line over a domain is everything or finite over the generic point.
So direct images of constructible complexes with smaller closed support are lisse over large normal
rings.

## Main results

* `ProjectiveLine.finite_inter_preimage`: closed subsets are finite over the generic point.
* `ProjectiveLine.pushforwardLisse_pushforward`: direct images from closed subschemes.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial nonZeroDivisors

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- A nonzero element of a principal ideal domain lies in finitely many prime ideals. -/
theorem finite_setOf_mem_asIdeal {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {g : R} (hg : g ≠ 0) : {x : PrimeSpectrum R | g ∈ x.asIdeal}.Finite := by
  refine .of_finite_image (f := PrimeSpectrum.asIdeal)
    (((Ideal.span {g}).finite_minimalPrimes_of_isNoetherianRing R).subset ?_)
    fun _ _ _ _ h ↦ PrimeSpectrum.ext h
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨x.2, (Ideal.span_singleton_le_iff_mem _).2 hx⟩, fun q ⟨hq, hgq⟩ hqx ↦ ?_⟩
  have hq0 : q ≠ ⊥ := fun h ↦ hg ((Ideal.span_singleton_le_iff_mem _).1 (hgq.trans h.le))
  exact ((IsPrime.to_maximal_ideal hq0).eq_of_le x.2.ne_top hqx).ge

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- The zeros of a nonzero polynomial over a domain `A` are finitely many over the generic point of
the spectrum of `A`. -/
theorem finite_setOf_comap_eq_bot {A : Type*} [CommRing A] [IsDomain A] {g : A[X]} (hg : g ≠ 0) :
    {x : PrimeSpectrum A[X] | g ∈ x.asIdeal ∧ x.asIdeal.comap C = ⊥}.Finite := by
  let K := FractionRing A
  have hg' : algebraMap A[X] K[X] g ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).2 hg
  refine ((finite_setOf_mem_asIdeal hg').image
    (PrimeSpectrum.comap (algebraMap A[X] K[X]))).subset ?_
  rintro x ⟨hx, h⟩
  have : x ∈ Set.range (PrimeSpectrum.comap (algebraMap A[X] K[X])) := by
    rw [PrimeSpectrum.localization_comap_range K[X] (A⁰.map C)]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ hax
    exact nonZeroDivisors.ne_zero ha (h.le hax)
  obtain ⟨y, rfl⟩ := this
  exact ⟨y, hx, rfl⟩

variable {A : Type u} [CommRing A] [IsDomain A]

/-- A closed subset of the affine line over a domain is everything or finite over the generic
point. -/
theorem finite_inter_preimage_line {s : Set 𝔸(PUnit.{u + 1}; Spec (.of A))} (hs : IsClosed s)
    (hs' : s ≠ Set.univ) : (s ∩ (𝔸(PUnit.{u + 1}; Spec (.of A)) ↘ Spec (.of A)) ⁻¹'
      {(⊥ : PrimeSpectrum A)}).Finite := by
  obtain ⟨e, _, he⟩ := exists_isIso_affineLine A
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 (hs.preimage e.continuous)
  obtain ⟨g, hgI, hg⟩ : ∃ g ∈ I, g ≠ 0 := by
    by_contra! h
    refine hs' (Set.eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := e.surjective x
    exact hI.ge fun g hg ↦ h g hg ▸ Ideal.zero_mem _
  refine ((finite_setOf_comap_eq_bot hg).image e).subset ?_
  rintro x ⟨hx, h⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  exact ⟨y, ⟨hI.le hx hgI, congrArg PrimeSpectrum.asIdeal ((congr($he y)).symm.trans h)⟩, rfl⟩

namespace ProjectiveLine

variable {P : Scheme.{u}} {f : P ⟶ Spec (.of A)} (L : ProjectiveLine f)

include L

/-- A closed subset of a projective line over a domain is everything or finite over the generic
point. -/
theorem finite_inter_preimage {s : Set P} (hs : IsClosed s) (hs' : s ≠ Set.univ) :
    (s ∩ f ⁻¹' {(⊥ : PrimeSpectrum A)}).Finite := by
  have key (L : ProjectiveLine f) : L.z ⁻¹' s ≠ Set.univ := fun h ↦ by
    have hz : Set.range L.z ⊆ s := by
      rintro _ ⟨x, rfl⟩
      exact h.ge (Set.mem_univ x)
    let p : Spec (.of A) ⟶ 𝔸(PUnit.{u + 1}; Spec (.of A)) := affinePoint (𝟙 _) 1
    have hp : p ≫ L.z = p ≫ L.w := (L.eq_iff _ _ _).2 (mul_one 1)
    have hd : Dense (L.w ⁻¹' Set.range L.z) :=
      (L.z.isOpenEmbedding.isOpen_range.preimage L.w.continuous).dense
        ⟨p (⊥ : PrimeSpectrum A), p (⊥ : PrimeSpectrum A), congr($hp (⊥ : PrimeSpectrum A))⟩
    have hw : L.w ⁻¹' s = Set.univ := (hs.preimage L.w.continuous).closure_eq.symm.trans
      (hd.mono (Set.preimage_mono hz)).closure_eq
    refine hs' (Set.eq_univ_of_univ_subset (L.range_union.ge.trans (Set.union_subset hz ?_)))
    rintro _ ⟨x, rfl⟩
    exact hw.ge (Set.mem_univ x)
  refine (((finite_inter_preimage_line (hs.preimage L.z.continuous) (key L)).image L.z).union
    ((finite_inter_preimage_line (hs.preimage L.w.continuous) (key L.symm)).image L.w)).subset ?_
  rintro x ⟨hx, hxf⟩
  refine (L.range_union.ge (Set.mem_univ x)).imp ?_ ?_
  · rintro ⟨y, rfl⟩
    exact ⟨y, ⟨hx, (congr($(L.z_comp) y)).symm.trans hxf⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, ⟨hx, (congr($(L.w_comp) y)).symm.trans hxf⟩, rfl⟩

/-- **Closed subschemes of a projective line.** Let `i` be a closed immersion into a projective line
over a domain `A` that is not onto, and `Ω` an algebraic closure of the fraction field of `A`. Over
every large normal subring of `Ω` the direct images of constructible complexes with support in this
subscheme are lisse. -/
theorem pushforwardLisse_pushforward {ℓ : ℕ} [Fact ℓ.Prime] [IsLocallyNoetherian P]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [Algebra.IsAlgebraic A Ω] {Z : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]
    (hi : Set.range i ≠ Set.univ) {K : AdicComplex ℓ Z} (hK : K.IsConstructible) :
    AdicComplex.pushforwardLisse Ω f ((AdicComplex.pushforward ℓ i).obj K) := by
  have := L.isProper
  have hfin : ((i ≫ f) ⁻¹' {(⊥ : PrimeSpectrum A)}).Finite := by
    refine .of_finite_image (f := i) ((L.finite_inter_preimage i.isClosedEmbedding.isClosed_range
      hi).subset ?_) i.isClosedEmbedding.injective.injOn
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, hz⟩
  filter_upwards [pushforwardLisse_of_isProper Ω (i ≫ f) hfin hK]
    with V h hV P' p q sq
  have sq' := IsPullback.of_hasPullback i p
  have := AdicComplex.isIso_baseChange_of_isClosedImmersion sq' K
  have h' := ObjectProperty.prop_of_iso AdicComplex.IsLisse
    ((AdicComplex.pushforwardComp' rfl).symm.app _) (h hV (sq'.paste_vert sq))
  exact ObjectProperty.prop_of_iso AdicComplex.IsLisse ((AdicComplex.pushforward ℓ q).mapIso
    (asIso ((AdicComplex.baseChange sq'.w).app K)).symm) h'

end ProjectiveLine

end ComparisonTheorems.GeometricCanonicalBasis
