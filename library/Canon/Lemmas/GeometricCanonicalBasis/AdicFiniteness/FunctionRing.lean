import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.IntegerRing
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.PointwiseBasis
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Olivier
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale

/-!
# Functions on weakly étale schemes over a domain

Let `V` be a domain with separably closed field of fractions and let `U` be an affine scheme that is
weakly étale over `V`. Every point of `U` is a specialisation of the image of the generic point of
`V` under a morphism to `U`. Hence the continuous functions on `U` with values in a ring of integers
are determined by their values at these points.

## Main definitions

* `fractionPoint`: the generic point of a domain, as an object of its pro-étale site.
* `valueAt`: the value of a function at a point `fractionPoint V ⟶ U`.

## Main results

* `exists_specializes`: every point of `U` is a specialisation of a point of this kind.
* `isFunctionRing_subringSections`: the functions on `U` have the properties that are used in the
  construction of bases.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry nonZeroDivisors

namespace ComparisonTheorems.GeometricCanonicalBasis

section Points

variable (V : Type u) [CommRing V] [IsDomain V]

instance : WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V)))) :=
  (weaklyEtale_SpecMap_iff _ _).2 (WeaklyEtale.of_isLocalization V⁰)

/-- The generic point of a domain, as an object of its pro-étale site. -/
noncomputable abbrev fractionPoint : (Spec (.of V)).ProEt :=
  .mk (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V))))

variable {V} [IsSepClosed (FractionRing V)]

/-- The field of fractions of a domain is the residue field of the points over it of a weakly étale
algebra, if it is separably closed. -/
theorem exists_ker_eq {B : Type u} [CommRing B] [Algebra V B] [Algebra.WeaklyEtale V B]
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap V B) = ⊥) :
    ∃ f : B →ₐ[V] FractionRing V, RingHom.ker f = q := by
  let C := Localization.AtPrime q
  have : Algebra.WeaklyEtale B C := WeaklyEtale.of_isLocalization q.primeCompl
  have : Algebra.WeaklyEtale V C := .trans V B C
  have : Algebra.WeaklyEtale V (FractionRing V) := WeaklyEtale.of_isLocalization V⁰
  let g : FractionRing V →ₐ[V] C := IsLocalization.liftAlgHom (M := V⁰) (f := Algebra.ofId V C)
    fun v ↦ by
      refine IsLocalization.map_units C (⟨algebraMap V B v, fun h ↦ ?_⟩ : q.primeCompl)
      exact nonZeroDivisors.ne_zero v.2 (hq.le h)
  let := g.toRingHom.toAlgebra
  have : IsScalarTower V (FractionRing V) C := .of_algebraMap_eq fun v ↦ (g.commutes v).symm
  have := weaklyEtale_of_isScalarTower V (FractionRing V) C
  have hg : Function.Bijective g := WeaklyEtale.bijective_of_forall_isIdempotentElem _ _
    fun e ↦ WeaklyEtale.eq_zero_or_one_of_isIdempotentElem
  refine ⟨(AlgEquiv.ofBijective g hg).symm.toAlgHom.comp (IsScalarTower.toAlgHom V B C),
    Ideal.ext fun b ↦ ?_⟩
  rw [RingHom.mem_ker, ← not_iff_not, ← ne_eq, ← isUnit_iff_ne_zero]
  exact (MulEquiv.isUnit_map (AlgEquiv.ofBijective g hg).symm).trans
    (IsLocalization.AtPrime.isUnit_to_map_iff C q b)

variable {U : (Spec (.of V)).ProEt}

/-- Every point of an affine scheme that is weakly étale over a domain with separably closed field
of fractions is a specialisation of an image of the generic point of the domain. -/
theorem exists_specializes (hU : IsAffine U.left) (x : U.left) : ∃ ψ : fractionPoint V ⟶ U,
    ψ.left (⊥ : PrimeSpectrum (FractionRing V)) ⤳ x := by
  obtain ⟨y, hyx, hy⟩ : ∃ y : U.left, y ⤳ x ∧ U.hom y = (⊥ : PrimeSpectrum V) :=
    Flat.generalizingMap U.hom ((PrimeSpectrum.le_iff_specializes _ _).1 bot_le)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (U.left.isoSpec.inv ≫ U.hom)
  algebraize [φ.hom]
  have : Algebra.WeaklyEtale V Γ(U.left, ⊤) := by
    rw [← weaklyEtale_SpecMap_iff]
    change WeaklyEtale (Spec.map φ)
    rw [hφ]
    infer_instance
  let q : PrimeSpectrum Γ(U.left, ⊤) := U.left.isoSpec.hom y
  have hq : U.left.isoSpec.inv q = y := by simp [q]
  have hq' : Spec.map φ q = (⊥ : PrimeSpectrum V) := by
    rw [hφ, Scheme.Hom.comp_apply, hq, hy]
  obtain ⟨f, hf⟩ := exists_ker_eq (V := V) q.asIdeal (congrArg PrimeSpectrum.asIdeal hq')
  have hf' : Spec.map (CommRingCat.ofHom f.toRingHom) (⊥ : PrimeSpectrum (FractionRing V)) = q :=
    PrimeSpectrum.ext ((RingHom.ker_eq_comap_bot _).symm.trans hf)
  have hf'' : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ U.left.isoSpec.inv) ≫ U.hom =
      (fractionPoint V).hom := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) f.comp_algebraMap
  refine ⟨MorphismProperty.Over.homMk _ hf'' trivial, ?_⟩
  change U.left.isoSpec.inv (Spec.map _ _) ⤳ x
  rwa [hf', hq]

end Points

section Functions

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The constant functions with values in a subring. -/
noncomputable def constantSubring (O : Subring (PadicAlgCl ℓ)) {S : Scheme.{u}} (U : S.ProEtᵒᵖ) :
    O →+* subringSections O S U :=
  ((constantSection ℓ U).comp O.subtype).codRestrict _ fun c _ ↦ c.2

variable {V : Type u} [CommRing V] [IsDomain V]

/-- The value of a function at an image of the generic point of the base. -/
noncomputable def valueAt (O : Subring (PadicAlgCl ℓ)) {U : (Spec (.of V)).ProEt}
    (ψ : fractionPoint V ⟶ U) : subringSections O (Spec (.of V)) (op U) →+* O where
  toFun s := ⟨s.1.down.1 (ψ.left (⊥ : PrimeSpectrum (FractionRing V))), s.2 _⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable [IsSepClosed (FractionRing V)] {U : (Spec (.of V)).ProEt}

/-- The values of a function at the images of the generic point of the base are all its values. -/
theorem exists_valueAt_eq (O : Subring (PadicAlgCl ℓ)) (hU : IsAffine U.left) (x : U.left) :
    ∃ ψ : fractionPoint V ⟶ U, ∀ s : subringSections O (Spec (.of V)) (op U),
      (valueAt O ψ s : PadicAlgCl ℓ) = s.1.down.1 x := by
  obtain ⟨ψ, hψ⟩ := exists_specializes hU x
  exact ⟨ψ, fun s ↦ (hψ.map s.1.down.1.continuous).eq⟩

/-- The continuous functions with values in a ring of integers on an affine scheme that is weakly
étale over a domain with separably closed field of fractions have the properties that are used in
the construction of bases. -/
theorem isFunctionRing_subringSections {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}
    [FiniteDimensional ℚ_[ℓ] E] {ϖ : integerRing ℓ E} (hϖ : ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖)
    (hU : IsAffine U.left) :
    IsFunctionRing (constantSubring (integerRing ℓ E) (op U)) (valueAt (U := U) _) ϖ := by
  have h₀ {f : subringSections (integerRing ℓ E) (Spec (.of V)) (op U)}
      (h : ∀ ψ, valueAt _ ψ f = 0) : f = 0 := by
    refine Subtype.ext (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_)))
    obtain ⟨ψ, hψ⟩ := exists_valueAt_eq (integerRing ℓ E) hU x
    exact (hψ f).symm.trans (congrArg Subtype.val (h ψ))
  refine ⟨fun _ _ ↦ rfl, h₀, fun {I} h ↦ ?_, hasAdicSums_subringSections hϖ (op U)⟩
  choose e he heI using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun ψ ↦ {x : U.left | (e ψ).1.down.1 x ≠ 0})
    (fun ψ ↦ isOpen_ne_fun (e ψ).1.down.1.continuous continuous_const) fun x _ ↦ by
      obtain ⟨ψ, hψ⟩ := exists_valueAt_eq (integerRing ℓ E) hU x
      refine Set.mem_iUnion.2 ⟨ψ, fun h ↦ one_ne_zero (α := PadicAlgCl ℓ) ?_⟩
      rw [← h, ← hψ, (he ψ).2]
      rfl
  have h₁ : ∏ ψ ∈ t, (1 - e ψ) = 0 := h₀ fun ψ' ↦ by
    obtain ⟨ψ, hψ, h⟩ := Set.mem_iUnion₂.1
      (ht (Set.mem_univ (ψ'.left (⊥ : PrimeSpectrum (FractionRing V)))))
    rw [map_prod]
    refine Finset.prod_eq_zero hψ ?_
    rw [map_sub, map_one, sub_eq_zero]
    exact ((IsIdempotentElem.iff_eq_zero_or_one.1 ((he ψ).1.map (valueAt _ ψ'))).resolve_left
      fun h' ↦ h (congrArg Subtype.val h')).symm
  rw [← Ideal.Quotient.zero_eq_one_iff, ← map_zero (Ideal.Quotient.mk I), ← h₁, map_prod]
  refine Finset.prod_eq_one fun ψ _ ↦ ?_
  rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (heI ψ), sub_zero, map_one]

end Functions

end ComparisonTheorems.GeometricCanonicalBasis
