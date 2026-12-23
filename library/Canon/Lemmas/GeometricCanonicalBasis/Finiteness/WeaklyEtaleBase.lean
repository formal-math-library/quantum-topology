/-
Torsion cohomology of curves over weakly étale bases.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Olivier
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale
import Canon.Lemmas.StatementNotions.EtaleCohomology.GenericFibre
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Curves over weakly étale bases

Let `V` be an integrally closed domain with algebraically closed field of fractions, `E` an étale
algebra over `V[X]` and `B` a weakly étale `V`-algebra. Then `E ⊗[V] B` and its base change to the
field of fractions of `V` have the same cohomology of roots of unity.

## Main results

* `hasEtaleSections_of_isAlgClosed`: a local ring that is an integrally closed domain with
  algebraically closed field of fractions is strictly local.
* `nonempty_algEquiv_localization`: the local weakly étale `V`-algebras are the localisations of `V`
  at primes.
* `isTorsionEquiv_of_weaklyEtale`: the result.
-/

universe u v

open CategoryTheory MonoidalCategory Polynomial TensorProduct nonZeroDivisors IsLocalRing
  StatementNotions StatementNotions.EtaleCohomology FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A local ring that is an integrally closed domain with algebraically closed field of fractions
is strictly local. -/
theorem hasEtaleSections_of_isAlgClosed (V K : Type u) [CommRing V] [IsDomain V] [IsLocalRing V]
    [IsIntegrallyClosed V] [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K] :
    HasEtaleSections V := by
  have : StrictlyHenselianLocalRing V :=
    { is_henselian := fun f hf a₀ h₁ h₂ => by
        have h : aeval (residue V a₀) f = 0 := by
          rw [← ResidueField.algebraMap_eq, aeval_algebraMap_apply_eq_algebraMap_eval]
          exact (residue_eq_zero_iff _).2 h₁
        obtain ⟨a, ha, ha'⟩ := IsIntegrallyClosed.exists_isRoot_algebraMap_eq V K hf h
        exact ⟨a, ha, (residue_eq_zero_iff _).1 (by rw [map_sub]; exact sub_eq_zero.2 ha')⟩
      isSepClosed_residueField := by
        refine IsSepClosed.of_exists_root _ fun p hp hirr _ => ?_
        obtain ⟨f, hfp, hdeg, hf⟩ := lifts_and_natDegree_eq_and_monic
          ((mem_lifts _).2 (map_surjective _ residue_surjective p)) hp
        obtain ⟨a, ha⟩ := (IsIntegrallyClosed.splits_of_isAlgClosed V K hf).exists_eval_eq_zero
          fun h => hirr.natDegree_pos.ne' (hdeg ▸ natDegree_eq_of_degree_eq_some h)
        exact ⟨residue V a, by rw [← hfp, eval_map_apply, ha, map_zero]⟩ }
  exact StrictlyHenselianLocalRing.hasEtaleSections V

variable {V : Type u} [CommRing V] [IsDomain V] [IsIntegrallyClosed V]
  [IsAlgClosed (FractionRing V)]

/-- A local weakly étale algebra over an integrally closed domain with algebraically closed field of
fractions is the localisation at a prime. -/
theorem nonempty_algEquiv_localization (C : Type u) [CommRing C] [IsLocalRing C] [Algebra V C]
    [Algebra.WeaklyEtale V C] :
    Nonempty (Localization.AtPrime ((maximalIdeal C).comap (algebraMap V C)) ≃ₐ[V] C) := by
  let p := (maximalIdeal C).comap (algebraMap V C)
  let V' := Localization.AtPrime p
  have hp (s : p.primeCompl) : IsUnit (algebraMap V C s) := by
    by_contra h
    exact s.2 h
  let f : V' →ₐ[V] C := IsLocalization.liftAlgHom (M := p.primeCompl) (f := Algebra.ofId V C) hp
  let := f.toRingHom.toAlgebra
  have : IsScalarTower V V' C := .of_algebraMap_eq fun v => (f.commutes v).symm
  have : Algebra.WeaklyEtale V V' := WeaklyEtale.of_isLocalization p.primeCompl
  have := weaklyEtale_of_isScalarTower V V' C
  have : IsIntegrallyClosed V' :=
    isIntegrallyClosed_of_isLocalization V' p.primeCompl p.primeCompl_le_nonZeroDivisors
  have := hasEtaleSections_of_isAlgClosed V' (FractionRing V)
  have : IsLocalHom (algebraMap V' C) := ⟨fun x hx => by
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    refine (IsLocalization.AtPrime.isUnit_mk'_iff V' p a s).2 fun ha =>
      ha (?_ : IsUnit (algebraMap V C a))
    rw [IsScalarTower.algebraMap_apply V V' C, ← IsLocalization.mk'_spec V' a s, map_mul]
    exact hx.mul ((IsLocalization.map_units V' s).map _)⟩
  exact ⟨.ofBijective f (WeaklyEtale.bijective_algebraMap V' C)⟩

attribute [local instance] Polynomial.algebra

section

variable (J : UnitsResolution.{u, v} V) (k₀ : Type*) [Field k₀] [PerfectField k₀] [Algebra k₀ V]
  {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : V)) (E : Type u) [CommRing E] [Algebra V E]
  [Algebra V[X] E] [IsScalarTower V V[X] E] [Algebra.Etale V[X] E]

include k₀ hN0 hN in
/-- The main result for the localisations of `V` at primes. -/
theorem isTorsionEquiv_localization (p : Ideal V) [p.IsPrime] :
    J.IsTorsionEquiv N (R := Localization.AtPrime p ⊗[V] E)
      (S := (Localization.AtPrime p ⊗[V] E) ⊗[V] FractionRing V)
      Algebra.TensorProduct.includeLeft := by
  let V' := Localization.AtPrime p
  let K := FractionRing V
  let e := Algebra.IsPushout.cancelBaseChangeAlg V V' V[X] V'[X] E
  let : Algebra V'[X] (V' ⊗[V] E) :=
    (e.toRingHom.comp (algebraMap V'[X] (V'[X] ⊗[V[X]] E))).toAlgebra
  have : Algebra.Etale V'[X] (V' ⊗[V] E) :=
    .of_equiv (A := V'[X] ⊗[V[X]] E) { e with commutes' := fun _ => rfl }
  have : IsScalarTower V' V'[X] (V' ⊗[V] E) := .of_algebraMap_eq fun v => (e.commutes v).symm
  have hp := p.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed V' := isIntegrallyClosed_of_isLocalization V' p.primeCompl hp
  have : IsAlgClosed (FractionRing V') :=
    .of_ringEquiv K _ (FractionRing.algEquiv V' K).symm.toRingEquiv
  let : Algebra k₀ V' := ((algebraMap V V').comp (algebraMap k₀ V)).toAlgebra
  have : IsScalarTower V V'[X] (V' ⊗[V] E) := .to₁₃₄ V V' V'[X] (V' ⊗[V] E)
  have : IsLocalization (Algebra.algebraMapSubmonoid (V' ⊗[V] E) V'⁰) ((V' ⊗[V] E) ⊗[V] K) := by
    have : IsLocalization (Algebra.algebraMapSubmonoid (V' ⊗[V] E) V⁰) ((V' ⊗[V] E) ⊗[V] K) :=
      inferInstance
    refine .of_le_of_exists_dvd (Algebra.algebraMapSubmonoid (V' ⊗[V] E) V⁰) _ ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨algebraMap V V' a, ?_, (IsScalarTower.algebraMap_apply V V' (V' ⊗[V] E) a).symm⟩
      exact map_mem_nonZeroDivisors _ (IsLocalization.injective V' hp) ha
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
      refine ⟨algebraMap V _ a, ⟨a, ?_, rfl⟩, algebraMap V' _ (algebraMap V V' s), ?_⟩
      · refine mem_nonZeroDivisors_of_ne_zero ?_
        rintro rfl
        exact nonZeroDivisors.ne_zero hx (IsLocalization.mk'_zero s)
      · rw [← map_mul, IsLocalization.mk'_spec, IsScalarTower.algebraMap_apply V V' (V' ⊗[V] E)]
  exact J.isTorsionEquiv_of_etale_polynomial (V := V') (V' ⊗[V] E) ((V' ⊗[V] E) ⊗[V] K) k₀ hN0
    (by simpa using hN.map (algebraMap V V'))

include k₀ hN0 hN in
/-- The main result for functors on `V`-algebras. -/
theorem isTorsionEquiv_tensorProduct (B : Type u) [CommRing B] [Algebra V B]
    [Algebra.WeaklyEtale V B] :
    J.IsTorsionEquiv N (R := B ⊗[V] E) (S := (B ⊗[V] E) ⊗[V] FractionRing V)
      Algebra.TensorProduct.includeLeft := by
  refine FlasqueComplex.isTorsionEquiv_iff.2 fun n ↦ ?_
  let G := J.torsionComplex N
  let α := Functor.whiskerLeft (tensorRight (CommAlgCat.of V E))
    (toTensorRight (CommAlgCat.of V (FractionRing V)))
  have hG (n : ℤ) : IsFlasque (G.X n) := J.isFlasque_torsionComplex N n
  refine (isExactAt_cone_iff (E := CommAlgCat.of V B) α).1
    (isExactAt_of_isStrictLocalization (G := G.cone α) (R := B) (n₀ := -2)
      (fun n ↦ ((hG (n + 1)).tensorRight _).prod (((hG n).tensorRight _).tensorRight _))
      (fun n hn E x ↦ Prod.ext (FlasqueComplex.torsionComplex_eq_zero (by omega) _ x.1)
        (FlasqueComplex.torsionComplex_eq_zero (by omega) _ x.2))
      fun E₁ C _ _ _ _ _ _ _ _ _ hC _ _ _ j _ ↦ ?_)
  have := hC.isLocalRing
  have := weaklyEtale_of_ind_etaleAlgebras hC.ind_etaleAlgebras
  have : Algebra.WeaklyEtale V E₁ := .trans V B E₁
  have : Algebra.WeaklyEtale V C := .trans V E₁ C
  obtain ⟨e⟩ := nonempty_algEquiv_localization (V := V) C
  refine IsExactAt.of_iso ((isExactAt_cone_iff α).2 ?_) (CommAlgCat.isoMk e)
  exact FlasqueComplex.isTorsionEquiv_iff.1 (isTorsionEquiv_localization J k₀ hN0 hN E _) j

end

/-- Let `V` be an integrally closed domain with algebraically closed field of fractions, `E` an
étale algebra over `V[X]` and `B` a weakly étale `V`-algebra. Then `E ⊗[V] B` and its base change to
the field of fractions of `V` have the same cohomology of roots of unity. -/
theorem isTorsionEquiv_of_weaklyEtale {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k)
    [Algebra k V] (k₀ : Type*) [Field k₀] [PerfectField k₀] [Algebra k₀ V] {N : ℕ} (hN0 : N ≠ 0)
    (hN : IsUnit (N : V)) (E B : Type u) [CommRing E] [Algebra V E] [Algebra V[X] E]
    [IsScalarTower V V[X] E] [Algebra.Etale V[X] E] [Algebra k E] [IsScalarTower k V E]
    [CommRing B] [Algebra V B] [Algebra.WeaklyEtale V B] :
    J.IsTorsionEquiv N ((Algebra.TensorProduct.includeLeft :
      E ⊗[V] B →ₐ[E] (E ⊗[V] B) ⊗[V] FractionRing V).restrictScalars k) := by
  have h := (isTorsionEquiv_tensorProduct (J.restrictScalars V) k₀ hN0 hN E B).of_algEquiv
    (Algebra.TensorProduct.comm V B E)
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm V B E) .refl)
    (f' := Algebra.TensorProduct.includeLeft) (AlgHom.ext fun x => rfl)
  exact (FlasqueComplex.isTorsionEquiv_restrictScalars_iff (R := V)).1 h

end ComparisonTheorems.GeometricCanonicalBasis
