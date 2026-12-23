import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Family

/-!
# Bases of cohomology modules

Let `K` be a complex of sheaves of modules over the functions with values in the ring of integers of
a finite extension of `ℚ_ℓ`, on the spectrum of a domain with separably closed field of fractions.
If the cohomology of the sections of `K` is complete and its reductions are locally constant, then
it has a finite basis after inversion of `ℓ`.

## Main results

* `ReductionSequence.exists_isBasisUpTo`: finitely many global classes are a basis of the cohomology
  modules of all affine objects up to a power of the uniformizer.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}
  [FiniteDimensional ℚ_[ℓ] E] {ϖ : integerRing ℓ E} (hϖ₀ : ϖ ≠ 0)
  (hϖ : ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖) {V : Type u} [CommRing V] [IsDomain V]
  [IsSepClosed (FractionRing V)]
  {K : CochainComplex (SheafOfModules.{u + 1} (subringSheaf (integerRing ℓ E) (Spec (.of V)))) ℤ}
  {q q' : ℤ} {N N' N'' : (Spec (.of V)).ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}

include hϖ₀ hϖ

/-- Finitely many global classes are a basis of the cohomology modules up to a power of the
uniformizer. -/
theorem ReductionSequence.exists_isBasisUpTo (D : ReductionSequence K q ϖ N N')
    (D' : ReductionSequence K q' ϖ N' N'') (h : ∀ {U : (Spec (.of V)).ProEt}, IsAffine U.left →
      Function.Exact (D.ι.app (op U)) (D'.δ.app (op U)))
    (hN : IsLocallyConstantPresheaf (fractionPoint V) N)
    (hN' : IsLocallyConstantPresheaf (fractionPoint V) N')
    (hN'' : IsLocallyConstantPresheaf (fractionPoint V) N'')
    (hK : ∀ q U, HasAdicSums (constantSubring _ (op U) ϖ) (SectionCohomology K q U)) :
    ∃ (m r : ℕ) (v : Fin r → SectionCohomology K q (proEtTop (Spec (.of V)))),
      (Subsingleton (N'.obj (op (fractionPoint V))) → r = 0) ∧ ∀ U : (Spec (.of V)).ProEt,
        IsAffine U.left → IsBasisUpTo (constantSubring _ (op U) ϖ) m
          fun i ↦ cohomologyRestrict K q (toProEtTop U) (v i) := by
  have hΩ := isAffine_fractionPoint V
  have hS : IsAffine (proEtTop (Spec (.of V))).left := inferInstanceAs (IsAffine (Spec _))
  have := isMaximal_span_uniformizer hϖ₀ hϖ
  have := finite_quotient_uniformizer hϖ₀ hϖ
  have hO := hasAdicSums_integerRing hϖ
  have := hN'.finite
  have := hN''.finite
  have : Module.Finite (integerRing ℓ E) (SectionCohomology K q' (fractionPoint V)) :=
    hO.finite (hK q' (fractionPoint V)) (π := D'.reduction _)
      fun z hz ↦ (D'.reduction_eq_zero_iff hΩ z).1 hz
  have hM (U : (Spec (.of V)).ProEt) (hU : IsAffine U.left) := D.isAdicFamily hN hN' (hK q) hU
  obtain ⟨m, r, v, hv⟩ := ComparisonTheorems.GeometricCanonicalBasis.exists_isBasisUpTo
    (isFunctionRing_subringSections hϖ hS) hO (hM _ hS) (π := D.reduction _)
    (fun z hz ↦ (D.reduction_eq_zero_iff hΩ z).1 hz)
    (D.exists_eq_add_smul hN' hS D' h (isFunctionRing_subringSections hϖ hS)
      (D'.isAdicFamily hN' hN'' (hK q') hS))
  refine ⟨m, r, v, fun h₀ ↦ ?_, fun U hU ↦
    (hM U hU).isBasisUpTo (isFunctionRing_subringSections hϖ hU) fun ψ ↦ ?_⟩
  · have h₁ (t : SectionCohomology K q (fractionPoint V)) : t = 0 :=
      (hK q (fractionPoint V)).eq_zero_of_forall_exists (p := fun _ ↦ True) (fun t _ ↦ by
        obtain ⟨s, hs⟩ := (D.reduction_eq_zero_iff hΩ t).1 (Subsingleton.elim _ _)
        exact ⟨s, trivial, hs⟩) trivial
    by_contra hr
    exact one_ne_zero (congrFun ((hv (toProEtTop _)).eq_zero 1 (h₁ _)) ⟨0, Nat.pos_of_ne_zero hr⟩)
  · exact (funext fun i ↦ cohomologyRestrict_comp (toProEtTop U) ψ (v i)) ▸
      hv (ψ ≫ toProEtTop U)

end ComparisonTheorems.GeometricCanonicalBasis
