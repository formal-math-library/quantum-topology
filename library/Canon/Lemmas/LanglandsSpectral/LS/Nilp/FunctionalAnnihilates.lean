import Canon.DerivedGeometry.SingularityFunctional
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageSmooth

/-!
# Functionals that annihilate images

The point of a functional annihilates the image of the classes along a map of algebras at a point
above it exactly if, in a field containing both values, every combination of classes of the source
that is the image of a class of the target has value zero.

## Main results

* `LanglandsSpectral.annihilatesImage_functionalPoint`;
* `LanglandsSpectral.exists_field_of_annihilatesImage`.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry DerivedGeometry.DG

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} {φ : R ⟶ R'}

/-- The ring map of a functional, with kernel its point. -/
theorem exists_evalHom_functionalPoint [Fact (IsSemifree R)] {K : Type u} [CommRing K] [IsDomain K]
    {θ : zeroHomology R →+* K} (Λ : singularityFunctionals θ) :
    ∃ F : SingularityRing R →+* K, RingHom.ker F = (functionalPoint θ Λ).asIdeal ∧
      F.comp (algebraMap (zeroHomology R) (SingularityRing R)) = θ ∧
      ∀ ξ, F (SymmetricAlgebra.ι _ _ ξ) = Λ.1 ξ :=
  letI : Algebra (zeroHomology R) K := θ.toAlgebra
  ⟨(SymmetricAlgebra.lift ({ toFun := Λ.1, map_add' := map_add Λ.1, map_smul' := Λ.2 } :
      DegreeTwoClass R →ₗ[zeroHomology R] K)).toRingHom, rfl,
    RingHom.ext fun r => AlgHom.commutes _ r, fun ξ => SymmetricAlgebra.lift_ι_apply _ ξ⟩

/-- **A functional that kills the images annihilates them at its point.** -/
theorem annihilatesImage_functionalPoint [Fact (IsSemifree R')] [Fact (IsSemifree R)]
    {K : Type u} [CommRing K] [IsDomain K] (hK : IsField K)
    (θ' : zeroHomology R' →+* K) {θ : zeroHomology R →+* K}
    (hθ : θ = θ'.comp (zeroHomologyMap φ).toRingHom) (Λ : singularityFunctionals θ)
    (h : ∀ (m : ℕ) (b : Fin m → zeroCycles R') (ξ : Fin m → DegreeTwoClass R)
      (ξ' : DegreeTwoClass R'), IsRelatedCombination φ b ξ ξ' →
        ∑ l, θ' (toZeroHomology R' (b l)) * Λ.1 (ξ l) = 0) :
    AnnihilatesImageAt φ (functionalPoint θ Λ) ⟨RingHom.ker θ', RingHom.ker_isPrime θ'⟩ := by
  obtain ⟨F, hker, hF, hι⟩ := exists_evalHom_functionalPoint Λ
  exact ⟨K, hK.toField, F, θ', hker, rfl, hF.trans hθ, fun m b ξ ξ' hb =>
    (Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (hι (ξ l))).trans (h m b ξ ξ' hb)⟩

/-- **A functional whose point annihilates the images kills them in a larger field.** -/
theorem exists_field_of_annihilatesImage [Fact (IsSemifree R')] [Fact (IsSemifree R)]
    {K : Type u} [CommRing K] [IsDomain K] (hK : IsField K)
    {θ : zeroHomology R →+* K}
    (Λ : singularityFunctionals θ) {q : PrimeSpectrum (zeroHomology R')}
    (h : AnnihilatesImageAt φ (functionalPoint θ Λ) q) :
    ∃ (L : Type u) (_ : Field L) (γ : K →+* L) (θ' : zeroHomology R' →+* L),
      RingHom.ker θ' = q.asIdeal ∧ γ.comp θ = θ'.comp (zeroHomologyMap φ).toRingHom ∧
      ∀ (m : ℕ) (b : Fin m → zeroCycles R') (ξ : Fin m → DegreeTwoClass R)
        (ξ' : DegreeTwoClass R'), IsRelatedCombination φ b ξ ξ' →
          ∑ l, θ' (toZeroHomology R' (b l)) * γ (Λ.1 (ξ l)) = 0 := by
  obtain ⟨K', _, evP, evQ, hP, hQ, hcomm, hsum⟩ := h
  obtain ⟨F, hker, hF, hι⟩ := exists_evalHom_functionalPoint Λ
  let := hK.toField
  obtain ⟨L, _, γ, γ', hγ⟩ := RingHom.exists_field_comp_eq_comp F evP (hker.trans hP.symm)
  have hγ' : ∀ x, γ (F x) = γ' (evP x) := fun x => DFunLike.congr_fun hγ x
  refine ⟨L, inferInstance, γ, γ'.comp evQ, ?_, ?_, fun m b ξ ξ' hb => ?_⟩
  · rw [RingHom.ker_comp_of_injective _ γ'.injective, hQ]
  · rw [← hF, ← RingHom.comp_assoc, hγ, RingHom.comp_assoc, hcomm, RingHom.comp_assoc]
  · have h0 := congrArg γ' (hsum m b ξ ξ' hb)
    rw [map_sum, map_zero] at h0
    refine (Finset.sum_congr rfl fun l _ => ?_).trans h0
    rw [map_mul, ← hγ', hι]
    rfl

end LanglandsSpectral

end
