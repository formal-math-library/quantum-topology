import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf

/-!
# Restrictions of constant sheaves to open substacks

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_restriction_constantSystem_iso`: a constant Weil sheaf
  restricts to the constant Weil sheaf with the same Frobenius automorphism.
* `FurtherNotions.WebsterWilliamson.nonempty_restriction_constantSheaf_iso`: the constant `ℓ`-adic sheaf
  restricts to the constant `ℓ`-adic sheaf.
-/

open CategoryTheory WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

/-- A constant Weil sheaf restricts to the constant Weil sheaf with the same action of the Frobenius
automorphism. -/
theorem nonempty_restriction_constantSystem_iso [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
    (U : OpenPart S) {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) :
    Nonempty ((Weil.restriction F U R).obj (Weil.constantSystem S F θ) ≅
      Weil.constantSystem (Weil.openSubstack U) F θ) := by
  let e : Weil.constantSheaf S F R ⋙ Weil.sheafRestriction F U R ≅
      Weil.constantSheaf (Weil.openSubstack U) F R :=
    NatIso.ofComponents fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents fun p ↦
        Iso.refl (ModuleCat.of R (LocallyConstant (PrimeSpectrum p.unop.ring) M)))
  exact ⟨ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (Functor.isoWhiskerLeft M e)
    (NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      ModuleCat.hom_ext (LinearMap.ext fun
        (s : LocallyConstant (PrimeSpectrum p.unop.ring) (M.obj m)) ↦
          LocallyConstant.ext fun _ ↦ rfl))))))⟩

/-- The constant `ℓ`-adic sheaf restricts to the constant `ℓ`-adic sheaf. -/
theorem nonempty_restriction_constantSheaf_iso [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S) :
    Nonempty ((Adic.restriction F E U).obj (Adic.constantSheaf S F E) ≅
      Adic.constantSheaf (Weil.openSubstack U) F E) :=
  (nonempty_restriction_constantSystem_iso U _).map (ObjectProperty.isoMk _)

end FurtherNotions.WebsterWilliamson
