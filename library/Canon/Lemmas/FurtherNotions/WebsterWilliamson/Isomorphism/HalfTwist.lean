import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Constructible
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Squares
import Canon.StatementNotions.WebsterWilliamson.Adic.HalfTwist

/-!
# Half twists of inverse images

The inverse image of complexes under a smooth map of quotient stacks commutes with half twists.

## Main definitions

* `FurtherNotions.WebsterWilliamson.halfTwistMapIso`, `FurtherNotions.WebsterWilliamson.twistShiftMapIso`
-/

open CategoryTheory Functor WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Squares

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] {T : A ⥤ B}
  {T' : A' ⥤ B'} {L : A ⥤ A'} {L' : B ⥤ B'} (α : L ⋙ T' ≅ T ⋙ L')

/-- The restrictions to full subcategories of functors that correspond to each other. -/
def liftSquare {P : ObjectProperty A} {Q : ObjectProperty B} {P' : ObjectProperty A'}
    {Q' : ObjectProperty B'} (h₁ : ∀ X, P' ((P.ι ⋙ L).obj X)) (h₂ : ∀ X, Q' ((P'.ι ⋙ T').obj X))
    (h₃ : ∀ X, Q ((P.ι ⋙ T).obj X)) (h₄ : ∀ X, Q' ((Q.ι ⋙ L').obj X)) :
    P'.lift _ h₁ ⋙ Q'.lift _ h₂ ≅ Q.lift _ h₃ ⋙ Q'.lift _ h₄ :=
  (Q'.fullyFaithfulι.whiskeringRight _).preimageIso (isoWhiskerLeft P.ι α)

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [Preadditive A] [Preadditive B]
  [Preadditive A'] [Preadditive B'] [Linear R A] [Linear R B] [Linear R A'] [Linear R B']
  [T.Additive] [T.Linear R] [T'.Additive] [T'.Linear R] [L.Additive] [L.Linear R] [L'.Additive]
  [L'.Linear R]

variable (R K) in
/-- The extension of scalars of a composite of functors, on the original category. -/
def ofKaroubiCompIso (L : A ⥤ A') (T' : A' ⥤ B') [L.Additive] [L.Linear R] [T'.Additive]
    [T'.Linear R] : (ScalarExtension.of R K A ⋙ Idempotents.toKaroubi _) ⋙
        ScalarExtension.mapKaroubi R K L ⋙ ScalarExtension.mapKaroubi R K T' ≅
      (L ⋙ T') ⋙ ScalarExtension.of R K B' ⋙ Idempotents.toKaroubi _ :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (ScalarExtension.ofKaroubiIso K L) _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft L (ScalarExtension.ofKaroubiIso K T') ≪≫
      (Functor.associator _ _ _).symm

variable (K) in
/-- The extensions of scalars of functors that correspond to each other. -/
def mapKaroubiSquare : ScalarExtension.mapKaroubi R K L ⋙ ScalarExtension.mapKaroubi R K T' ≅
    ScalarExtension.mapKaroubi R K T ⋙ ScalarExtension.mapKaroubi R K L' :=
  ScalarExtension.karoubiNatIso (ofKaroubiCompIso R K L T' ≪≫ isoWhiskerRight α _ ≪≫
    (ofKaroubiCompIso R K T L').symm)

end Squares

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
  (F : Type) [Field F] [Algebra k F]

/-- The inverse image of Weil systems commutes with the twists by units. -/
def unitTwistMapIso [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ) :
    Weil.unitTwist T F u ⋙ Weil.inverseImage F hφ R ≅
      Weil.inverseImage F hφ R ⋙ Weil.unitTwist S F u :=
  NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (Iso.refl _)
    (NatTrans.ext (funext fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))))))) fun _ ↦
        ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
          ((Category.comp_id _).trans (Category.id_comp _).symm))

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} (r : SquareRoot E k) (d : ℤ)

/-- The inverse image of `ℓ`-adic systems commutes with the half twists. -/
def sheafTwistMapIso : Adic.sheafTwist T F r d ⋙ adicInverseImage F hφ E ≅
    adicInverseImage F hφ E ⋙ Adic.sheafTwist S F r d :=
  liftSquare (unitTwistMapIso hφ F (r.1 ^ (-d))) _ _ _ _

variable [S.IsAlgebraic] [T.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- The inverse image of lattices commutes with the half twists. -/
def latticeTwistMapIso : Adic.latticeTwist T F r d ⋙ latticeInverseImage F hφ E ≅
    latticeInverseImage F hφ E ⋙ Adic.latticeTwist S F r d :=
  liftSquare (derivedSquare (sheafTwistMapIso hφ F r d)) _ _ _ _

/-- The inverse image of complexes commutes with the half twists. -/
def halfTwistMapIso : Adic.halfTwist T F r d ⋙ complexInverseImage F hφ E ≅
    complexInverseImage F hφ E ⋙ Adic.halfTwist S F r d :=
  mapKaroubiSquare (latticeTwistMapIso hφ F r d) _

/-- The inverse image of complexes commutes with the functors `⟨d⟩`. -/
def twistShiftMapIso : Adic.twistShift T F r d ⋙ complexInverseImage F hφ E ≅
    complexInverseImage F hφ E ⋙ Adic.twistShift S F r d :=
  compSquare (halfTwistMapIso hφ F r d) ((complexInverseImage F hφ E).commShiftIso d)

end FurtherNotions.WebsterWilliamson
