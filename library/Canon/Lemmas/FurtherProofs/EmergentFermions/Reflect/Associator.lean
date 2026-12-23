import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Checks.MonoidalBicategory.Homomorphisms
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Transformation

/-!
# Associators pass back along a local equivalence

Let `P` be a homomorphism from a bicategory with a tensor product `T` to one with an associative
tensor product, with an equivalence `χ` between `P x ⊗ P y` and `P (T (x, y))`. If `P` is an
equivalence on every category of 1-morphisms, then `T` is associative too, with an associator over
the given one: the two ways from `(P x ⊗ P y) ⊗ P z` to `P (T (x, T (y, z)))` agree up to a natural
cell.

## Main definitions

* `FurtherProofs.EmergentFermions.compIdTrans`: the identity of `P`, between its composites with
  identities.
* `FurtherProofs.EmergentFermions.tripleLeft`, `FurtherProofs.EmergentFermions.tripleRight`: the
  comparisons of products of three objects.

## Main results

* `FurtherProofs.EmergentFermions.exists_associatorOver`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Pseudofunctor StrongTrans TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D] (P : A ⥤ᵖ D)

open Checks.MonoidalBicategory

/-- The identity of `P` as a transformation between its composites with identities. -/
def compIdTrans : P.comp (Pseudofunctor.id D) ⟶ (Pseudofunctor.id A).comp P :=
  recast (𝟙 P) (comp_id P).symm (id_comp P).symm (fun a => 𝟙 (P.obj a)) (fun f => idNat (P.map f))
    HEq.rfl HEq.rfl

variable {P} {T : A × A ⥤ᵖ A} {T' : D × D ⥤ᵖ D} (χ : (P.prod P).comp T' ⟶ T.comp P)

/-- The comparison `χ` of products beside an identity on the left: `(χ, 1)`. -/
def pairLeft : ((P.prod P).prod P).comp (T'.prod (Pseudofunctor.id D)) ⟶
    (T.prod (Pseudofunctor.id A)).comp (P.prod P) :=
  prodTransformation χ (compIdTrans P)

/-- The comparison `χ` of products beside an identity on the right: `(1, χ)`. -/
def pairRight :
    (((P.prod P).prod P).comp (Bicategory.Prod.reassoc D D D).toPseudofunctor).comp
        ((Pseudofunctor.id D).prod T') ⟶
      (Bicategory.Prod.reassoc A A A).toPseudofunctor.comp
        (((Pseudofunctor.id A).prod T).comp (P.prod P)) :=
  recast (preWhisker (Bicategory.Prod.reassoc A A A).toPseudofunctor
      (prodTransformation (compIdTrans P) χ))
    ((comp_assoc _ _ _).symm.trans
      (congrArg (·.comp ((Pseudofunctor.id D).prod T')) (reassoc_natural P P P).symm)) rfl
    (fun X => 𝟙 (P.obj X.1.1) ×ₘ χ.app (X.1.2, X.2))
    (fun f => Iso.prod (idNat (P.map f.1.1)) (χ.naturality (f.1.2 ×ₘ f.2))) HEq.rfl HEq.rfl

/-- The first half `χ ⊗ 1` of the comparison of products bracketed on the left. -/
def tripleLeft : ((P.prod P).prod P).comp (tensorLeftAssoc T') ⟶
    (T.prod (Pseudofunctor.id A)).comp ((P.prod P).comp T') :=
  assocSource (assocTarget (postWhisker (pairLeft χ) T'))

/-- The comparison `1 ⊗ χ, χ` of products bracketed on the right. -/
def tripleRight : ((P.prod P).prod P).comp (tensorRightAssoc T') ⟶ (tensorRightAssoc T).comp P :=
  assocSource (assocSource (assocTarget (postWhisker (pairRight χ) T'))) ≫
    assocTarget' (preWhisker (Bicategory.Prod.reassoc A A A).toPseudofunctor
      (assocSource' (assocTarget' (preWhisker ((Pseudofunctor.id A).prod T) χ))))

/-- **An associator passes back** along a homomorphism that is an equivalence on every category of
1-morphisms, with a given tensor product. -/
theorem exists_associatorOver (SD : TensorAssociator D) (T : A × A ⥤ᵖ A) (P : A ⥤ᵖ D)
    [∀ a b : A, (P.mapFunctor a b).IsEquivalence]
    (χ : Bicategory.Equivalence ((P.prod P).comp SD.tensor) (T.comp P)) :
    ∃ (a : Bicategory.Equivalence (tensorLeftAssoc T) (tensorRightAssoc T))
      (ω : ∀ x y z, AssocCell (S := ⟨T, a⟩) (S' := SD) χ.hom x y z),
      AssocCellNatural (S := ⟨T, a⟩) (S' := SD) χ.hom ω := by
  let E := assocTarget' (preWhisker (T.prod (Pseudofunctor.id A)) χ.hom)
  let θ := preWhisker ((P.prod P).prod P) SD.associator.hom ≫ tripleRight χ.hom
  have hχ (X : A × A) : Bicategory.IsEquivalence (χ.hom.app X) := (isEquivalence_app χ X).1
  have hE (X : (A × A) × A) : Bicategory.IsEquivalence ((tripleLeft χ.hom ≫ E).app X) :=
    (isEquivalence_map SD.tensor (isEquivalence_prod (hχ X.1) (isEquivalence_id _))).comp (hχ _)
  have hθ (X : (A × A) × A) : Bicategory.IsEquivalence (θ.app X) :=
    (isEquivalence_app SD.associator _).1.comp
      ((isEquivalence_map SD.tensor (isEquivalence_prod (isEquivalence_id _) (hχ _))).comp (hχ _))
  obtain ⟨a, ⟨m⟩⟩ := exists_equivalenceBetweenEnds P (tripleLeft χ.hom ≫ E) hE θ hθ
  let m' := (Bicategory.associator (tripleLeft χ.hom) E (postWhisker a.hom P)).symm ≪≫ m
  exact ⟨a, fun x y z => MonoidalBicategory.modIso m' ((x, y), z),
    fun f g h => m'.hom.as.naturality ((f ×ₘ g) ×ₘ h)⟩

end FurtherProofs.EmergentFermions

end
