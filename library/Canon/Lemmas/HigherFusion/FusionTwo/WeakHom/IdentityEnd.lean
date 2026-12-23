import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Composite

/-!
# The identity on endomorphisms of the unit

* `CategoryTheory.Pseudofunctor.idEndIso`: the identity 2-functor on endomorphisms.
* `HigherFusion.LinearGrayCat.idHom`, `weakEndId`: the identity monoidal 2-functor, and its effect
  on the endomorphisms of the unit.
-/

universe w u v₁ u₁ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₃} [Bicategory.{w₃, v₃} B] (a : B)

/-- Identity squares put an endomorphism over itself. -/
theorem overCell_idNat {f g : a ⟶ a} (η : f ⟶ g) :
    (Pseudofunctor.id B).OverCell (idNat f) (idNat g) η η := by
  change η ▷ 𝟙 a ≫ (idNat g).hom = (idNat f).hom ≫ 𝟙 a ◁ η
  simp [idNat]

/-- The identity, as an equivalence to the value of the identity 2-functor. -/
abbrev idEquivalence : Bicategory.Equivalence a ((Pseudofunctor.id B).obj a) :=
  .id a

/-- The identity 2-functor induces the identity on endomorphisms. -/
def idEndIso : (Pseudofunctor.id B).endFunctor a ⋙ (idEquivalence a).endFunctor ≅
    𝟭 (EndMonoidal a) :=
  (Pseudofunctor.id B).endFunctorIsoOfSquares (idEquivalence a) (fun f => idNat f)
    (overCell_idNat a)

/-- The isomorphism is monoidal. -/
instance : NatTrans.IsMonoidal (idEndIso a).hom := by
  refine (Pseudofunctor.id B).isMonoidal_endFunctorIsoOfSquares _ _ _ ?_ fun f g => ?_
  · change 𝟙 (𝟙 a) ▷ 𝟙 a ≫ (idNat (𝟙 a)).hom =
      ((λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ 𝟙 (𝟙 a)) ≫ 𝟙 a ◁ 𝟙 (𝟙 a)
    simp [idNat, unitors_equal]
  · change 𝟙 (f ≫ g) ▷ 𝟙 a ≫ (idNat (f ≫ g)).hom =
      ((sqVPaste (idNat f) (idNat g)).hom ≫ 𝟙 a ◁ 𝟙 (f ≫ g)) ≫ 𝟙 a ◁ 𝟙 (f ≫ g)
    simp only [idNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory

/-- The squares of the isomorphism are identities. -/
theorem conjSquare_idEndIso (f : a ⟶ a) :
    (idEquivalence a).conjSquare ((idEndIso a).app f) = idNat f :=
  (idEquivalence a).conjSquare.apply_symm_apply _

end CategoryTheory.Pseudofunctor

namespace HigherFusion

open LinearGrayCat

variable {k : Type w} [Field k]

namespace LinearGrayCat

variable (C : LinearGrayCat.{w, u} k (Fin 1))

/-- The identity monoidal 2-functor. -/
abbrev idHom : MonoidalHomomorphism (C.monoidalBicategory 0) (C.monoidalBicategory 0) :=
  .ofData (SymBicatId.monoidalId _) (SymBicatId.monoidalId_hta1 _) (SymBicatId.monoidalId_hta2 _)

/-- The identity induces the identity on the endomorphisms of the unit. -/
def weakEndId : weakEndMap (idHom C) ≅ 𝟭 (C.EndUnit 0) :=
  Pseudofunctor.idEndIso (C.monoidalBicategory 0).tensorUnit.unit

/-- The isomorphism is monoidal. -/
instance : NatTrans.IsMonoidal (weakEndId C).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    (Pseudofunctor.idEndIso (C.monoidalBicategory 0).tensorUnit.unit).hom)

end LinearGrayCat

end HigherFusion
