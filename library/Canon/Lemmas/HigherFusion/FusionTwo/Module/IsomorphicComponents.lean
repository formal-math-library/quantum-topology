import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationComp
import Canon.Lemmas.HigherFusion.FusionTwo.Module.PrismCancel

/-!
# Module transformations with isomorphic components

The components of a module transformation may be replaced by isomorphic 1-morphisms: the squares
and the comparisons are carried along the isomorphisms.

## Main definitions

* `HigherFusion.ModuleTransformationSanity.withComponents`: the transformation with the new
  components.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTransformationSanity

open ModuleTwoFunctor ModuleTwoFunctorData ActionData

section Prism

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The two sides of a prism agree if they do so after its edges are replaced by isomorphic
ones. -/
theorem prism_of_iso {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ : B}
    {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
    {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
    {p p' : P₁ ⟶ P₂} {q q' : Q₁ ⟶ Q₂} {r r' : R₁ ⟶ R₂} {s s' : S₁ ⟶ S₂} {t t' : T₁ ⟶ T₂}
    (ω : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω' : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    {N : h₁ ≫ t ≅ s ≫ h₂} {Se : e₁ ≫ s ≅ p ≫ e₂} {Sd : d₁ ≫ t ≅ r ≫ d₂}
    {Sc : c₁ ≫ r ≅ q ≫ c₂} {Sa : p ≫ a₂ ≅ a₁ ≫ q}
    {N' : h₁ ≫ t' ≅ s' ≫ h₂} {Se' : e₁ ≫ s' ≅ p' ≫ e₂} {Sd' : d₁ ≫ t' ≅ r' ≫ d₂}
    {Sc' : c₁ ≫ r' ≅ q' ≫ c₂} {Sa' : p' ≫ a₂ ≅ a₁ ≫ q'}
    (h : e₁ ◁ N'.inv ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫ a₁ ◁ Sc'.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se'.hom ▷ h₂ ⊗≫ p' ◁ ω'.hom ⊗≫ Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _)
    (gp : p ≅ p') (gq : q ≅ q') (gr : r ≅ r') (gs : s ≅ s') (gt : t ≅ t')
    (hN : SquareComm N N' gs.hom gt.hom) (hSe : SquareComm Se Se' gp.hom gs.hom)
    (hSd : SquareComm Sd Sd' gr.hom gt.hom) (hSc : SquareComm Sc Sc' gq.hom gr.hom)
    (hSa : LegsComm Sa Sa' gp.hom gq.hom) :
    e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by
  have hN' : gs.hom ▷ h₂ ≫ N'.inv = N.inv ≫ h₁ ◁ gt.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, hN]
    simp
  unfold SquareComm at hSe hSc hSd
  unfold LegsComm at hSa
  refine (cancel_mono (whiskerLeftIso a₁ (whiskerRightIso (whiskerRightIso gq c₂) d₂)).hom).1 ?_
  calc
    _ = e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫
          a₁ ◁ (Sc.hom ≫ gq.hom ▷ c₂) ▷ d₂ := by
      rw [whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_hom]; bicategory
    _ = e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ (Sd.hom ≫ gr.hom ▷ d₂) ⊗≫
          a₁ ◁ Sc'.hom ▷ d₂ := by rw [← hSc]; bicategory
    _ = e₁ ◁ N.inv ⊗≫ (ω.hom ▷ t ≫ (a₁ ≫ c₁ ≫ d₁) ◁ gt.hom) ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
          a₁ ◁ Sc'.hom ▷ d₂ := by rw [← hSd]; bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ (N.inv ≫ h₁ ◁ gt.hom) ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
          a₁ ◁ Sc'.hom ▷ d₂ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ gs.hom ▷ h₂ ⊗≫ (e₁ ◁ N'.inv ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
          a₁ ◁ Sc'.hom ▷ d₂) := by rw [← hN']; bicategory
    _ = 𝟙 _ ⊗≫ (e₁ ◁ gs.hom ≫ Se'.hom) ▷ h₂ ⊗≫ p' ◁ ω'.hom ⊗≫
          Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ (gp.hom ▷ (e₂ ≫ h₂) ≫ p' ◁ ω'.hom) ⊗≫
          Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by rw [hSe]; bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫ (gp.hom ▷ a₂ ≫ Sa'.hom) ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [hSa, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_hom]; bicategory

end Prism

section Transformation

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {F G : Pseudofunctor M N}

/-- The pseudonatural transformation whose components are isomorphic to those of `t`. -/
def transOfIso (t : F ⟶ G) (g : ∀ m, F.obj m ⟶ G.obj m) (e : ∀ m, g m ≅ t.app m) : F ⟶ G where
  app := g
  naturality {m m'} f := whiskerLeftIso (F.map f) (e m') ≪≫ t.naturality f ≪≫
    whiskerRightIso (e m).symm (G.map f)
  naturality_naturality {m m' f f'} η := by
    have h := t.naturality_naturality η
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [← whisker_exchange_assoc, reassoc_of% h, whisker_exchange]
  naturality_id m := by
    have h := t.naturality_id m
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [← whisker_exchange, reassoc_of% h, whisker_exchange_assoc]
    simp
  naturality_comp {m m' m''} f f' := by
    have h := t.naturality_comp f f'
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [← whisker_exchange, reassoc_of% h, whisker_exchange_assoc]
    simp

end Transformation

section Module

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}
  (θ : Transformation F G) (g : ∀ m, F.obj m ⟶ G.obj m) (e : ∀ m, g m ≅ θ.trans.app m)

/-- The image of an isomorphism under the action of an identity. -/
abbrev actIso (c : C) {m m' : N} {x y : m ⟶ m'} (i : x ≅ y) :
    B.actHom (𝟙 c) x ≅ B.actHom (𝟙 c) y :=
  B.actHomIso (Iso.refl (𝟙 c)) i

/-- The comparison of a module transformation, carried to isomorphic components. -/
def comparisonOfIso (c : C) (m : M) :
    F.χApp c m ≫ g (A.actObj c m) ≅ B.actHom (𝟙 c) (g m) ≫ G.χApp c m :=
  whiskerLeftIso (F.χApp c m) (e (A.actObj c m)) ≪≫ θ.comparison c m ≪≫
    whiskerRightIso (actIso (B := B) c (e m)).symm (G.χApp c m)

/-- The squares of the new transformation are those of `θ` along the isomorphisms. -/
theorem transOfIso_squareComm {m m' : M} (x : m ⟶ m') :
    SquareComm ((transOfIso θ.trans g e).naturality x) (θ.trans.naturality x)
      (e m).hom (e m').hom := by
  simp [SquareComm, transOfIso]

/-- The comparisons of the new transformation are those of `θ` along the isomorphisms. -/
theorem comparisonOfIso_squareComm (c : C) (m : M) :
    SquareComm (comparisonOfIso θ g e c m) (θ.comparison c m) (actIso (B := B) c (e m)).hom
      (e (A.actObj c m)).hom := by
  simp [SquareComm, comparisonOfIso]

/-- The module transformation whose components are isomorphic to those of `θ`. -/
def withComponents : Transformation F G where
  trans := transOfIso θ.trans g e
  comparison := comparisonOfIso θ g e
  comparison_naturality {c c' m m'} f x := by
    have hθ : SquareComm (pasteNat (F.χNat f x) (θ.trans.naturality (A.actHom f x)))
        (pasteNat (B.actNat (idNat f) (θ.trans.naturality x)) (G.χNat f x))
        (θ.comparison c m).hom (θ.comparison c' m').hom := θ.comparison_naturality f x
    have h := ((transOfIso_squareComm θ g e (A.actHom f x)).whiskerLeft (F.χNat f x)).comp <|
      hθ.comp <| SquareComm.inv
        (whiskerRightIso (actIso (B := B) c (e m)) (G.χApp c m))
        (whiskerRightIso (actIso (B := B) c' (e m')) (G.χApp c' m'))
        ((B.actNat_squareComm₂ (idNat f) (transOfIso_squareComm θ g e x)).whiskerRight
          (G.χNat f x))
    exact h
  assoc_axiom a b m := by
    let ι := Iso.refl (𝟙 a ≫ 𝟙 a)
    exact prism_of_iso (F.ω a b m) (G.ω a b m)
      (N' := θ.trans.naturality (A.assocApp a b m)) (Se' := θ.comparison (MC.tensorObj a b) m)
      (Sd' := θ.comparison a (A.actObj b m)) (Sc' := B.actNat ι (θ.comparison b m))
      (Sa' := B.assocIdNat a b (θ.trans.app m)) (θ.assoc_axiom a b m)
      (actIso (B := B) _ (e m)) (actIso (B := B) a (actIso (B := B) b (e m)))
      (actIso (B := B) a (e (A.actObj b m))) (e _) (e _)
      (transOfIso_squareComm θ g e (A.assocApp a b m))
      (comparisonOfIso_squareComm θ g e _ m) (comparisonOfIso_squareComm θ g e a _)
      (B.actNat_squareComm₂ ι (comparisonOfIso_squareComm θ g e b m))
      (B.assocIdNat_legsComm a b (e m).hom)
  unit_axiom m := by
    let U := MC.tensorUnit.unit
    have key := core_unitPrism_transfer (F.γ m) (G.γ m)
      ((transOfIso θ.trans g e).naturality (A.unitApp m)) (comparisonOfIso θ g e U m)
      (B.unitNat (g m)) (θ.trans.naturality (A.unitApp m)) (θ.comparison U m)
      (B.unitNat (θ.trans.app m)) (θ.unit_axiom m)
      (transOfIso_squareComm θ g e (A.unitApp m)) (comparisonOfIso_squareComm θ g e U m)
      (B.unit.hom.naturality_naturality (e m).hom)
    exact (cancel_mono (whiskerRightIso (whiskerRightIso
      (actIso (B := B) U (e m)) (G.χApp U m)) (G.map (A.unitApp m))).hom).1 key

end Module

end HigherFusion.ModuleTransformationSanity
