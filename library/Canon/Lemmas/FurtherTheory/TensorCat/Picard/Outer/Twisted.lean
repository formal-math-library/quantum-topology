/-
The bimodule category `M_F` of a tensor autoequivalence `F`, and the products of these.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Intertwiner
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Restrict
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.TC.Adjunction

/-!
# The outer bimodule categories `M_F`

For a tensor functor `F : D ⥤ A` the category `A` with `X · m · Y = X ⊗ m ⊗ F Y` is a bimodule
category `M_F`, which as a left module category is `A`.

* `FurtherTheory.OuterTwist.twisted F hF`: the bimodule category `M_F`.
* `FurtherTheory.OuterTwist.Intertwiner.hom`: the bimodule functor `a ↦ a ⊙ₗ x` out of `M_F` given
  by an intertwiner on `x`.
* `FurtherTheory.OuterTwist.twistedComposite`: `M_F ⊠ M_G` is `M_{F ∘ G}`, by `(m, n) ↦ m ⊗ F n`.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A C D : FinTensorCat.{w, v, u} k}

/-- The bimodule category `M_F` of a tensor functor `F : D ⥤ A`: the category `A` with
`X · m · Y = X ⊗ m ⊗ F Y`. -/
abbrev twisted (F : D.carrier ⥤ A.carrier) [F.Monoidal] (hF : IsRightExactLinear k F) :
    FinBimodCat k A D :=
  restrictRight F hF (FinBimodCat.regular A)

/-- An intertwiner on `x` gives the bimodule functor `a ↦ a ⊙ₗ x` out of `M_F`. -/
def Intertwiner.hom {F : D.carrier ⥤ A.carrier} [F.Monoidal] (hF : IsRightExactLinear k F)
    {M : FinBimodCat k A D} {x : M.carrier} (θ : Intertwiner F x) : twisted F hF ⟶ M where
  toFunctor := (MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj x
  leftLinear :=
    BalancedFunctor.ofLeftAction.leftLinear k A.carrier M.carrier M.leftAction_bilinear x
  rightLinear :=
    letI := restrictRightAction F A.carrier
    rightLinearOfLaxLineator _ (fun a d => θ.lineator a d)
      (fun a _ _ f => θ.lineator_naturality_right a f) (fun g d => θ.lineator_naturality_left g d)
      (fun a d d' => θ.lineator_associativity a (θ.tensor d d'))
      (fun a => θ.lineator_unitality a θ.unit)
  isRightExactLinear := M.leftAction_bilinear.2 x
  middle a (b : A.carrier) d := by
    change (α_ a b (F.obj d)).hom ⊵ₗ x ≫ (αₗ a (b ⊗ F.obj d) x).hom ≫
        a ⊴ₗ (θ.lineator b d).inv =
      (θ.lineator (a ⊗ b) d).inv ≫ (αₗ a b x).hom ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso a (b ⊙ₗ x) d).hom
    rw [Iso.eq_inv_comp, ← reassoc_of% θ.lineator_middle a b d,
      MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]

/-- Restricting the right action twice is restricting it along the composite, by the identity. -/
def restrictRightComp {D' D'' : FinTensorCat.{w, v, u} k} (G : D''.carrier ⥤ D'.carrier)
    [G.Monoidal] (hG : IsRightExactLinear k G) (F : D'.carrier ⥤ D.carrier) [F.Monoidal]
    (hF : IsRightExactLinear k F) (M : FinBimodCat k A D) :
    restrictRight G hG (restrictRight F hF M) ⟶ restrictRight (G ⋙ F) (hG.comp hF) M where
  toFunctor := 𝟭 M.carrier
  leftLinear := leftLinearId
  rightLinear :=
    @rightLinearOfLineator D''.carrier _ _ M.carrier M.carrier _ _
      (restrictRight G hG (restrictRight F hF M)).rightAction
      (restrictRight (G ⋙ F) (hG.comp hF) M).rightAction (𝟭 M.carrier)
      (fun m d => Iso.refl (m ⊙ᵣ F.obj (G.obj d)))
      (fun m _ _ f => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun f d => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun m d d' => by
        change 𝟙 _ ≫ m ⊴ᵣ δ (G ⋙ F) d d' ≫ (αᵣ m (F.obj (G.obj d)) (F.obj (G.obj d'))).hom =
          (m ⊴ᵣ F.map (δ G d d') ≫ m ⊴ᵣ δ F (G.obj d) (G.obj d') ≫
            (αᵣ m (F.obj (G.obj d)) (F.obj (G.obj d'))).hom) ≫ 𝟙 _ ≫ (𝟙 _) ⊵ᵣ F.obj (G.obj d')
        simp)
      (fun m => by
        change 𝟙 _ ≫ m ⊴ᵣ η (G ⋙ F) ≫ (ρᵣ m).hom =
          m ⊴ᵣ F.map (η G) ≫ m ⊴ᵣ η F ≫ (ρᵣ m).hom
        simp)
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle a m d := by
    change (BimoduleCategory.middleAssocIso a m (F.obj (G.obj d))).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ (𝟙 _) ⊵ᵣ F.obj (G.obj d) ≫
        (BimoduleCategory.middleAssocIso a m (F.obj (G.obj d))).hom
    simp

/-- The product `M_F ⊠ M_G` is `M_{F ∘ G}`, by `(m, n) ↦ m ⊗ F n`. -/
def twistedComposite (F : D.carrier ⥤ A.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
    (G : C.carrier ⥤ D.carrier) [G.Monoidal] (hG : IsRightExactLinear k G) :
    FinBimodCat.Composite (twisted F hF) (twisted G hG) (twisted (G ⋙ F) (hG.comp hF)) :=
  (compositeRestrictRight (FinBimodCat.Composite.rightUnit (twisted F hF)) G hG).postcomp
    (restrictRightComp G hG F hF (FinBimodCat.regular A))
    (inferInstanceAs (𝟭 A.carrier).IsEquivalence)

/-- The product functor is `(m, n) ↦ m ⊗ F n`. -/
theorem twistedComposite_obj (F : D.carrier ⥤ A.carrier) [F.Monoidal]
    (hF : IsRightExactLinear k F) (G : C.carrier ⥤ D.carrier) [G.Monoidal]
    (hG : IsRightExactLinear k G) (m : A.carrier) (n : D.carrier) :
    ((twistedComposite F hF G hG).functor.functor.obj m).obj n = (m ⊗ F.obj n : A.carrier) :=
  rfl

/-- A bimodule category that is `A` as a left module category is `M_F` for a tensor functor `F`. -/
theorem exists_twisted_isEquivalent (M : FinBimodCat k A D)
    (h : IsModuleEquivalent k A.carrier M.carrier A.carrier) :
    ∃ (F : D.carrier ⥤ A.carrier) (_ : F.Monoidal) (hF : IsRightExactLinear k F),
      (twisted F hF).IsEquivalent M := by
  obtain ⟨Φ, _, -, -, hΦ⟩ := h
  let x : M.carrier := Φ.objPreimage (𝟙_ A.carrier)
  let L : A.carrier ⥤ M.carrier := (MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj x
  let i : Φ.obj x ≅ 𝟙_ A.carrier := Φ.objObjPreimageIso _
  let e : L ⋙ Φ ≅ 𝟭 A.carrier := NatIso.ofComponents
    (fun a => (Functor.LeftLinear.μₗIso Φ a x).symm ≪≫ whiskerLeftIso a i ≪≫ ρ_ a)
    (fun {a b} f => by
      change Φ.map (f ⊵ₗ x) ≫ δₗ Φ b x ≫ b ◁ i.hom ≫ (ρ_ b).hom =
        (δₗ Φ a x ≫ a ◁ i.hom ≫ (ρ_ a).hom) ≫ f
      have h := δₗ_naturality_left Φ f x
      rw [reassoc_of% h]
      change _ ≫ f ▷ Φ.obj x ≫ b ◁ i.hom ≫ (ρ_ b).hom = _
      rw [← whisker_exchange_assoc, rightUnitor_naturality]
      simp)
  have : (L ⋙ Φ).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have hL : L.IsEquivalence := Functor.isEquivalence_of_comp_right L Φ
  let R : D.carrier ⥤ M.carrier :=
    (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj x
  let θ : Exchange (R ⋙ L.inv) x :=
    { iso := fun d => (L.asEquivalence.counitIso.app (x ⊙ᵣ d)).symm
      naturality := fun {d d'} f => L.asEquivalence.counitIso.inv.naturality (x ⊴ᵣ f) }
  obtain ⟨_, φ, -⟩ := θ.exists_intertwiner (Functor.FullyFaithful.ofFullyFaithful L)
  exact ⟨R ⋙ L.inv, inferInstance, (M.rightAction_bilinear.2 x).comp
    (IsRightExactLinear.inverse L.asEquivalence (M.leftAction_bilinear.2 x)), φ.hom _, hL⟩

end FurtherTheory.OuterTwist
