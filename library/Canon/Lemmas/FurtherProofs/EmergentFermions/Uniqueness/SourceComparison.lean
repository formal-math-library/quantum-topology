import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.NormalForm

/-!
# Comparisons of tensor products on the source

Let an injective homomorphism of groups keep the central involution. Its functor between the
deloopings does not change the objects of the braided category. So a comparison of the tensor
products along the functor, with associativity cells, gives one along the identity of the source,
and an automorphism of this identity gives one of the functor.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.sourceTrans`: the comparison on the source.
* `FurtherProofs.EmergentFermions.FermionDelooping.sourceCell`: its associativity cells.
* `FurtherProofs.EmergentFermions.FermionDelooping.relabelTrans`: the automorphism of the functor.
-/

universe w' w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping Bicategory.TensorComparison

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} {K' : Type w'} [Group K']
  {c' : CentralInvolution K'}

section Squares

variable (P : LineCrossing F) {x : AssociatorCochain c} {y : AssociatorCochain c'}
  {J : Pseudofunctor (FermionDelooping F c) (FermionDelooping F c')}

/-- The naturality of associativity cells, read in the category. -/
theorem assocCellNatural_iff {Λ : (J.prod J).comp (tensorAssociator P y).tensor ⟶
      (tensorAssociator P x).tensor.comp J} (ω : ∀ A B C, AssocCell Λ A B C) :
    AssocCellNatural Λ ω ↔ ∀ ⦃A B C A' B' C' : FermionDelooping F c⦄ (f : A ⟶ A') (g : B ⟶ B')
      (k : C ⟶ C'), ((Hom.obj (J.map f) ⊗ Hom.obj (J.map g)) ⊗ Hom.obj (J.map k)) ◁
          mor (ω A' B' C').hom ≫
        (crossPair (assocSquare P y (J.map f) (J.map g) (J.map k)) (crossPair (squareTensor
          (ρ_ (Hom.obj (J.map f)) ≪≫ (λ_ (Hom.obj (J.map f))).symm) (morIso (χNat Λ g k)))
            (morIso (χNat Λ f ((tensorAssociator P x).tensorHom g k))))).hom =
        (crossPair (squareTensor (morIso (χNat Λ f g))
          (ρ_ (Hom.obj (J.map k)) ≪≫ (λ_ (Hom.obj (J.map k))).symm)) (crossPair
            (morIso (χNat Λ ((tensorAssociator P x).tensorHom f g) k))
              (morIso (J.mapSquare ((tensorAssociator P x).assocNat f g k))))).hom ≫
          mor (ω A B C).hom ▷ Hom.obj (J.map ((tensorAssociator P x).tensorHom f
            ((tensorAssociator P x).tensorHom g k))) :=
  Iff.rfl

/-- The naturality of isomorphisms of comparisons, read in the category. -/
theorem squareComm_comparison_iff {Λ Λ' : (J.prod J).comp (tensorAssociator P y).tensor ⟶
      (tensorAssociator P x).tensor.comp J} (σ : J ⟶ J) {A B A' B' : FermionDelooping F c}
    (f : A ⟶ A') (g : B ⟶ B')
    (m : ∀ A B, χApp Λ A B ≫ σ.app ((tensorAssociator P x).tensorObj A B) ≅
      (tensorAssociator P y).tensorHom (σ.app A) (σ.app B) ≫ χApp Λ' A B) :
    Bicategory.SquareComm (Bicategory.pasteNat (χNat Λ f g)
        (σ.naturality ((tensorAssociator P x).tensorHom f g)))
      (Bicategory.pasteNat ((tensorAssociator P y).tensorNat (σ.naturality f) (σ.naturality g))
        (χNat Λ' f g)) (m A B).hom (m A' B').hom ↔
      (Hom.obj (J.map f) ⊗ Hom.obj (J.map g)) ◁ mor (m A' B').hom ≫
          (crossPair (squareTensor (morIso (σ.naturality f)) (morIso (σ.naturality g)))
            (morIso (χNat Λ' f g))).hom =
        (crossPair (morIso (χNat Λ f g)) (morIso (σ.naturality
          ((tensorAssociator P x).tensorHom f g)))).hom ≫
            mor (m A B).hom ▷ Hom.obj (J.map ((tensorAssociator P x).tensorHom f g)) :=
  Iff.rfl

end Squares

variable {φ : K →* K'} {hφ : φ c.elt = c'.elt}

/-- A comparison of tensor products along an injective homomorphism as one on the source. -/
def sourceTrans (h : Function.Injective φ)
    (Λ : ((relabel F φ hφ).prod (relabel F φ hφ)).comp (tensor (F.steps c')) ⟶
      (tensor (F.steps c)).comp (relabel F φ hφ)) :
    tensorPair F c ⟶ (tensor (F.steps c)).comp (Pseudofunctor.id _) where
  app X := ⟨Hom.obj (Λ.app X), (Hom.isStep (Λ.app X)).imp id fun ⟨e, he, hf⟩ =>
    ⟨e, he, h (hf.trans ((congrArg _ (map_mul φ _ _).symm).trans
      (CentralInvolution.map_shift φ hφ _ _).symm))⟩⟩
  naturality f := ⟨(Λ.naturality f).hom, (Λ.naturality f).inv, (Λ.naturality f).hom_inv_id,
    (Λ.naturality f).inv_hom_id⟩
  naturality_naturality η := Λ.naturality_naturality η
  naturality_id X := by
    have h := Λ.naturality_id X
    let n : (𝟙_ M ⊗ 𝟙_ M) ⊗ Hom.obj (Λ.app X) ⟶ Hom.obj (Λ.app X) ⊗ (𝟙_ M ⊗ 𝟙_ M) :=
      (Λ.naturality (𝟙 X)).hom
    change n ≫ Hom.obj (Λ.app X) ◁ ((λ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M)) =
      ((𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom) ▷ Hom.obj (Λ.app X) ≫
        (λ_ (Hom.obj (Λ.app X))).hom ≫ (ρ_ (Hom.obj (Λ.app X))).inv at h
    exact h
  naturality_comp {X Y Z} f g := by
    have h := Λ.naturality_comp f g
    let n {X Y : FermionDelooping F c × FermionDelooping F c} (f : X ⟶ Y) :
        (Hom.obj f.1 ⊗ Hom.obj f.2) ⊗ Hom.obj (Λ.app Y) ⟶
          Hom.obj (Λ.app X) ⊗ (Hom.obj f.1 ⊗ Hom.obj f.2) := (Λ.naturality f).hom
    let nfg : ((Hom.obj f.1 ⊗ Hom.obj g.1) ⊗ (Hom.obj f.2 ⊗ Hom.obj g.2)) ⊗ Hom.obj (Λ.app Z) ⟶
        Hom.obj (Λ.app X) ⊗ ((Hom.obj f.1 ⊗ Hom.obj g.1) ⊗ (Hom.obj f.2 ⊗ Hom.obj g.2)) :=
      (Λ.naturality (f ≫ g)).hom
    change nfg ≫ Hom.obj (Λ.app X) ◁ (tensorμ (Hom.obj f.1) (Hom.obj g.1) (Hom.obj f.2)
        (Hom.obj g.2) ≫ 𝟙 _) =
      ((𝟙 (Hom.obj f.1 ⊗ Hom.obj g.1) ⊗ₘ 𝟙 (Hom.obj f.2 ⊗ Hom.obj g.2)) ≫
        tensorμ (Hom.obj f.1) (Hom.obj g.1) (Hom.obj f.2) (Hom.obj g.2)) ▷ Hom.obj (Λ.app Z) ≫
          (α_ _ _ _).hom ≫ (Hom.obj f.1 ⊗ Hom.obj f.2) ◁ n g ≫ (α_ _ _ _).inv ≫
            n f ▷ (Hom.obj g.1 ⊗ Hom.obj g.2) ≫ (α_ _ _ _).hom at h
    exact h

/-- Its components are equivalences if those of the given comparison are. -/
theorem isEquivalence_sourceTrans_app (h : Function.Injective φ)
    (Λ : ((relabel F φ hφ).prod (relabel F φ hφ)).comp (tensor (F.steps c')) ⟶
      (tensor (F.steps c)).comp (relabel F φ hφ)) (hΛ : ∀ X, Bicategory.IsEquivalence (Λ.app X))
    (X : FermionDelooping F c × FermionDelooping F c) :
    Bicategory.IsEquivalence ((sourceTrans h Λ).app X) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hΛ X
  exact ⟨⟨Hom.obj g, (Hom.isStep g).imp id fun ⟨e, he, hg⟩ => ⟨e, he, h ((map_mul φ _ _).trans
    (hg.trans (CentralInvolution.map_shift φ hφ _ _).symm))⟩⟩,
    ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩, ⟨⟨ε.hom, ε.inv, ε.hom_inv_id, ε.inv_hom_id⟩⟩⟩

section Cells

variable (P : LineCrossing F) {x : AssociatorCochain c} {y : AssociatorCochain c'}
  (h : Function.Injective φ)
  {Λ : ((relabel F φ hφ).prod (relabel F φ hφ)).comp (tensor (F.steps c')) ⟶
      (tensor (F.steps c)).comp (relabel F φ hφ)}

/-- The associativity cells on the source. -/
def sourceCell (ω : ∀ A B C, AssocCell (S := tensorAssociator P x) (S' := tensorAssociator P y)
    Λ A B C) (A B C : FermionDelooping F c) : AssocCell (S := tensorAssociator P x)
      (S' := tensorAssociator P (y.pullback φ hφ)) (sourceTrans h Λ) A B C :=
  ⟨(ω A B C).hom, (ω A B C).inv, (ω A B C).hom_inv_id, (ω A B C).inv_hom_id⟩

theorem sourceCell_natural {ω : ∀ A B C, AssocCell (S := tensorAssociator P x)
      (S' := tensorAssociator P y) Λ A B C}
    (hω : AssocCellNatural (S := tensorAssociator P x) (S' := tensorAssociator P y) Λ ω) :
    AssocCellNatural (S := tensorAssociator P x) (S' := tensorAssociator P (y.pullback φ hφ))
      (sourceTrans h Λ) (sourceCell P h ω) := by
  have e := (assocCellNatural_iff P ω).1 hω
  intro A B C A' B' C' f g k
  refine (assocCellNatural_iff P (J := Pseudofunctor.id _) (x := x) (y := y.pullback φ hφ)
    (sourceCell P h ω)).2 (fun A B C A' B' C' f g k => ?_) f g k
  have e' := e f g k
  exact e'

end Cells

/-- An automorphism of the identity of the source as one of the functor. -/
def relabelTrans (θ : Pseudofunctor.id (FermionDelooping F c) ⟶ Pseudofunctor.id _) :
    relabel F φ hφ ⟶ relabel F φ hφ where
  app k := (relabel F φ hφ).map (θ.app k)
  naturality f := ⟨(θ.naturality f).hom, (θ.naturality f).inv, (θ.naturality f).hom_inv_id,
    (θ.naturality f).inv_hom_id⟩
  naturality_naturality η := θ.naturality_naturality η
  naturality_id k := θ.naturality_id k
  naturality_comp f g := θ.naturality_comp f g

end FurtherProofs.EmergentFermions.FermionDelooping

end
