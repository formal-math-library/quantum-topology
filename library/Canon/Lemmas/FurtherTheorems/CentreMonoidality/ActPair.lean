/-
The actions on a product of bimodule categories, read through morphisms to pairs.
-/
import Canon.Lemmas.TensorCat.ExternalProductTransport

/-!
# The actions on a product, through pairs

Let `E` present `P` as the product of the bimodule categories `M` and `N`. A morphism
`u : p ⟶ m ⊠ n` gives `(a₁ ⊠ a₂) ⊙ₗ p ⟶ (a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n)` and, on the right,
`p ⊙ᵣ (b₁ ⊠ b₂) ⟶ (m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂)`. These morphisms are natural and take the associators, the
unitors and the middle associators of `P` to the pairs of those of `M` and `N`.

* `FurtherTheorems.CentreMonoidality.pairLeft`, `.pairRight`: the two morphisms;
* `.actionHomRight_pairLeft`, `.actionHomLeft_pairLeft`, `.associator_pairLeft`,
  `.unitor_pairLeft`, and the same for `pairRight`; `.middle_pairRight_pairLeft`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B} (E : FinBimodCat.ExternalProduct M N TA TB P)
  {p q : P.carrier} {m m' : M.carrier} {n n' : N.carrier}

/-- The left action on a morphism to a pair. -/
def pairLeft (a₁ : A₁.carrier) (a₂ : A₂.carrier) (u : p ⟶ (E.functor.obj m).obj n) :
    TA.functor.obj (a₁, a₂) ⊙ₗ p ⟶ (E.functor.obj (a₁ ⊙ₗ m)).obj (a₂ ⊙ₗ n) :=
  TA.functor.obj (a₁, a₂) ⊴ₗ u ≫ (E.leftIso a₁ a₂ m n).inv

/-- The right action on a morphism to a pair. -/
def pairRight (u : p ⟶ (E.functor.obj m).obj n) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    p ⊙ᵣ TB.functor.obj (b₁, b₂) ⟶ (E.functor.obj (m ⊙ᵣ b₁)).obj (n ⊙ᵣ b₂) :=
  u ⊵ᵣ TB.functor.obj (b₁, b₂) ≫ (E.rightIso m n b₁ b₂).inv

variable {E}

/-- Morphisms that are pairs compose. -/
theorem comp_pair {r : P.carrier} {m'' : M.carrier} {n'' : N.carrier}
    {u : p ⟶ (E.functor.obj m).obj n} {v : q ⟶ (E.functor.obj m').obj n'}
    {w : r ⟶ (E.functor.obj m'').obj n''} {γ : p ⟶ q} {γ' : q ⟶ r} {f : m ⟶ m'} {g : n ⟶ n'}
    {f' : m' ⟶ m''} {g' : n' ⟶ n''} (h : γ ≫ v = u ≫ bimap E.functor f g)
    (h' : γ' ≫ w = v ≫ bimap E.functor f' g') :
    (γ ≫ γ') ≫ w = u ≫ bimap E.functor (f ≫ f') (g ≫ g') := by
  rw [Category.assoc, h', reassoc_of% h, bimap_comp]

/-- The left action of an object on a morphism that is a pair. -/
theorem actionHomRight_pairLeft (a₁ : A₁.carrier) (a₂ : A₂.carrier)
    {u : p ⟶ (E.functor.obj m).obj n} {v : q ⟶ (E.functor.obj m').obj n'} {γ : p ⟶ q}
    {f : m ⟶ m'} {g : n ⟶ n'} (h : γ ≫ v = u ≫ bimap E.functor f g) :
    TA.functor.obj (a₁, a₂) ⊴ₗ γ ≫ pairLeft E a₁ a₂ v =
      pairLeft E a₁ a₂ u ≫ bimap E.functor (a₁ ⊴ₗ f) (a₂ ⊴ₗ g) := by
  rw [pairLeft, pairLeft, ← MonoidalLeftAction.actionHomRight_comp_assoc, h,
    MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← reassoc_of% (E.bimap_leftIso_id a₁ a₂ f g), Iso.hom_inv_id,
    Category.comp_id]

/-- The right action of an object on a morphism that is a pair. -/
theorem actionHomLeft_pairRight {u : p ⟶ (E.functor.obj m).obj n}
    {v : q ⟶ (E.functor.obj m').obj n'} {γ : p ⟶ q} {f : m ⟶ m'} {g : n ⟶ n'}
    (h : γ ≫ v = u ≫ bimap E.functor f g) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    γ ⊵ᵣ TB.functor.obj (b₁, b₂) ≫ pairRight E v b₁ b₂ =
      pairRight E u b₁ b₂ ≫ bimap E.functor (f ⊵ᵣ b₁) (g ⊵ᵣ b₂) := by
  rw [pairRight, pairRight, ← MonoidalRightAction.comp_actionHomLeft_assoc, h,
    MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← reassoc_of% (E.bimap_rightIso_id f g b₁ b₂), Iso.hom_inv_id,
    Category.comp_id]

/-- The left action of a pair of morphisms. -/
theorem actionHomLeft_pairLeft {a₁ a₁' : A₁.carrier} {a₂ a₂' : A₂.carrier} (a : a₁ ⟶ a₁')
    (b : a₂ ⟶ a₂') (u : p ⟶ (E.functor.obj m).obj n) :
    TA.functor.map (Prod.mkHom a b) ⊵ₗ p ≫ pairLeft E a₁' a₂' u =
      pairLeft E a₁ a₂ u ≫ bimap E.functor (a ⊵ₗ m) (b ⊵ₗ n) := by
  have h := E.bimap_leftIso a b (𝟙 m) (𝟙 n)
  rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
    show bimap E.functor (𝟙 m) (𝟙 n) = 𝟙 _ by simp [TensorCat.bimap],
    MonoidalLeftAction.actionHom_id] at h
  rw [pairLeft, pairLeft, ← MonoidalLeftAction.action_exchange_assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- The right action of a pair of morphisms. -/
theorem actionHomRight_pairRight {b₁ b₁' : B₁.carrier} {b₂ b₂' : B₂.carrier}
    (u : p ⟶ (E.functor.obj m).obj n) (a : b₁ ⟶ b₁') (b : b₂ ⟶ b₂') :
    p ⊴ᵣ TB.functor.map (Prod.mkHom a b) ≫ pairRight E u b₁' b₂' =
      pairRight E u b₁ b₂ ≫ bimap E.functor (m ⊴ᵣ a) (n ⊴ᵣ b) := by
  have h := E.bimap_rightIso (𝟙 m) (𝟙 n) a b
  rw [MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom,
    show bimap E.functor (𝟙 m) (𝟙 n) = 𝟙 _ by simp [TensorCat.bimap],
    MonoidalRightAction.id_actionHom] at h
  rw [pairRight, pairRight, MonoidalRightAction.action_exchange_assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- The pair of two isomorphisms cancels the pair of their inverses. -/
theorem bimap_hom_bimap_inv (e : m ≅ m') (e' : n ≅ n') :
    bimap E.functor e.hom e'.hom ≫ bimap E.functor e.inv e'.inv = 𝟙 _ := by
  rw [← bimap_comp, Iso.hom_inv_id, Iso.hom_inv_id]
  simp [TensorCat.bimap]

/-- The left associators of a product are the pairs of those of the factors. -/
theorem associator_pairLeft (a₁ a₁' : A₁.carrier) (a₂ a₂' : A₂.carrier)
    (u : p ⟶ (E.functor.obj m).obj n) :
    (αₗ (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂')) p).inv ≫
        μ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ p ≫ pairLeft E (a₁ ⊗ a₁') (a₂ ⊗ a₂') u =
      pairLeft E a₁ a₂ (pairLeft E a₁' a₂' u) ≫
        bimap E.functor (αₗ a₁ a₁' m).inv (αₗ a₂ a₂' n).inv := by
  have h : bimap E.functor (αₗ a₁ a₁' m).hom (αₗ a₂ a₂' n).hom ≫
      (E.leftIso a₁ a₂ (a₁' ⊙ₗ m) (a₂' ⊙ₗ n)).hom ≫
        (TA.functor.obj (a₁, a₂) ⊴ₗ (E.leftIso a₁' a₂' m n).hom) = _ :=
    (bimap_def_assoc _ _ _ _).symm.trans (E.leftIso_associativity a₁ a₁' a₂ a₂' m n)
  have hμ : δ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ (E.functor.obj m).obj n ≫
      μ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ (E.functor.obj m).obj n = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.δ_μ]
    exact MonoidalLeftAction.id_actionHomLeft _ _
  have h' : (αₗ (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂'))
        ((E.functor.obj m).obj n)).inv ≫
      μ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ (E.functor.obj m).obj n ≫
        (E.leftIso (a₁ ⊗ a₁') (a₂ ⊗ a₂') m n).inv =
      TA.functor.obj (a₁, a₂) ⊴ₗ (E.leftIso a₁' a₂' m n).inv ≫
        (E.leftIso a₁ a₂ (a₁' ⊙ₗ m) (a₂' ⊙ₗ n)).inv ≫
          bimap E.functor (αₗ a₁ a₁' m).inv (αₗ a₂ a₂' n).inv := by
    rw [← cancel_epi ((bimapIso E.functor (αₗ a₁ a₁' m) (αₗ a₂ a₂' n)).hom ≫
      (E.leftIso a₁ a₂ (a₁' ⊙ₗ m) (a₂' ⊙ₗ n)).hom ≫
        (TA.functor.obj (a₁, a₂) ⊴ₗ (E.leftIso a₁' a₂' m n).hom))]
    simp only [Category.assoc, bimapIso_hom]
    rw [MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id_assoc,
      bimap_hom_bimap_inv, reassoc_of% h, Iso.hom_inv_id_assoc, reassoc_of% hμ, Iso.hom_inv_id]
  simp only [pairLeft, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [← h']
  refine (congrArg (_ ≫ ·) (MonoidalLeftAction.action_exchange_assoc
    (μ TA.functor (a₁, a₂) (a₁', a₂')) u _).symm).trans ?_
  rw [MonoidalLeftAction.tensor_actionHomRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The right associators of a product are the pairs of those of the factors. -/
theorem associator_pairRight (u : p ⟶ (E.functor.obj m).obj n) (b₁ b₁' : B₁.carrier)
    (b₂ b₂' : B₂.carrier) :
    (αᵣ p (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂'))).inv ≫
        p ⊴ᵣ μ TB.functor (b₁, b₂) (b₁', b₂') ≫ pairRight E u (b₁ ⊗ b₁') (b₂ ⊗ b₂') =
      pairRight E (pairRight E u b₁ b₂) b₁' b₂' ≫
        bimap E.functor (αᵣ m b₁ b₁').inv (αᵣ n b₂ b₂').inv := by
  have h : bimap E.functor (αᵣ m b₁ b₁').hom (αᵣ n b₂ b₂').hom ≫
      (E.rightIso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) b₁' b₂').hom ≫
        ((E.rightIso m n b₁ b₂).hom ⊵ᵣ TB.functor.obj (b₁', b₂')) = _ :=
    (bimap_def_assoc _ _ _ _).symm.trans (E.rightIso_associativity m n b₁ b₁' b₂ b₂')
  have hμ : (E.functor.obj m).obj n ⊴ᵣ δ TB.functor (b₁, b₂) (b₁', b₂') ≫
      (E.functor.obj m).obj n ⊴ᵣ μ TB.functor (b₁, b₂) (b₁', b₂') = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.δ_μ]
    exact MonoidalRightAction.actionHomRight_id _ _
  have h' : (αᵣ ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))
        (TB.functor.obj (b₁', b₂'))).inv ≫
      (E.functor.obj m).obj n ⊴ᵣ μ TB.functor (b₁, b₂) (b₁', b₂') ≫
        (E.rightIso m n (b₁ ⊗ b₁') (b₂ ⊗ b₂')).inv =
      (E.rightIso m n b₁ b₂).inv ⊵ᵣ TB.functor.obj (b₁', b₂') ≫
        (E.rightIso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) b₁' b₂').inv ≫
          bimap E.functor (αᵣ m b₁ b₁').inv (αᵣ n b₂ b₂').inv := by
    rw [← cancel_epi ((bimapIso E.functor (αᵣ m b₁ b₁') (αᵣ n b₂ b₂')).hom ≫
      (E.rightIso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) b₁' b₂').hom ≫
        ((E.rightIso m n b₁ b₂).hom ⊵ᵣ TB.functor.obj (b₁', b₂')))]
    simp only [Category.assoc, bimapIso_hom]
    rw [MonoidalRightAction.hom_inv_actionHomLeft_assoc, Iso.hom_inv_id_assoc,
      bimap_hom_bimap_inv, reassoc_of% h, Iso.hom_inv_id_assoc, reassoc_of% hμ, Iso.hom_inv_id]
  simp only [pairRight, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← h']
  refine (congrArg (_ ≫ ·) (MonoidalRightAction.action_exchange_assoc
    u (μ TB.functor (b₁, b₂) (b₁', b₂')) _)).trans ?_
  rw [MonoidalRightAction.actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The left unitors of a product are the pairs of those of the factors. -/
theorem unitor_pairLeft (u : p ⟶ (E.functor.obj m).obj n) :
    (λₗ p).inv ≫ ε TA.functor ⊵ₗ p ≫ pairLeft E (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) u =
      u ≫ bimap E.functor (λₗ m).inv (λₗ n).inv := by
  have h : _ = TensorCat.bimap E.functor (λₗ m).hom (λₗ n).hom := E.leftIso_unitality m n
  have hε : η TA.functor ⊵ₗ (E.functor.obj m).obj n ≫ ε TA.functor ⊵ₗ (E.functor.obj m).obj n =
      𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.η_ε]
    exact MonoidalLeftAction.id_actionHomLeft _ _
  have h' : (λₗ ((E.functor.obj m).obj n)).inv ≫ ε TA.functor ⊵ₗ (E.functor.obj m).obj n ≫
      (E.leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).inv =
        TensorCat.bimap E.functor (λₗ m).inv (λₗ n).inv := by
    rw [← cancel_epi (bimapIso E.functor (λₗ m : 𝟙_ A₁.carrier ⊙ₗ m ≅ m)
      (λₗ n : 𝟙_ A₂.carrier ⊙ₗ n ≅ n)).hom]
    simp only [bimapIso_hom]
    rw [bimap_hom_bimap_inv, ← h]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, reassoc_of% hε, Iso.hom_inv_id]
  rw [← h', pairLeft]
  refine (congrArg (_ ≫ ·) (MonoidalLeftAction.action_exchange_assoc
    (ε TA.functor) u _).symm).trans ?_
  rw [MonoidalLeftAction.actionUnitIso_inv_naturality_assoc]

/-- The right unitors of a product are the pairs of those of the factors. -/
theorem unitor_pairRight (u : p ⟶ (E.functor.obj m).obj n) :
    (ρᵣ p).inv ≫ p ⊴ᵣ ε TB.functor ≫ pairRight E u (𝟙_ B₁.carrier) (𝟙_ B₂.carrier) =
      u ≫ bimap E.functor (ρᵣ m).inv (ρᵣ n).inv := by
  have h : _ = TensorCat.bimap E.functor (ρᵣ m).hom (ρᵣ n).hom := E.rightIso_unitality m n
  have hε : (E.functor.obj m).obj n ⊴ᵣ η TB.functor ≫ (E.functor.obj m).obj n ⊴ᵣ ε TB.functor =
      𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.η_ε]
    exact MonoidalRightAction.actionHomRight_id _ _
  have h' : (ρᵣ ((E.functor.obj m).obj n)).inv ≫ (E.functor.obj m).obj n ⊴ᵣ ε TB.functor ≫
      (E.rightIso m n (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).inv =
        TensorCat.bimap E.functor (ρᵣ m).inv (ρᵣ n).inv := by
    rw [← cancel_epi (bimapIso E.functor (ρᵣ m : m ⊙ᵣ 𝟙_ B₁.carrier ≅ m)
      (ρᵣ n : n ⊙ᵣ 𝟙_ B₂.carrier ≅ n)).hom]
    simp only [bimapIso_hom]
    rw [bimap_hom_bimap_inv, ← h]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, reassoc_of% hε, Iso.hom_inv_id]
  rw [← h', pairRight]
  refine (congrArg (_ ≫ ·) (MonoidalRightAction.action_exchange_assoc
    u (ε TB.functor) _)).trans ?_
  rw [MonoidalRightAction.actionUnitIso_inv_naturality_assoc]

/-- The middle associators of a product are the pairs of those of the factors. -/
theorem middle_pairRight_pairLeft (a₁ : A₁.carrier) (a₂ : A₂.carrier)
    (u : p ⟶ (E.functor.obj m).obj n) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂)) p
        (TB.functor.obj (b₁, b₂))).inv ≫ pairRight E (pairLeft E a₁ a₂ u) b₁ b₂ =
      pairLeft E a₁ a₂ (pairRight E u b₁ b₂) ≫
        bimap E.functor (BimoduleCategory.middleAssocIso a₁ m b₁).inv
          (BimoduleCategory.middleAssocIso a₂ n b₂).inv := by
  have h : bimap E.functor (BimoduleCategory.middleAssocIso a₁ m b₁).hom
      (BimoduleCategory.middleAssocIso a₂ n b₂).hom ≫
        (E.leftIso a₁ a₂ (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ (E.rightIso m n b₁ b₂).hom) = _ :=
    (bimap_def_assoc _ _ _ _).symm.trans (E.middle a₁ a₂ m n b₁ b₂)
  have h' : (BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)
        (TB.functor.obj (b₁, b₂))).inv ≫
      (E.leftIso a₁ a₂ m n).inv ⊵ᵣ TB.functor.obj (b₁, b₂) ≫
        (E.rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) b₁ b₂).inv =
      TA.functor.obj (a₁, a₂) ⊴ₗ (E.rightIso m n b₁ b₂).inv ≫
        (E.leftIso a₁ a₂ (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).inv ≫
          bimap E.functor (BimoduleCategory.middleAssocIso a₁ m b₁).inv
            (BimoduleCategory.middleAssocIso a₂ n b₂).inv := by
    rw [← cancel_epi ((bimapIso E.functor (BimoduleCategory.middleAssocIso a₁ m b₁)
      (BimoduleCategory.middleAssocIso a₂ n b₂)).hom ≫
        (E.leftIso a₁ a₂ (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ (E.rightIso m n b₁ b₂).hom))]
    simp only [Category.assoc, bimapIso_hom]
    rw [MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id_assoc,
      bimap_hom_bimap_inv, reassoc_of% h, Iso.hom_inv_id_assoc,
      MonoidalRightAction.hom_inv_actionHomLeft_assoc, Iso.hom_inv_id]
  have hn := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 (TA.functor.obj (a₁, a₂))) u
    (𝟙 (TB.functor.obj (b₁, b₂)))
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at hn
  simp only [pairRight, pairLeft, MonoidalRightAction.comp_actionHomLeft,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [← h', Iso.inv_comp_eq, ← reassoc_of% hn, Iso.hom_inv_id_assoc]

end FurtherTheorems.CentreMonoidality
