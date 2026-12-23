/-
Tensor products of cells over 1-morphisms of the Drinfeld centre.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.Bicategory.TransformationCubes

/-!
# The tensor product of cells of the Drinfeld centre

Let `γ` and `δ` be families of cells over 1-morphisms `f` and `g` between half-braided objects.
Their tensor product `tensorCell γ δ` is a family of cells over `f ⊗ g` between the composite
half-braidings. We show that this operation makes the tensor product of the ambient monoidal
bicategory a homomorphism on its Drinfeld centre.

## Main results

* `cellNatural_tensorCell`: the tensor product of natural cells is natural.
* `cellCompatible_tensorCell`: tensor products of 2-morphisms of the centre are 2-morphisms of the
  centre.
* `cellCompatible_tensorCell_idCell`, `cellCompatible_compCell_tensorCell`: so are the comparisons
  of the tensor product with identities and with composites.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion FarTopology.Fusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a b a' b' a'' b'' : M}
  {h : BraidFamily S a} {k : BraidFamily S b} {h' : BraidFamily S a'} {k' : BraidFamily S b'}
  {h'' : BraidFamily S a''} {k'' : BraidFamily S b''}

/-- The tensor product of two 2-morphisms compatible with cells is compatible with the tensor
products of the cells. -/
theorem cellCompatible_tensorCell {f f₂ : a ⟶ a'} {g g₂ : b ⟶ b'} {γ : CellOver S h h' f}
    {γ₂ : CellOver S h h' f₂} {δ : CellOver S k k' g} {δ₂ : CellOver S k k' g₂} {η : f ⟶ f₂}
    {θ : g ⟶ g₂} (hγ : CellCompatible γ γ₂ η) (hδ : CellCompatible δ δ₂ θ) :
    CellCompatible (tensorCell γ δ) (tensorCell γ₂ δ₂) (S.tensor.map₂ (η ×ₘ θ)) := fun x =>
  legsComm_tensorSquare η θ (𝟙 (𝟙 x)) (hγ x) (hδ x)

/-- The tensor product of two cubes is a cube. -/
theorem tensorNat_cube {a₀ a₁ a₂ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ e₁ e₂ k₀ k₁ k₂ : M}
    {p : a₀ ⟶ a₁} {r : a₁ ⟶ a₂} {l : a₀ ⟶ c₀} {n : c₀ ⟶ a₂}
    {p' : b₁ ⟶ b₂} {r' : b₂ ⟶ c₁} {l' : b₁ ⟶ c₂} {n' : c₂ ⟶ c₁}
    {m : a₀ ⟶ b₁} {m₁ : a₁ ⟶ b₂} {m₂ : a₂ ⟶ c₁} {m₃ : c₀ ⟶ c₂}
    {A : m ≫ p' ≅ p ≫ m₁} {R : m₁ ≫ r' ≅ r ≫ m₂} {L : m ≫ l' ≅ l ≫ m₃}
    {N : m₃ ≫ n' ≅ n ≫ m₂} {w : p ≫ r ≅ l ≫ n} {w' : p' ≫ r' ≅ l' ≫ n'}
    {q : d₀ ⟶ d₁} {s : d₁ ⟶ d₂} {t : d₀ ⟶ k₀} {o : k₀ ⟶ d₂}
    {q' : e₁ ⟶ e₂} {s' : e₂ ⟶ k₁} {t' : e₁ ⟶ k₂} {o' : k₂ ⟶ k₁}
    {i : d₀ ⟶ e₁} {i₁ : d₁ ⟶ e₂} {i₂ : d₂ ⟶ k₁} {i₃ : k₀ ⟶ k₂}
    {A₂ : i ≫ q' ≅ q ≫ i₁} {R₂ : i₁ ≫ s' ≅ s ≫ i₂} {L₂ : i ≫ t' ≅ t ≫ i₃}
    {N₂ : i₃ ≫ o' ≅ o ≫ i₂} {z : q ≫ s ≅ t ≫ o} {z' : q' ≫ s' ≅ t' ≫ o'}
    (hw : SquareComm (pasteNat A R) (pasteNat L N) w.hom w'.hom)
    (hz : SquareComm (pasteNat A₂ R₂) (pasteNat L₂ N₂) z.hom z'.hom) :
    SquareComm (pasteNat (S.tensorNat A A₂) (S.tensorNat R R₂))
      (pasteNat (S.tensorNat L L₂) (S.tensorNat N N₂)) (S.tensorNat w z).hom
      (S.tensorNat w' z').hom :=
  (S.tensorator_squareComm _ _ _ _).comp <|
    (S.tensorHomIso_squareComm hw hz).comp (S.tensorator_inv_squareComm _ _ _ _)

/-- The identity squares along a 1-morphism close a cube with its inverted identity squares. -/
theorem idNat_cube {x y : M} (f : x ⟶ y) :
    SquareComm (pasteNat (idNat f).symm (idNat (𝟙 y))) (pasteNat (idNat (𝟙 x)) (idNat f).symm)
      (idNat f).hom (idNat f).hom := by
  simp only [SquareComm, pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The tensor product of natural cells is natural. -/
theorem cellNatural_tensorCell {n : FamilySquares S h} {m : FamilySquares S k}
    {n' : FamilySquares S h'} {m' : FamilySquares S k'} {f : a ⟶ a'} {g : b ⟶ b'}
    {γ : CellOver S h h' f} {δ : CellOver S k k' g} (hγ : CellNatural n n' γ)
    (hδ : CellNatural m m' δ) :
    CellNatural (tensorFamilySquares n m) (tensorFamilySquares n' m') (tensorCell γ δ) := by
  intro x x' t
  have h₁ : SquareComm (pasteNat (S.tensorInterchange f t).symm (n' t))
      (pasteNat (n t) (S.tensorInterchange t f)) (γ x).hom (γ x').hom := hγ t
  have h₂ : SquareComm (pasteNat (S.tensorInterchange g t).symm (m' t))
      (pasteNat (m t) (S.tensorInterchange t g)) (δ x).hom (δ x').hom := hδ t
  rw [tensorInterchange_symm_eq, tensorInterchange_eq] at h₁ h₂
  have hT := (S.assocNat_squareComm (idNat f).symm (idNat g).symm (idNat t)).pasteNat_cube <|
    (tensorNat_cube (idNat_cube f) h₂).pasteNat_cube <|
    (S.assocInvNat_squareComm (idNat f).symm (idNat t) (idNat g).symm).pasteNat_cube <|
    (tensorNat_cube h₁ (idNat_cube g)).pasteNat_cube <|
    S.assocNat_squareComm (idNat t) (idNat f).symm (idNat g).symm
  exact hT.of_legsComm_iso (S.tensorHomIso (S.tensorIdIso a b) (Iso.refl t))
    (S.tensorHomIso (Iso.refl t) (S.tensorIdIso a' b'))
    ((legsComm_interchange _ t _ _ (legsComm_tensorNat_idNat_symm f g)).pasteNat
      (legsComm_tensorFamilySquares n' m' t))
    ((legsComm_tensorFamilySquares n m t).pasteNat
      (legsComm_interchange' _ t _ _ (legsComm_tensorNat_idNat_symm f g)))

/-- The square of the inverse associator at identities is the inverted identity square, up to the
unit comparisons of the legs. -/
theorem legsComm_assocInvNat_id (x y z : M) :
    LegsComm (S.assocInvNat (𝟙 x) (𝟙 y) (𝟙 z)) (idNat (S.assocInvApp x y z)).symm
      (S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ (S.tensorIdIso y z).hom) ≫ (S.tensorIdIso x _).hom)
      (S.tensor.map₂ ((S.tensorIdIso x y).hom ×ₘ 𝟙 (𝟙 z)) ≫ (S.tensorIdIso _ z).hom) := by
  have h := legsComm_naturality_id S.associator.inv ((x, y), z)
  have hr : ((tensorRightAssoc S.tensor).mapId ((x, y), z)).hom =
      S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ (S.tensorIdIso y z).hom) ≫ (S.tensorIdIso x _).hom := by
    show _ ≫ _ = _
    exact ((congrArg (· ≫ _)
      ((((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂_id _))).trans
        ((Category.id_comp _).trans rfl)
  rw [hr] at h
  exact h

/-- The identity square of an identity is its own inverse. -/
theorem legsComm_idNat_id (x : M) :
    LegsComm (idNat (𝟙 x)) (idNat (𝟙 x)).symm (𝟙 (𝟙 x)) (𝟙 (𝟙 x)) := by
  simp [LegsComm, idNat, unitors_equal, unitors_inv_equal]

/-- The unit comparison of the tensor product is compatible with the tensor product of the cells
over two identities and the cells over the identity of the tensor product. -/
theorem cellCompatible_tensorCell_idCell (h : BraidFamily S a) (k : BraidFamily S b) :
    CellCompatible (tensorCell (idCell h) (idCell k)) (idCell (tensorFamily h k))
      (S.tensorIdIso a b).hom := by
  intro x
  have hk := LegsComm.comp (S.tensorNat_legs (legsComm_idNat_id a) (legsComm_idCell k x))
    (legsComm_tensorNat_idNat_symm (𝟙 a) (k x))
  have hh := LegsComm.comp (S.tensorNat_legs (legsComm_idCell h x) (legsComm_idNat_id b))
    (legsComm_tensorNat_idNat_symm (h x) (𝟙 b))
  have h₁ := (legsComm_assocNat_id (S := S) a b x).pasteNat <| hk.pasteNat <|
    (legsComm_assocInvNat_id (S := S) a x b).pasteNat <| hh.pasteNat <|
    legsComm_assocNat_id (S := S) x a b
  simp only [pasteNat_idNat_symm] at h₁
  have h₂ := h₁.comp (LegsComm.inv (S.tensorIdIso _ x) (S.tensorIdIso x _)
    (legsComm_idCell (tensorFamily h k) x))
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₂
  exact h₂

/-- The square of the inverse associator at a composite. -/
theorem assocInvNat_comp {X Y Z X' Y' Z' X'' Y'' Z'' : M} (f : X ⟶ X') (g : Y ⟶ Y')
    (k : Z ⟶ Z') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') (k' : Z' ⟶ Z'') :
    LegsComm (sqVPaste (S.assocInvNat f g k) (S.assocInvNat f' g' k'))
      (S.assocInvNat (f ≫ f') (g ≫ g') (k ≫ k'))
      ((tensorator S.tensor f f' (S.tensorHom g k) (S.tensorHom g' k')).hom ≫
        S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ (tensorator S.tensor g g' k k').hom))
      ((tensorator S.tensor (S.tensorHom f g) (S.tensorHom f' g') k k').hom ≫
        S.tensor.map₂ ((tensorator S.tensor f f' g g').hom ×ₘ 𝟙 (k ≫ k'))) := by
  have e := S.associator.inv.naturality_sqVPaste ((f ×ₘ g) ×ₘ k) ((f' ×ₘ g') ×ₘ k')
  rw [S.tensorRightAssoc_mapComp_inv] at e
  exact e

/-- The squares of the inverse associator at composable 1-morphisms, pasted, against the square of
1-morphisms to which their composites are compared. -/
theorem legsComm_assocInvNat_comp {X Y Z X' Y' Z' X'' Y'' Z'' : M} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {k : Z ⟶ Z'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''} {k' : Z' ⟶ Z''} {F : X ⟶ X''} {G : Y ⟶ Y''}
    {K : Z ⟶ Z''} (s : f ≫ f' ⟶ F) (t : g ≫ g' ⟶ G) (r : k ≫ k' ⟶ K) :
    LegsComm (sqVPaste (S.assocInvNat f g k) (S.assocInvNat f' g' k')) (S.assocInvNat F G K)
      ((tensorator S.tensor f f' (S.tensorHom g k) (S.tensorHom g' k')).hom ≫
        S.tensor.map₂ (s ×ₘ ((tensorator S.tensor g g' k k').hom ≫ S.tensor.map₂ (t ×ₘ r))))
      ((tensorator S.tensor (S.tensorHom f g) (S.tensorHom f' g') k k').hom ≫
        S.tensor.map₂ (((tensorator S.tensor f f' g g').hom ≫ S.tensor.map₂ (s ×ₘ t)) ×ₘ r)) := by
  have h := (assocInvNat_comp (S := S) f g k f' g' k').comp (S.assocInvNat_legsComm s t r)
  rw [Category.assoc, Category.assoc, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp] at h
  convert h using 4 <;> simp

/-- Identity squares pasted along an end are the identity square of the composite. -/
theorem legsComm_sqVPaste_idNat {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    LegsComm (sqVPaste (idNat f) (idNat g)) (idNat (f ≫ g)) (𝟙 (f ≫ g)) (𝟙 (f ≫ g)) := by
  simp only [LegsComm, Bicategory.sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The tensorator is compatible with the composite of two tensor products of cells and the tensor
product of the composites. -/
theorem cellCompatible_compCell_tensorCell {f : a ⟶ a'} {g : b ⟶ b'} {f' : a' ⟶ a''}
    {g' : b' ⟶ b''} (γ : CellOver S h h' f) (δ : CellOver S k k' g) (γ' : CellOver S h' h'' f')
    (δ' : CellOver S k' k'' g') :
    CellCompatible (compCell (tensorCell γ δ) (tensorCell γ' δ'))
      (tensorCell (compCell γ γ') (compCell δ δ')) (tensorator S.tensor f f' g g').hom := by
  intro x
  have hγ := legsComm_sqVPaste_compCell γ γ' x
  have hδ := legsComm_sqVPaste_compCell δ δ' x
  rw [rightComp_inv_eq, leftComp_inv_eq] at hγ hδ
  have hB := LegsComm.comp (S.tensorNat_sqVPaste (idNat f) (idNat f') (δ x) (δ' x))
    (S.tensorNat_legs (legsComm_sqVPaste_idNat f f') hδ)
  have hD := LegsComm.comp (S.tensorNat_sqVPaste (γ x) (γ' x) (idNat g) (idNat g'))
    (S.tensorNat_legs hγ (legsComm_sqVPaste_idNat g g'))
  have h₁ := (legsComm_assocNat_comp (S := S) (𝟙 (f ≫ f')) (𝟙 (g ≫ g'))
      (λ_ (𝟙 x)).hom).pasteNat <| LegsComm.pasteNat hB <|
    (legsComm_assocInvNat_comp (S := S) (𝟙 (f ≫ f')) (λ_ (𝟙 x)).hom (𝟙 (g ≫ g'))).pasteNat <|
    LegsComm.pasteNat hD <|
    legsComm_assocNat_comp (S := S) (λ_ (𝟙 x)).hom (𝟙 (f ≫ f')) (𝟙 (g ≫ g'))
  simp only [pasteNat_sqVPaste] at h₁
  have h₂ := (LegsComm.inv (rightComp _ _ x).symm (leftComp x _ _).symm
    (legsComm_sqVPaste_compCell (tensorCell γ δ) (tensorCell γ' δ') x)).comp h₁
  have e₁ : (rightComp (S.tensorHom f g) (S.tensorHom f' g') x).hom ≫
      (tensorator S.tensor (S.tensorHom f g) (S.tensorHom f' g') (𝟙 x) (𝟙 x)).hom ≫
        S.tensor.map₂ (((tensorator S.tensor f f' g g').hom ≫
          S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ 𝟙 (g ≫ g'))) ×ₘ (λ_ (𝟙 x)).hom) =
      rightMap₂ (tensorator S.tensor f f' g g').hom x := by
    rw [rightComp_eq, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    refine (S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))
    · exact (Category.id_comp _).trans ((whisker_eq _ (S.tensor.map₂_id (_ ×ₘ _))).trans
        (Category.comp_id _))
    · exact Iso.inv_hom_id _
  have e₂ : (leftComp x (S.tensorHom f g) (S.tensorHom f' g')).hom ≫
      (tensorator S.tensor (𝟙 x) (𝟙 x) (S.tensorHom f g) (S.tensorHom f' g')).hom ≫
        S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ ((tensorator S.tensor f f' g g').hom ≫
          S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ 𝟙 (g ≫ g')))) =
      leftMap₂ x (tensorator S.tensor f f' g g').hom := by
    rw [leftComp_eq, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    refine (S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))
    · exact (whisker_eq _ unitors_equal).trans (Iso.inv_hom_id _)
    · exact (Category.id_comp _).trans ((whisker_eq _ (S.tensor.map₂_id (_ ×ₘ _))).trans
        (Category.comp_id _))
  rw [← e₁, ← e₂]
  exact h₂

end FurtherProofs.EmergentFermions

end
