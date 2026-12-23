/-
Squares over a lift of a monoidal homomorphism to half-braided objects.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Bicategory.OverTriangle
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Lifting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CompatibleCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpLift

/-!
# Squares over a lift to half-braided objects

For a lift of a monoidal homomorphism `H` to half-braided objects, the squares over the images of
1-morphisms that are 2-morphisms of the centre contain the identity squares and the squares of
associators, and are closed under composition and tensor products. So every 2-morphism that lies
over one of the source, between such squares, is a 2-morphism of the centre.

* `HigherFusion.LiftLaws`: the laws of a lift, apart from the unit.
* `HigherFusion.LiftLaws.of_overCell`: 2-morphisms over 2-morphisms of the source.
-/

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

open FarTopology.Fusion FurtherProofs.EmergentFermions
open FarTopology.Fusion.Descent (cellCompatible_whiskerLeft cellCompatible_whiskerRight)

section Families

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a a' a'' : M}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''}

/-- A 2-morphism is compatible when its whiskering with an equivalence with a cell is. -/
theorem cellCompatible_of_whiskerRight {f f' : a ⟶ a'} {g : a' ⟶ a''}
    (hg : Bicategory.IsEquivalence g) {γ : CellOver S h h' f} {γ' : CellOver S h h' f'}
    (δ : CellOver S h' h'' g) {η : f ⟶ f'}
    (hη : CellCompatible (compCell γ δ) (compCell γ' δ) (η ▷ g)) : CellCompatible γ γ' η := by
  intro x
  have h₁ : LegsComm (compCell γ δ x) (compCell γ' δ x) ((tensorRightBy S x).map₂ (η ▷ g))
      ((tensorLeftBy S x).map₂ (η ▷ g)) := hη x
  rw [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_right] at h₁
  have h₂ := ((legsComm_sqVPaste_compCell γ δ x).comp h₁).comp
    (LegsComm.inv (rightComp f' g x).symm (leftComp x f' g).symm
      (legsComm_sqVPaste_compCell γ' δ x))
  refine LegsComm.cancel_right (δ x)
    (SymBicatGeneral.isEquivalence_pseudofunctor_map (tensorLeftBy S x) hg) (h₂.of_eq ?_ ?_)
  · change (((tensorRightBy S x).mapComp f g).inv ≫ _) ≫ ((tensorRightBy S x).mapComp f' g).hom =
      _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · change (((tensorLeftBy S x).mapComp f g).inv ≫ _) ≫ ((tensorLeftBy S x).mapComp f' g).hom =
      _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

/-- Whiskering on the right with an equivalence is full on invertible 2-morphisms. -/
theorem exists_whiskerRightIso_eq {b b' b'' : M} {g : b' ⟶ b''} (hg : Bicategory.IsEquivalence g)
    {x y : b ⟶ b'} (z : x ≫ g ≅ y ≫ g) : ∃ e : x ≅ y, whiskerRightIso e g = z := by
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ := hg
  let P := (Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence b
  exact ⟨P.functor.preimageIso z, Iso.ext (P.functor.map_preimage z.hom)⟩

/-- Cells over a composite are composites of given cells over the second factor if this is an
equivalence. -/
theorem exists_compCell_eq_right {f : a ⟶ a'} {g : a' ⟶ a''} (hg : Bicategory.IsEquivalence g)
    (δ : CellOver S h' h'' g) (κ : CellOver S h h'' (f ≫ g)) :
    ∃ γ : CellOver S h h' f, compCell γ δ = κ := by
  have hx (x : M) : Bicategory.IsEquivalence (S.tensorHom (𝟙 x) g) :=
    SymBicatGeneral.isEquivalence_pseudofunctor_map (tensorLeftBy S x) hg
  choose γ hγ using fun x => exists_whiskerRightIso_eq (hx x)
    (α_ _ _ _ ≪≫ (whiskerLeftIso _ (δ x)).symm ≪≫ (α_ _ _ _).symm ≪≫
      (whiskerRightIso (rightComp f g x) (h'' x)).symm ≪≫ κ x ≪≫
        whiskerLeftIso (h x) (leftComp x f g) ≪≫ (α_ _ _ _).symm)
  refine ⟨γ, funext fun x => ?_⟩
  unfold compCell
  rw [hγ]
  ext
  simp

end Families

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {H : MonoidalHomomorphismData MZ.tensorUnit C.tensorUnit}

/-- The cells `c` over the 1-morphisms `H f` and `s` over the tensor comparisons lift `H` to
half-braided objects, apart from the unit. -/
structure LiftLaws (H : MonoidalHomomorphismData MZ.tensorUnit C.tensorUnit)
    (h : ∀ b, TwoHalfBraiding C (H.obj b))
    (c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (H.map f))
    (s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
      (h (MZ.tensorObj b b')).app (H.χ.hom.app (b, b'))) : Prop where
  cell_natural {b b' : Z} (f : b ⟶ b') : CellNatural (h b).squares (h b').squares (c f)
  cell_monoidal {b b' : Z} (f : b ⟶ b') : CellMonoidal (h b).monoidality (h b').monoidality (c f)
  cell_map₂ {b b' : Z} {f g : b ⟶ b'} (η : f ⟶ g) : CellCompatible (c f) (c g) (H.map₂ η)
  cell_id (b : Z) : CellCompatible (c (𝟙 b)) (idCell (h b).app) (H.mapId b).hom
  cell_comp {b b' b'' : Z} (f : b ⟶ b') (g : b' ⟶ b'') :
    CellCompatible (c (f ≫ g)) (compCell (c f) (c g)) (H.mapComp f g).hom
  tensorLift_natural (b b' : Z) : CellNatural
    (tensorFamilySquares (h b).squares (h b').squares) (h (MZ.tensorObj b b')).squares (s b b')
  tensorLift_monoidal (b b' : Z) : CellMonoidal
    (tensorMonoidality C.pentagonator (h b).monoidality (h b').monoidality)
    (h (MZ.tensorObj b b')).monoidality (s b b')
  tensorLift_square {b b' d d' : Z} (f : b ⟶ d) (g : b' ⟶ d') : CellCompatible
    (compCell (tensorCell (c f) (c g)) (s d d')) (compCell (s b b') (c (MZ.tensorHom f g)))
    (tensorComparisonNat H.χ.hom f g).hom
  tensorLift_assoc (a b d : Z) : CellCompatible
    (compCell (tensorCell (s a b) (idCell (h d).app))
      (compCell (s (MZ.tensorObj a b) d) (c (MZ.assocApp a b d))))
    (compCell (associatorCell C.pentagonator (h a).app (h b).app (h d).app)
      (compCell (tensorCell (idCell (h a).app) (s b d)) (s a (MZ.tensorObj b d))))
    (H.ω a b d).hom

namespace LiftLaws

variable {h : ∀ b, TwoHalfBraiding C (H.obj b)}
  {c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (H.map f)}
  {s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
    (h (MZ.tensorObj b b')).app (H.χ.hom.app (b, b'))}
  (L : LiftLaws H h c s)
  {P P' P'' Q Q' R : M} {p : BraidFamily C.toTensorAssociator P}
  {p' : BraidFamily C.toTensorAssociator P'} {p'' : BraidFamily C.toTensorAssociator P''}
  {q : BraidFamily C.toTensorAssociator Q} {q' : BraidFamily C.toTensorAssociator Q'}
  {r : BraidFamily C.toTensorAssociator R} {A A' A'' B B' D : Z}
  {e : P ⟶ H.obj A} {e' : P' ⟶ H.obj A'} {e'' : P'' ⟶ H.obj A''} {f : Q ⟶ H.obj B}
  {f' : Q' ⟶ H.obj B'} {g : R ⟶ H.obj D}
  (E : CellOver C.toTensorAssociator p (h A).app e)
  (E' : CellOver C.toTensorAssociator p' (h A').app e')
  {E'' : CellOver C.toTensorAssociator p'' (h A'').app e''}
  (F : CellOver C.toTensorAssociator q (h B).app f)
  {F' : CellOver C.toTensorAssociator q' (h B').app f'}
  (G : CellOver C.toTensorAssociator r (h D).app g)

include L

/-- An identity square is a square of the centre. -/
theorem idOver : CellCompatible (compCell (idCell p) E) (compCell E (c (𝟙 A)))
    (H.toPseudofunctor.idOver e).hom :=
  (cellCompatible_leftUnitor E).comp <| (CellCompatible.symm (cellCompatible_rightUnitor E)).comp <|
    cellCompatible_whiskerLeft E (CellCompatible.symm (L.cell_id A))

/-- A composite of squares of the centre is a square of the centre. -/
theorem compOver {u : P ⟶ P'} {v : P' ⟶ P''} {x : A ⟶ A'} {y : A' ⟶ A''}
    {γ : CellOver C.toTensorAssociator p p' u} {δ : CellOver C.toTensorAssociator p' p'' v}
    {n : u ≫ e' ≅ e ≫ H.map x} {m : v ≫ e'' ≅ e' ≫ H.map y}
    (hn : CellCompatible (compCell γ E') (compCell E (c x)) n.hom)
    (hm : CellCompatible (compCell δ E'') (compCell E' (c y)) m.hom) :
    CellCompatible (compCell (compCell γ δ) E'') (compCell E (c (x ≫ y)))
      (H.toPseudofunctor.compOver n m).hom := by
  simp only [Pseudofunctor.compOver, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  exact (cellCompatible_associator γ δ E'').comp <|
    (cellCompatible_whiskerLeft γ hm).comp <|
    (CellCompatible.symm (e := α_ _ _ _) (cellCompatible_associator γ E' (c y))).comp <|
    (cellCompatible_whiskerRight hn (c y)).comp <|
    (cellCompatible_associator E (c x) (c y)).comp <|
    cellCompatible_whiskerLeft E (CellCompatible.symm (L.cell_comp x y))

variable (s) in
omit L in
/-- The cells over the tensor product of two ends. -/
abbrev tensorEnd : CellOver C.toTensorAssociator (tensorFamily p q) (h (MZ.tensorObj A B)).app
    (H.tensorEnd e f) :=
  compCell (tensorCell E F) (s A B)

/-- The tensor product of two squares of the centre is a square of the centre. -/
theorem tensorSquare {u : P ⟶ P'} {v : Q ⟶ Q'} {x : A ⟶ A'} {y : B ⟶ B'}
    {γ : CellOver C.toTensorAssociator p p' u} {δ : CellOver C.toTensorAssociator q q' v}
    {n : u ≫ e' ≅ e ≫ H.map x} {m : v ≫ f' ≅ f ≫ H.map y}
    (hn : CellCompatible (compCell γ E') (compCell E (c x)) n.hom)
    (hm : CellCompatible (compCell δ F') (compCell F (c y)) m.hom) :
    CellCompatible (compCell (tensorCell γ δ) (tensorEnd s E' F'))
      (compCell (tensorEnd s E F) (c (MZ.tensorHom x y))) (H.tensorSquare n m).hom :=
  cellCompatible_pasteNat ((cellCompatible_compCell_tensorCell γ δ E' F').comp <|
    (cellCompatible_tensorCell hn hm).comp <|
      CellCompatible.symm (cellCompatible_compCell_tensorCell E F (c x) (c y)))
    (L.tensorLift_square x y)

/-- The square of associators is a square of the centre. -/
theorem ωSquareAt : CellCompatible
    (compCell (associatorCell C.pentagonator p q r) (tensorEnd s E (tensorEnd s F G)))
    (compCell (tensorEnd s (tensorEnd s E F) G) (c (MZ.assocApp A B D)))
    (H.ωSquareAt e f g).hom := by
  have hl : CellCompatible (compCell (tensorCell (tensorCell E F) G)
      (compCell (tensorCell (s A B) (idCell (h D).app)) (s (MZ.tensorObj A B) D)))
      (tensorEnd s (tensorEnd s E F) G) (H.splitLeft e f g).hom :=
    (CellCompatible.symm (cellCompatible_associator _ _ _)).comp <| cellCompatible_whiskerRight
      ((cellCompatible_compCell_tensorCell _ _ _ _).comp
        (cellCompatible_tensorCell (CellCompatible.id _) (cellCompatible_rightUnitor G))) _
  have hr : CellCompatible (compCell (tensorCell E (tensorCell F G))
      (compCell (tensorCell (idCell (h A).app) (s B D)) (s A (MZ.tensorObj B D))))
      (tensorEnd s E (tensorEnd s F G)) (H.splitRight e f g).hom :=
    (CellCompatible.symm (cellCompatible_associator _ _ _)).comp <| cellCompatible_whiskerRight
      ((cellCompatible_compCell_tensorCell _ _ _ _).comp
        (cellCompatible_tensorCell (cellCompatible_rightUnitor E) (CellCompatible.id _))) _
  refine (cellCompatible_whiskerLeft _ (CellCompatible.symm hr)).comp <|
    (cellCompatible_pasteNat (CellCompatible.symm (cellCompatible_assocNat C.pentagonator E F G))
      ?_).comp (cellCompatible_whiskerRight hl _)
  exact (CellCompatible.symm (L.tensorLift_assoc A B D)).comp
    (CellCompatible.symm (cellCompatible_associator _ _ _))

/-- A 2-morphism over one between squares of the centre is a 2-morphism of the centre. -/
theorem of_overCell {u u' : P ⟶ P'} {x x' : A ⟶ A'} {γ : CellOver C.toTensorAssociator p p' u}
    {γ' : CellOver C.toTensorAssociator p p' u'} {n : u ≫ e' ≅ e ≫ H.map x}
    {n' : u' ≫ e' ≅ e ≫ H.map x'} (he' : Bicategory.IsEquivalence e')
    (hn : CellCompatible (compCell γ E') (compCell E (c x)) n.hom)
    (hn' : CellCompatible (compCell γ' E') (compCell E (c x')) n'.hom) {t : u ⟶ u'} {η : x ⟶ x'}
    (ht : H.toPseudofunctor.OverCell n n' t η) : CellCompatible γ γ' t := by
  refine cellCompatible_of_whiskerRight he' E' ?_
  have e : t ▷ e' = n.hom ≫ e ◁ H.map₂ η ≫ n'.inv :=
    ((Iso.eq_comp_inv n').2 ht).trans (Category.assoc _ _ _)
  rw [e]
  exact hn.comp ((cellCompatible_whiskerLeft E (L.cell_map₂ η)).comp (CellCompatible.symm hn'))

end LiftLaws

end HigherFusion

end
