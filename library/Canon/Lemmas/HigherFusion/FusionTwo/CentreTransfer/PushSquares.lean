/-
The squares over half-braidings pushed forward along a monoidal homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PushBraiding

/-!
# The squares under a braiding at all 1-cells

Every 1-cell `i : z ⟶ H x` differs from the chosen end at `z` by a 1-cell over the identity, so
the squares at the chosen ends determine squares at all `i` (`pushSquare`).  The naturality cells
correspond under these squares at all equivalences (`squaresNatural_push`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- The naturality cells at two composites commute with the images of a 2-cell between them. -/
theorem core_natSquare {F G : B ⥤ᵖ D} (θ : F ⟶ G) {a b b' c : B} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a ⟶ b'} {g' : b' ⟶ c} (η : f ≫ g ⟶ f' ≫ g') :
    (F.map₂ η ≫ (F.mapComp f' g').hom) ▷ θ.app c ≫ (α_ _ _ _).hom ≫
        F.map f' ◁ (θ.naturality g').hom ≫ (α_ _ _ _).inv ≫ (θ.naturality f').hom ▷ G.map g' ≫
        (α_ _ _ _).hom =
      ((F.mapComp f g).hom ▷ θ.app c ≫ (α_ _ _ _).hom ≫ F.map f ◁ (θ.naturality g).hom ≫
          (α_ _ _ _).inv ≫ (θ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom) ≫
        θ.app a ◁ ((G.mapComp f g).inv ≫ G.map₂ η ≫ (G.mapComp f' g').hom) := by
  rw [comp_whiskerRight, Category.assoc, ← θ.naturality_comp, ← θ.naturality_comp,
    reassoc_of% (θ.naturality_naturality η), whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
    whiskerLeft_hom_inv_assoc]

end CategoryTheory

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id M'))
  {P : M'} {X : M} {e : P ⟶ H.obj X} (he : Bicategory.IsEquivalence e)
  (k : TwoHalfBraiding MB X) {z : M'} {x : M}

/-- The 1-cell from the chosen object over the identity, to a given end. -/
def transition (i : z ⟶ H.obj x) : E.obj z ⟶ x :=
  (H.toPseudofunctor.exists_over (E.isEquivalence z) (𝟙 z) i).choose

/-- The square of the 1-cell from the chosen object to a given end. -/
def transitionSquare (i : z ⟶ H.obj x) :
    𝟙 z ≫ i ≅ E.app z ≫ H.map (transition E i) :=
  (H.toPseudofunctor.exists_over (E.isEquivalence z) (𝟙 z) i).choose_spec.some

/-- A 1-cell from the chosen object to an end that is an equivalence is one. -/
theorem isEquivalence_transition {i : z ⟶ H.obj x} (hi : Bicategory.IsEquivalence i) :
    Bicategory.IsEquivalence (transition E i) :=
  H.toPseudofunctor.isEquivalence_of_over (E.isEquivalence z) hi (isEquivalence_id z)
    (transitionSquare E i)

/-- Squares at all 1-cells that correspond to the squares at the chosen ends exist. -/
theorem exists_pushSquare (i : z ⟶ H.obj x) :
    ∃ m : pushApp E he k z ≫ H.tensorEnd i e ≅ H.tensorEnd e i ≫ H.map (k.app x),
      H.toPseudofunctor.OverCell
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver e) (transitionSquare E i)) m)
        (H.toPseudofunctor.compOver (pushBase E he k z)
          (H.tensorSquare (transitionSquare E i) (H.toPseudofunctor.idOver e)))
        (pushNat E he k (𝟙 z)).hom (k.squares (transition E i)).hom :=
  Pseudofunctor.exists_compOver_left
    (SymBicatGeneral.isEquivalence_tensorHom MB'.toTensorAssociator (isEquivalence_id P)
      (isEquivalence_id z)) _ _ (pushNat E he k (𝟙 z)) (k.squares (transition E i))

/-- The squares of the braidings under a half-braiding. -/
def pushSquare : BraidSquares H e k.app (pushApp E he k) := fun _ _ i =>
  (exists_pushSquare E he k i).choose

/-- The squares correspond to those at the chosen ends. -/
theorem overCell_pushSquare (i : z ⟶ H.obj x) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e) (transitionSquare E i))
        (pushSquare E he k i))
      (H.toPseudofunctor.compOver (pushBase E he k z)
        (H.tensorSquare (transitionSquare E i) (H.toPseudofunctor.idOver e)))
      (pushNat E he k (𝟙 z)).hom (k.squares (transition E i)).hom :=
  (exists_pushSquare E he k i).choose_spec

/-- The naturality cells correspond under the squares at all equivalences. -/
theorem squaresNatural_push : SquaresNatural (pushSquare E he k) k.squares (pushNat E he k) := by
  intro z z' x x' i i' hi u g n
  have hei : Bicategory.IsEquivalence (H.tensorEnd e i) := isEquivalence_tensorEnd he hi
  let n₁ := H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) n)
    (pushSquare E he k i')
  let n₂ := H.toPseudofunctor.compOver (pushSquare E he k i)
    (H.tensorSquare n (H.toPseudofunctor.idOver e))
  let R := H.toPseudofunctor.reflect₂Iso hei n₁ n₂ (pushNat E he k u)
  have hS : H.toPseudofunctor.OverCell n₁ n₂ (pushNat E he k u).hom R.hom :=
    H.toPseudofunctor.overCell_reflect₂ hei _ _ _
  let m₁ := H.toPseudofunctor.compOver (E.square u) (transitionSquare E i')
  let m₂ := H.toPseudofunctor.compOver (transitionSquare E i) n
  let θ := H.toPseudofunctor.reflect₂Iso (E.isEquivalence z) m₁ m₂ (ρ_ u ≪≫ (λ_ u).symm)
  have hθ : H.toPseudofunctor.OverCell m₁ m₂ (ρ_ u ≪≫ (λ_ u).symm).hom θ.hom :=
    H.toPseudofunctor.overCell_reflect₂ (E.isEquivalence z) _ _ _
  have hl := (((overCell_leftMap₂ hθ e).comp
      (overCell_leftComp (transitionSquare E i) n e)).whiskerRight (pushSquare E he k i')).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <| (hS.whiskerLeft _).comp <|
    (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
    ((overCell_pushSquare E he k i).whiskerRight _).comp
      (Pseudofunctor.OverCell.associator_hom _ _ _)
  have hr := (((overCell_leftComp (E.square u) (transitionSquare E i') e).whiskerRight
      (pushSquare E he k i')).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    ((overCell_pushSquare E he k i').whiskerLeft _).comp <|
    (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
    ((overCell_pushNat E he k u).whiskerRight _).comp
      (Pseudofunctor.OverCell.associator_hom _ _ _)).comp
    (((overCell_rightComp (E.square u) (transitionSquare E i') e).inv.comp
      ((overCell_rightMap₂ hθ e).comp
        (overCell_rightComp (transitionSquare E i) n e))).whiskerLeft _)
  have e₁ := Pseudofunctor.OverCell.unique (isEquivalence_chosenRight E he z) hl hr
    (core_natSquare (pushBraid E he k) (ρ_ u ≪≫ (λ_ u).symm).hom)
  have e₂ := e₁.trans (core_natSquare k.braid θ.hom).symm
  have : IsIso (leftMap₂ (S := MB.toTensorAssociator) X θ.hom) :=
    ((tensorLeftBy MB.toTensorAssociator X).map₂Iso θ).isIso_hom
  have e₃ := (cancel_mono _).1 ((cancel_epi _).1 ((cancel_epi _).1 e₂))
  have e₄ : R.hom = (k.squares g).hom :=
    SymBicatGeneral.whiskerLeft_injective_of_isEquivalence
      (SymBicatGeneral.isEquivalence_tensorHom MB.toTensorAssociator (isEquivalence_id X)
        (isEquivalence_transition E hi)) _ _ e₃
  exact e₄ ▸ hS

end HigherFusion

end
