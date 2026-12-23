import Canon.FurtherTheory.GraphHQFT.GraphDiagram
import Canon.Lemmas.TensorCat.GroupAction

/-!
# Rows of colours along other tracks

* `FurtherTheory.GraphHQFT.moveIso_moveRow`: the comparisons of the object of a row with its images
  under the action are compatible with the multiplication of `G`.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C]

omit [Preadditive C] [RightRigidCategory C] in
/-- The composition isomorphisms of the action for three elements. -/
theorem γ_inv_comp (T : GroupAction G C) (g h t : G) (X : C) :
    (T.γ g (h * t)).inv.app X ≫ (T.F g).map ((T.γ h t).inv.app X) ≫
        (T.γ g h).hom.app ((T.F t).obj X) =
      eqToHom (congrArg (fun m => (T.F m).obj X) (mul_assoc g h t).symm) ≫
        (T.γ (g * h) t).inv.app X := by
  have h := T.assoc g h t X
  rw [← cancel_mono ((T.γ (g * _) t).hom.app X)]
  simp only [Category.assoc]
  rw [h]
  simp

/-- The identification of the objects of two equal products of rows. -/
theorem eqToHom_tensor {X X' Y Y' : Row S} (h : X = X') (h' : Y = Y') :
    eqToHom (congrArg (rowFunctor S).obj (congrArg₂ FreeMonoidalCategory.tensor h h')) =
      (eqToHom (congrArg (rowFunctor S).obj h) ⊗ₘ eqToHom (congrArg (rowFunctor S).obj h')) := by
  subst h h'
  simp only [eqToHom_refl]
  exact (id_tensorHom_id _ _).symm

/-- The image of the evaluation of the dual of `X` under the action of `g`. -/
def mapEvaluation (T : GroupAction G C) (g : G) (X : C) :
    (T.F g).obj (Xᘁ : C) ⊗ (T.F g).obj X ⟶ 𝟙_ C :=
  μ (T.F g) (Xᘁ : C) X ≫ (T.F g).map (ε_ X (Xᘁ : C)) ≫ η (T.F g)

/-- The comparisons for a colour and for its dual carry the image of the evaluation to the
evaluation. -/
theorem moveDualIso_hom_evaluation (g : G) (V : Colour S) :
    ((V.moveDualIso g).hom ⊗ₘ (V.moveIso g).hom) ≫ mapEvaluation S.action g V.obj =
      ε_ (V.move g).obj ((V.move g).objᘁ : C) := by
  let _ := Functor.Monoidal.mapExactPairing (S.action.F g) V.obj (V.objᘁ : C)
  have h := (rightDualIso_spec (HasRightDual.exact (X := (V.move g).obj))
    (exactPairingCongrLeft (Y := (S.action.F g).obj (V.objᘁ : C)) (V.moveIso g))).2
  rw [tensorHom_def, Category.assoc]
  exact h

omit [Preadditive C] [RightRigidCategory C] in
/-- The composition isomorphism of the action at the unit object. -/
theorem γ_unit (T : GroupAction G C) (g h : G) :
    (T.γ g h).hom.app (𝟙_ C) ≫ η (T.F (g * h)) = (T.F g).map (η (T.F h)) ≫ η (T.F g) := by
  have h := NatTrans.IsMonoidal.unit (τ := (T.γ g h).hom)
  rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at h
  rw [← cancel_epi (ε (T.F g) ≫ (T.F g).map (ε (T.F _)))]
  simp only [Category.assoc]
  rw [reassoc_of% h]
  simp [← Functor.map_comp_assoc]

omit [Preadditive C] in
/-- The composition isomorphisms of the action carry the images of an evaluation to each other. -/
theorem γ_mapEvaluation (T : GroupAction G C) (g h : G) (X : C) :
    ((T.γ g h).hom.app (Xᘁ : C) ⊗ₘ (T.γ g h).hom.app X) ≫ mapEvaluation T (g * h) X =
      μ (T.F g) _ _ ≫ (T.F g).map (mapEvaluation T h X) ≫ η (T.F g) := by
  have ht := NatTrans.IsMonoidal.tensor (τ := (T.γ g h).hom) (Xᘁ : C) X
  have hn := (T.γ g h).hom.naturality (ε_ X (Xᘁ : C))
  simp only [Functor.comp_map] at hn
  rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at ht
  unfold mapEvaluation
  rw [← reassoc_of% ht, ← reassoc_of% hn, γ_unit]
  simp

omit [RightRigidCategory C] in
/-- The comparisons for a colour and two further detours. -/
theorem Colour.moveIso_move (g h : G) (V : Colour S) :
    ((V.move h).moveIso g).hom ≫ (S.action.F g).map (V.moveIso h).hom ≫
        (S.action.γ g h).hom.app V.obj =
      eqToHom (congrArg Colour.obj (V.move_move g h)) ≫ (V.moveIso (g * h)).hom :=
  γ_inv_comp S.action g h V.1 V.2.2.obj

/-- Equal colours have the same evaluation. -/
theorem eqToHom_dual_evaluation {V W : Colour S} (h : V = W) :
    (eqToHom (congrArg (fun W : Colour S => (W.objᘁ : C)) h) ⊗ₘ eqToHom (congrArg Colour.obj h)) ≫
        ε_ W.obj (W.objᘁ : C) = ε_ V.obj (V.objᘁ : C) := by
  subst h
  simp

omit [Preadditive C] [RightRigidCategory C] in
/-- A morphism to a dual is determined by an evaluation. -/
theorem hom_ext_of_evaluation {A X Y Z : C} [ExactPairing X Y] (i : Z ≅ X) {f f' : A ⟶ Y}
    (h : (f ⊗ₘ i.hom) ≫ ε_ X Y = (f' ⊗ₘ i.hom) ≫ ε_ X Y) : f = f' := by
  have h' : f ▷ X ≫ ε_ X Y = f' ▷ X ≫ ε_ X Y := by
    rw [← cancel_epi (A ◁ i.hom)]
    simpa only [tensorHom_def', Category.assoc] using h
  have h1 := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X A ⟨Y⟩ f
  have h2 := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X A ⟨Y⟩ f'
  exact (cancel_mono (λ_ Y).inv).1 (h1.symm.trans ((congrArg _ h').trans h2))

/-- The comparisons for the dual of a colour and two further detours. -/
theorem Colour.moveDualIso_move (g h : G) (V : Colour S) :
    ((V.move h).moveDualIso g).hom ≫ (S.action.F g).map (V.moveDualIso h).hom ≫
        (S.action.γ g h).hom.app (V.objᘁ : C) =
      eqToHom (congrArg (fun W : Colour S => (W.objᘁ : C)) (V.move_move g h)) ≫
        (V.moveDualIso (g * h)).hom := by
  let _ := Functor.Monoidal.mapExactPairing (S.action.F (g * h)) V.obj (V.objᘁ : C)
  have hl := congrArg (fun f => μ (S.action.F g) _ _ ≫ (S.action.F g).map f ≫ η (S.action.F g))
    (moveDualIso_hom_evaluation h V)
  have hr : (eqToHom (congrArg (fun W : Colour S => (W.objᘁ : C)) (V.move_move g h)) ≫
      (V.moveDualIso (g * h)).hom ⊗ₘ eqToHom (congrArg Colour.obj (V.move_move g h)) ≫
        (V.moveIso (g * h)).hom) ≫ mapEvaluation S.action (g * h) V.obj = ε_ _ _ := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, moveDualIso_hom_evaluation,
      eqToHom_dual_evaluation (V.move_move g h)]
  refine hom_ext_of_evaluation (eqToIso (congrArg Colour.obj (V.move_move g h)) ≪≫
    V.moveIso (g * h)) (Eq.trans ?_ hr.symm)
  change (_ ⊗ₘ (eqToHom (congrArg Colour.obj (V.move_move g h)) ≫ (V.moveIso (g * h)).hom)) ≫
    mapEvaluation S.action (g * h) V.obj = _
  rw [← V.moveIso_move g h]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [γ_mapEvaluation, ← moveDualIso_hom_evaluation]
  refine congrArg (_ ≫ ·) (Eq.trans ?_ hl)
  simp

omit [Preadditive C] [RightRigidCategory C] in
/-- The composition isomorphism of the action at a tensor product. -/
theorem γ_tensor (T : GroupAction G C) (g h : G) (X Y : C) :
    (μ (T.F g) _ _ ≫ (T.F g).map (μ (T.F h) X Y)) ≫ (T.γ g h).hom.app (X ⊗ Y) =
      ((T.γ g h).hom.app X ⊗ₘ (T.γ g h).hom.app Y) ≫ μ (T.F (g * h)) X Y := by
  have ht := NatTrans.IsMonoidal.tensor (τ := (T.γ g h).hom) X Y
  rwa [Functor.LaxMonoidal.comp_μ] at ht

omit [Preadditive C] [RightRigidCategory C] in
/-- Two comparisons of the action for a product, side by side. -/
theorem γ_tensorHom (T : GroupAction G C) (g h : G) {A A' B X : C} {a : A ⟶ (T.F g).obj B}
    {b : B ⟶ (T.F h).obj X} {c : A ⟶ A'} {d : A' ⟶ (T.F (g * h)).obj X} {P P' Q Y : C}
    {p : P ⟶ (T.F g).obj Q} {q : Q ⟶ (T.F h).obj Y} {r : P ⟶ P'} {s : P' ⟶ (T.F (g * h)).obj Y}
    (h₁ : a ≫ (T.F g).map b ≫ (T.γ g h).hom.app X = c ≫ d)
    (h₂ : p ≫ (T.F g).map q ≫ (T.γ g h).hom.app Y = r ≫ s) :
    ((a ⊗ₘ p) ≫ μ (T.F g) B Q) ≫ (T.F g).map ((b ⊗ₘ q) ≫ μ (T.F h) X Y) ≫
        (T.γ g h).hom.app (X ⊗ Y) =
      (c ⊗ₘ r) ≫ (d ⊗ₘ s) ≫ μ (T.F (g * h)) X Y := by
  have ht := γ_tensor T g h X Y
  rw [tensorHom_comp_tensorHom_assoc, ← h₁, ← h₂]
  simp only [← tensorHom_comp_tensorHom, Category.assoc, ← ht]
  simp

/-- **The comparisons for a row and two further detours.** -/
theorem moveIso_moveRow (g h : G) : ∀ X : Row S,
    (moveIso g ((moveRow S h).obj X)).hom ≫ (S.action.F g).map (moveIso h X).hom ≫
        (S.action.γ g h).hom.app ((rowFunctor S).obj X) =
      eqToHom (congrArg (rowFunctor S).obj (moveRow_moveRow g h X)) ≫ (moveIso (g * h) X).hom
  | .of (V, true) => V.moveIso_move g h
  | .of (V, false) => V.moveDualIso_move g h
  | .unit => by
    have h := NatTrans.IsMonoidal.unit (τ := (S.action.γ g h).hom)
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at h
    exact h.trans (Category.id_comp _).symm
  | .tensor X Y => (γ_tensorHom S.action g h (moveIso_moveRow g h X) (moveIso_moveRow g h Y)).trans
      (congrArg (· ≫ ((moveIso (g * h) X).hom ⊗ₘ (moveIso (g * h) Y).hom) ≫
        μ (S.action.F (g * h)) ((rowFunctor S).obj X) ((rowFunctor S).obj Y))
        (eqToHom_tensor (moveRow_moveRow g h X) (moveRow_moveRow g h Y)).symm)

end FurtherTheory.GraphHQFT

end
