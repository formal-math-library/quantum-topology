import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Duality

/-!
# The morphism of a conjugate diagram

* `FurtherTheory.GraphHQFT.GraphDiagram.eval_conj`: it is the image under the action of the morphism
  of the diagram.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal
open RibbonDiagramB (dualRow)

universe w w' v u v₂ u₂

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphDiagram

/-- A commutative square with two invertible sides, read backwards. -/
theorem comp_eq_comp_map_of_inverse {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {A B : D} {A' B' : C} {f : A ⟶ B} {f' : B ⟶ A} {h : A' ⟶ B'} {h' : B' ⟶ A'}
    {a : A ⟶ F.obj A'} {b : B ⟶ F.obj B'} (hf : f' ≫ f = 𝟙 B) (hh : h ≫ h' = 𝟙 A')
    (e : f ≫ b = a ≫ F.map h) : f' ≫ a = b ≫ F.map h' := by
  have e' : a = f ≫ b ≫ F.map h' := by
    rw [reassoc_of% e, ← F.map_comp, hh, F.map_id, Category.comp_id]
  rw [e', reassoc_of% hf]

section Pure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' : C}

/-- The evaluation of a tensor product, one cap inside the other. -/
theorem tensor_evaluation_left [ExactPairing A A'] [ExactPairing B B'] :
    ε_ (A ⊗ B) (B' ⊗ A') = (α_ B' A' (A ⊗ B)).hom ≫ ((𝟙 B' ⊗ₘ ((α_ A' A B).inv ≫
      (ε_ A A' ⊗ₘ 𝟙 B) ≫ (λ_ B).hom)) ≫ ε_ B B') := by
  rw [ExactPairing.tensor_evaluation, id_tensorHom, tensorHom_id]
  monoidal

end Pure

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The morphism of a crossing. -/
theorem eval_crossing {X Y Y' : Row S} (h : (moveRow S (rowDegree X)).obj Y = Y') :
    (GraphDiagram.crossing X Y Y' h).eval = (crossingIso (component_rowDegree X) Y).hom ≫
      eqToHom (congrArg (rowFunctor S).obj h) ▷ (rowFunctor S).obj X := by
  subst h
  have e : (crossingIso (component_rowDegree X) Y).hom ≫ eqToHom rfl ▷ (rowFunctor S).obj X =
    (crossingIso (component_rowDegree X) Y).hom := by simp
  exact e.symm

/-- The morphisms of the two crossings are inverse to each other. -/
theorem eval_crossing_comp_eval_crossingInv (X Y Y' : Row S)
    (h : (moveRow S (rowDegree X)).obj Y = Y') :
    (GraphDiagram.crossing X Y Y' h).eval ≫ (GraphDiagram.crossingInv X Y Y' h).eval =
      𝟙 ((rowFunctor S).obj (X.tensor Y)) := by
  subst h
  exact Iso.hom_inv_id _

/-- The morphisms of the two crossings are inverse to each other, in the other order. -/
theorem eval_crossingInv_comp_eval_crossing (X Y Y' : Row S)
    (h : (moveRow S (rowDegree X)).obj Y = Y') :
    (GraphDiagram.crossingInv X Y Y' h).eval ≫ (GraphDiagram.crossing X Y Y' h).eval =
      𝟙 ((rowFunctor S).obj (Y'.tensor X)) := by
  subst h
  exact Iso.inv_hom_id _

/-- The morphism of a composite diagram. -/
theorem eval_comp {X Y Z : Row S} (f : GraphDiagram S X Y) (g : GraphDiagram S Y Z) :
    (f.comp g).eval = f.eval ≫ g.eval :=
  rfl

/-- The morphism of two diagrams side by side. -/
theorem eval_tensor {X Y X' Y' : Row S} (f : GraphDiagram S X Y) (g : GraphDiagram S X' Y') :
    (f.tensor g).eval = (f.eval ⊗ₘ g.eval : (rowFunctor S).obj X ⊗ (rowFunctor S).obj X' ⟶
      (rowFunctor S).obj Y ⊗ (rowFunctor S).obj Y') :=
  rfl

/-- The morphism of parallel strands. -/
theorem eval_id (X : Row S) : (GraphDiagram.id X).eval = 𝟙 ((rowFunctor S).obj X) :=
  rfl

/-- The cups and caps that join two rows make their objects dual. -/
@[instance_reducible]
def pairing {X X' : Row S} (h : dualRow X = X') :
    ExactPairing ((rowFunctor S).obj X) ((rowFunctor S).obj X') where
  coevaluation' := (GraphDiagram.cup X X' h).eval
  evaluation' := (GraphDiagram.cap X X' h).eval
  coevaluation_evaluation' := by
    subst h
    exact (rowPairing X).coevaluation_evaluation'
  evaluation_coevaluation' := by
    subst h
    exact (rowPairing X).evaluation_coevaluation'

/-- The caps of two rows side by side are nested. -/
theorem eval_cap_tensor {X X' Y Y' : Row S} (h : dualRow X = X') (h' : dualRow Y = Y') :
    (GraphDiagram.cap (X.tensor Y) (Y'.tensor X')
        (congrArg₂ FreeMonoidalCategory.tensor h' h)).eval =
      ((GraphDiagram.strands (α_ Y' X' (X.tensor Y)).hom).comp <|
        ((id Y').tensor <| (GraphDiagram.strands (α_ X' X Y).inv).comp <|
          ((GraphDiagram.cap X X' h).tensor (id Y)).comp <| .strands (λ_ Y).hom).comp <|
            .cap Y Y' h').eval := by
  subst h h'
  exact @tensor_evaluation_left C _ _ _ _ _ _ (rowPairing X) (rowPairing Y)

/-- The property of a diagram that the morphism of its conjugate by `g` is the image of its own
morphism under the action of `g`. -/
def IsEquivariant (g : G) {X Y : Row S} (f : GraphDiagram S X Y) : Prop :=
  (f.conj g).eval ≫ (moveIso g Y).hom = (moveIso g X).hom ≫ (S.action.F g).map f.eval

/-- Composites of equivariant diagrams are equivariant. -/
theorem IsEquivariant.comp {g : G} {X Y Z : Row S} {f : GraphDiagram S X Y} {h : GraphDiagram S Y Z}
    (hf : f.IsEquivariant g) (hh : h.IsEquivariant g) : (f.comp h).IsEquivariant g := by
  change ((f.conj g).eval ≫ (h.conj g).eval) ≫ _ = _ ≫ (S.action.F g).map (f.eval ≫ h.eval)
  rw [Category.assoc, hh, reassoc_of% hf, Functor.map_comp]

/-- Two equivariant diagrams side by side are equivariant. -/
theorem IsEquivariant.tensor {g : G} {X Y X' Y' : Row S} {f : GraphDiagram S X Y}
    {h : GraphDiagram S X' Y'} (hf : f.IsEquivariant g) (hh : h.IsEquivariant g) :
    (f.tensor h).IsEquivariant g :=
  tensorHom_comp_μ (S.action.F g) hf hh

/-- Parallel strands are equivariant. -/
theorem isEquivariant_strands (g : G) {X Y : Row S} (s : X ⟶ Y) :
    (GraphDiagram.strands s).IsEquivariant g :=
  moveIso_naturality g s

/-- Caps are equivariant. -/
theorem isEquivariant_cap (g : G) (hF : IsPivotalFunctor (S.action.F g)) :
    ∀ (X X' : Row S) (h : dualRow X = X'), (GraphDiagram.cap X X' h).IsEquivariant g
  | .of (V, true), _, rfl => comp_ε_of_comp_η _ (moveDualIso_hom_evaluation g V)
  | .of (V, false), _, rfl => comp_ε_of_comp_η _ (moveIso_tensor_moveDualIso_evaluation g hF V)
  | .unit, _, rfl => rightUnitor_hom_comp _ _
  | .tensor X Y, _, rfl => by
    have h := (isEquivariant_strands g (α_ (dualRow Y) (dualRow X) (X.tensor Y)).hom).comp
      (((isEquivariant_strands g (𝟙 (dualRow Y))).tensor
        ((isEquivariant_strands g (α_ (dualRow X) X Y).inv).comp
          (((isEquivariant_cap g hF X _ rfl).tensor (isEquivariant_strands g (𝟙 Y))).comp
            (isEquivariant_strands g (λ_ Y).hom)))).comp (isEquivariant_cap g hF Y _ rfl))
    have h₁ := eval_cap_tensor (X := X) (Y := Y) rfl rfl
    have h₂ := eval_cap_tensor (dualRow_moveRow g X) (dualRow_moveRow g Y)
    exact (congrArg (· ≫ _) h₂).trans
      (h.trans (congrArg (fun t => _ ≫ (S.action.F g).map t) h₁.symm))

/-- Cups are equivariant. -/
theorem isEquivariant_cup (g : G) (hF : IsPivotalFunctor (S.action.F g)) (X X' : Row S)
    (h : dualRow X = X') : (GraphDiagram.cup X X' h).IsEquivariant g :=
  let _ := pairing h
  let _ := pairing ((dualRow_moveRow g X).trans (congrArg (moveRow S g).obj h))
  coevaluation_tensorHom_μ (S.action.F g) (moveIso g X) (moveIso g X')
    (isEquivariant_cap g hF X X' h)

/-- The morphism of the conjugate of a crossing is the image of the morphism of the crossing. -/
theorem eval_conj_crossing (g : G) (X Y Y' : Row S) (h : (moveRow S (rowDegree X)).obj Y = Y') :
    ((GraphDiagram.crossing X Y Y' h).conj g).eval ≫ ((moveIso g Y').hom ⊗ₘ (moveIso g X).hom) ≫
        μ (S.action.F g) _ _ =
      (((moveIso g X).hom ⊗ₘ (moveIso g Y).hom) ≫ μ (S.action.F g) _ _) ≫
        (S.action.F g).map (GraphDiagram.crossing X Y Y' h).eval := by
  subst h
  have hd := rowDegree_moveRow (S := S) g X
  have hA : S.grading.component (g * rowDegree X * g⁻¹)
      ((rowFunctor S).obj ((moveRow S g).obj X)) := hd ▸ component_rowDegree _
  have h₁ := μ_map_crossingIso (S := S) g (component_rowDegree X) Y
  have h₂ := crossingIso_naturality_left hA (S.map_component g _ _ (component_rowDegree X))
    (moveIso g X).hom ((moveRow S g).obj Y)
  have h₃ := crossingIso_comp_eqToHom hd (component_rowDegree _) hA ((moveRow S g).obj Y)
  have key : ((crossingIso (component_rowDegree ((moveRow S g).obj X)) ((moveRow S g).obj Y)).hom ≫
      eqToHom (congrArg (rowFunctor S).obj (moveRow_rowDegree_moveRow g rfl)) ▷ _) ≫
        ((moveIso g ((moveRow S (rowDegree X)).obj Y)).hom ⊗ₘ (moveIso g X).hom) ≫
          μ (S.action.F g) _ _ =
      (((moveIso g X).hom ⊗ₘ (moveIso g Y).hom) ≫ μ (S.action.F g) _ _) ≫
        (S.action.F g).map (crossingIso (component_rowDegree X) Y).hom := by
    simp only [Category.assoc]
    rw [h₁, MonoidalCategory.tensorHom_def (moveIso g X).hom, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, reassoc_of% h₂, ← h₃, whisker_exchange_assoc]
    simp [MonoidalCategory.tensorHom_def]
  exact (congrArg (· ≫ _) (eval_crossing (moveRow_rowDegree_moveRow g rfl))).trans key

/-- **The morphism of the conjugate of a diagram is the image under the action of the morphism of
the diagram.** -/
theorem eval_conj (hF : ∀ g, IsPivotalFunctor (S.action.F g)) (g : G) :
    ∀ {X Y : Row S} (f : GraphDiagram S X Y),
      (f.conj g).eval ≫ (moveIso g Y).hom = (moveIso g X).hom ≫ (S.action.F g).map f.eval
  | _, _, .strands s => isEquivariant_strands g s
  | _, _, .comp f h => IsEquivariant.comp (eval_conj hF g f) (eval_conj hF g h)
  | _, _, .tensor f h => IsEquivariant.tensor (eval_conj hF g f) (eval_conj hF g h)
  | _, _, .crossing X Y Y' h => eval_conj_crossing g X Y Y' h
  | _, _, .crossingInv X Y Y' h => comp_eq_comp_map_of_inverse
    (eval_crossingInv_comp_eval_crossing _ _ _ _) (eval_crossing_comp_eval_crossingInv _ _ _ _)
    (eval_conj_crossing g X Y Y' h)
  | _, _, .cup X X' h => isEquivariant_cup g (hF g) X X' h
  | _, _, .cap X X' h => isEquivariant_cap g (hF g) X X' h
  | _, _, .coupon X Y f => by
    change ((moveIso g X).hom ≫ (S.action.F g).map f ≫ (moveIso g Y).inv) ≫ (moveIso g Y).hom =
      (moveIso g X).hom ≫ (S.action.F g).map f
    simp

end FurtherTheory.GraphHQFT.GraphDiagram

end
