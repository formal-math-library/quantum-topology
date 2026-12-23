import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.ConjConj
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Slide
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedTwist

/-!
# Coloured ribbon graphs as coloured `G`-graphs

Let `C` be a braided pivotal category, all objects of which have degree `1` for some grading.  With
the trivial action it is a crossed category.

* `FurtherTheory.GraphHQFT.GraphDiagram.ofRibbon`: a diagram of a ribbon graph coloured by `C` as a
  diagram of a coloured `G`-graph.
* `FurtherTheory.GraphHQFT.GraphDiagram.eval_ofRibbon`: its morphism is the evaluation of
  Reshetikhin and Turaev.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] {γ : Grading G C}
  {hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X}

variable (h₁ : ∀ X, γ.component 1 X)

variable (k hγ) in
/-- A row of signed objects as a row of signed colours of degree `1`. -/
def ofRow : FreeMonoidalCategory (C × Bool) ⥤ Row (BraidedGCrossed.ofBraided k γ hγ) :=
  FreeMonoidalCategory.project fun p =>
    .of (((1, ⟨1, p.1, h₁ p.1⟩) : Colour (BraidedGCrossed.ofBraided k γ hγ)), p.2)

/-- The degree of a row of colours of degree `1`. -/
theorem rowDegree_ofRow : ∀ X : FreeMonoidalCategory (C × Bool),
    rowDegree ((ofRow k hγ h₁).obj X) = 1
  | .of (V, true) => by
    change (1 : G) * 1 * 1⁻¹ = 1
    simp
  | .of (V, false) => by
    change ((1 : G) * 1 * 1⁻¹)⁻¹ = 1
    simp
  | .unit => rfl
  | .tensor X Y => by
    change rowDegree ((ofRow k hγ h₁).obj X) * rowDegree ((ofRow k hγ h₁).obj Y) = 1
    rw [rowDegree_ofRow X, rowDegree_ofRow Y, mul_one]

/-- Rows of colours of degree `1` cross without a change of colours. -/
theorem moveRow_ofRow (X Y : FreeMonoidalCategory (C × Bool)) :
    (moveRow _ (rowDegree ((ofRow k hγ h₁).obj X))).obj ((ofRow k hγ h₁).obj Y) =
      (ofRow k hγ h₁).obj Y := by
  rw [rowDegree_ofRow, moveRow_one]

section Pure

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {A A' B B' E E' : D} {a : A ⟶ A'}
  {m : B ⟶ B'} {b : B ⟶ E} {b' : B' ⟶ E'} {n : E ⟶ E'}

/-- A commutative square beside a morphism on its left. -/
theorem whiskerLeft_square (h : m ≫ b' = b ≫ n) :
    A ◁ m ≫ (a ⊗ₘ b') = (a ⊗ₘ b) ≫ A' ◁ n := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h]
  simp

/-- A commutative square beside a morphism on its right. -/
theorem whiskerRight_square (h : m ≫ b' = b ≫ n) :
    m ▷ A ≫ (b' ⊗ₘ a) = (b ⊗ₘ a) ≫ n ▷ A' := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h]
  simp

/-- The partial trace on the right, as a composite of juxtapositions. -/
theorem rightPartialTrace_eq_comp (X X' : D) [ExactPairing X X'] [ExactPairing X' X] {V W : D}
    (f : V ⊗ X ⟶ W ⊗ X) :
    (ρ_ V).inv ≫ (𝟙 V ⊗ₘ η_ X X') ≫ (α_ V X X').inv ≫ (f ⊗ₘ 𝟙 X') ≫ (α_ W X X').hom ≫
      (𝟙 W ⊗ₘ ε_ X' X) ≫ (ρ_ W).hom = Pivotal.rightPartialTrace X X' f := by
  simp [Pivotal.rightPartialTrace]

/-- The partial trace on the left, as a composite of juxtapositions. -/
theorem leftPartialTrace_eq_comp (X X' : D) [ExactPairing X X'] [ExactPairing X' X] {V W : D}
    (f : X ⊗ V ⟶ X ⊗ W) :
    (λ_ V).inv ≫ (η_ X' X ⊗ₘ 𝟙 V) ≫ (α_ X' X V).hom ≫ (𝟙 X' ⊗ₘ f) ≫ (α_ X' X W).inv ≫
      (ε_ X X' ⊗ₘ 𝟙 W) ≫ (λ_ W).hom = Pivotal.leftPartialTrace X X' f := by
  simp [Pivotal.leftPartialTrace]

end Pure

variable [RightRigidCategory C]

variable (k hγ) in
/-- The object of a row of signed objects, in both senses. -/
def ofRowIso : ∀ X : FreeMonoidalCategory (C × Bool),
    (rowFunctor _).obj ((ofRow k hγ h₁).obj X) ≅ RibbonDiagramB.obj X
  | .of (V, true) => Iso.refl V
  | .of (V, false) => Iso.refl (Vᘁ : C)
  | .unit => Iso.refl (𝟙_ C)
  | .tensor X Y => ofRowIso X ⊗ᵢ ofRowIso Y

/-- The two senses agree on rebracketings. -/
theorem ofRowIso_naturality {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    (rowFunctor _).map ((ofRow k hγ h₁).map s) ≫ (ofRowIso k hγ h₁ Y).hom =
      (ofRowIso k hγ h₁ X).hom ≫ (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map s := by
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => simp [RibbonDiagramB.obj]
  | α_hom X Y Z => exact (associator_naturality _ _ _).symm
  | α_inv X Y Z => exact (associator_inv_naturality _ _ _).symm
  | l_hom X =>
    exact ((congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)).symm
  | l_inv X =>
    exact (congrArg ((λ_ _).inv ≫ ·) (id_tensorHom _ _)).trans (leftUnitor_inv_naturality _).symm
  | ρ_hom X =>
    exact ((congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)).symm
  | ρ_inv X =>
    exact (congrArg ((ρ_ _).inv ≫ ·) (tensorHom_id _ _)).trans (rightUnitor_inv_naturality _).symm
  | comp s t hs ht =>
    simp only [Functor.map_comp, Category.assoc, ht]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (Category.assoc _ _ _))
  | whiskerLeft X s hs =>
    induction s using Quotient.inductionOn
    exact (congrArg (· ≫ _) (rowFunctor_map_whiskerLeft _ _)).trans
      (whiskerLeft_square (a := (ofRowIso k hγ h₁ X).hom) hs)
  | whiskerRight s Z hs =>
    induction s using Quotient.inductionOn
    exact (congrArg (· ≫ _) (rowFunctor_map_whiskerRight _ _)).trans
      (whiskerRight_square (a := (ofRowIso k hγ h₁ Z).hom) hs)

/-- With the trivial action, a detour of element `1` before a row changes nothing. -/
theorem moveIso_ofBraided {g : G} (hg : g = 1) {Y : Row (BraidedGCrossed.ofBraided k γ hγ)}
    (h : (moveRow _ g).obj Y = Y) :
    ((moveIso g Y).hom : (rowFunctor _).obj ((moveRow _ g).obj Y) ⟶ (rowFunctor _).obj Y) =
      eqToHom (congrArg (rowFunctor _).obj h) := by
  subst hg
  rw [← moveIso_one, BraidedGCrossed.ofBraided_unitIso_hom_app]
  exact (Category.comp_id _).symm

namespace GraphDiagram

/-- The closure of the strands of the row `Z` on the right of a diagram. -/
def rightClosure {T : BraidedGCrossed k G C} {X Y : Row T} (Z : Row T)
    (f : GraphDiagram T (X.tensor Z) (Y.tensor Z)) : GraphDiagram T X Y :=
  (GraphDiagram.strands (ρ_ X).inv).comp <| ((id X).tensor (.cup Z (dualRow Z) rfl)).comp <|
    (GraphDiagram.strands (α_ X Z (dualRow Z)).inv).comp <| (f.tensor (id (dualRow Z))).comp <|
      (GraphDiagram.strands (α_ Y Z (dualRow Z)).hom).comp <|
        ((id Y).tensor (.cap (dualRow Z) Z (dualRow_dualRow Z))).comp <| .strands (ρ_ Y).hom

/-- The closure of the strands of the row `Z` on the left of a diagram. -/
def leftClosure {T : BraidedGCrossed k G C} {X Y : Row T} (Z : Row T)
    (f : GraphDiagram T (Z.tensor X) (Z.tensor Y)) : GraphDiagram T X Y :=
  (GraphDiagram.strands (λ_ X).inv).comp <|
    ((GraphDiagram.cup (dualRow Z) Z (dualRow_dualRow Z)).tensor (id X)).comp <|
    (GraphDiagram.strands (α_ (dualRow Z) Z X).hom).comp <| ((id (dualRow Z)).tensor f).comp <|
      (GraphDiagram.strands (α_ (dualRow Z) Z Y).inv).comp <|
        ((GraphDiagram.cap Z (dualRow Z) rfl).tensor (id Y)).comp <| .strands (λ_ Y).hom

/-- A coloured ribbon graph as a coloured `G`-graph: all colours have degree `1`, and a full twist
of a row is the closure of a crossing. -/
def ofRibbon : ∀ {X Y : FreeMonoidalCategory (C × Bool)}, RibbonDiagramB C X Y →
    GraphDiagram (BraidedGCrossed.ofBraided k γ hγ) ((ofRow k hγ h₁).obj X) ((ofRow k hγ h₁).obj Y)
  | _, _, .id X => id _
  | _, _, .comp f g => (ofRibbon f).comp (ofRibbon g)
  | _, _, .tensor f g => (ofRibbon f).tensor (ofRibbon g)
  | _, _, .struct s => .strands ((ofRow k hγ h₁).map s)
  | _, _, .crossing X Y => .crossing _ _ _ (moveRow_ofRow h₁ X Y)
  | _, _, .crossingInv X Y => .crossingInv _ _ _ (moveRow_ofRow h₁ X Y)
  | _, _, .twist X => rightClosure _ (.crossing _ _ _ (moveRow_ofRow h₁ X X))
  | _, _, .twistInv X => leftClosure _ (.crossingInv _ _ _ (moveRow_ofRow h₁ X X))
  | _, _, .cup V => .cup _ _ rfl
  | _, _, .cap V => .cap _ _ rfl
  | _, _, .coupon X Y f => .coupon _ _ ((ofRowIso k hγ h₁ X).hom ≫ f ≫ (ofRowIso k hγ h₁ Y).inv)

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

omit [BraidedCategory C] in
/-- The morphism of a closure on the right is the partial trace. -/
theorem eval_rightClosure {T : BraidedGCrossed k G C} {X Y : Row T} (Z : Row T)
    (f : GraphDiagram T (X.tensor Z) (Y.tensor Z)) :
    (rightClosure Z f).eval =
      Pivotal.rightPartialTrace ((rowFunctor T).obj Z) (((rowFunctor T).obj Z)ᘁ : C) f.eval :=
  let _ := pairing (rfl : dualRow Z = _)
  let _ := pairing (dualRow_dualRow Z)
  (rightPartialTrace_eq_comp ((rowFunctor T).obj Z) ((rowFunctor T).obj (dualRow Z)) f.eval).trans
    (Pivotal.rightPartialTrace_eq_of_matesAgree _ _ _
      (matesAgree_pairing rfl (dualRow_dualRow Z)) f.eval)

omit [BraidedCategory C] in
/-- The morphism of a closure on the left is the partial trace. -/
theorem eval_leftClosure {T : BraidedGCrossed k G C} {X Y : Row T} (Z : Row T)
    (f : GraphDiagram T (Z.tensor X) (Z.tensor Y)) :
    (leftClosure Z f).eval =
      Pivotal.leftPartialTrace ((rowFunctor T).obj Z) (((rowFunctor T).obj Z)ᘁ : C) f.eval :=
  let _ := pairing (rfl : dualRow Z = _)
  let _ := pairing (dualRow_dualRow Z)
  (leftPartialTrace_eq_comp ((rowFunctor T).obj Z) ((rowFunctor T).obj (dualRow Z)) f.eval).trans
    (Pivotal.leftPartialTrace_eq_of_matesAgree _ _ _
      (matesAgree_pairing rfl (dualRow_dualRow Z)) f.eval)

/-- The crossing of two rows of colours of degree `1` goes to their braiding. -/
theorem eval_crossing_ofRow (X Y : FreeMonoidalCategory (C × Bool)) :
    (GraphDiagram.crossing _ _ _ (moveRow_ofRow (k := k) (hγ := hγ) h₁ X Y)).eval =
      (β_ ((rowFunctor _).obj ((ofRow k hγ h₁).obj X))
        ((rowFunctor _).obj ((ofRow k hγ h₁).obj Y))).hom := by
  rw [eval_crossing, crossingIso_hom, Category.assoc, ← comp_whiskerRight,
    ← moveIso_ofBraided (rowDegree_ofRow h₁ X) (moveRow_ofRow h₁ X Y)]
  have h := congrArg (fun f => (β_ ((rowFunctor _).obj ((ofRow k hγ h₁).obj X))
    ((rowFunctor _).obj ((ofRow k hγ h₁).obj Y))).hom ≫ f ▷ _)
      (moveIso (rowDegree ((ofRow k hγ h₁).obj X)) ((ofRow k hγ h₁).obj Y)).inv_hom_id
  exact h.trans ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _))

/-- The opposite crossing goes to the inverse. -/
theorem eval_crossingInv_ofRow (X Y : FreeMonoidalCategory (C × Bool)) :
    (GraphDiagram.crossingInv _ _ _ (moveRow_ofRow (k := k) (hγ := hγ) h₁ X Y)).eval =
      (β_ ((rowFunctor _).obj ((ofRow k hγ h₁).obj X))
        ((rowFunctor _).obj ((ofRow k hγ h₁).obj Y))).inv := by
  have h := eval_crossing_comp_eval_crossingInv _ _ _ (moveRow_ofRow (k := k) (hγ := hγ) h₁ X Y)
  rw [eval_crossing_ofRow] at h
  exact ((Iso.inv_comp_eq _).2 h.symm).symm.trans (Category.comp_id _)

/-- **The morphism of a coloured ribbon graph is the same in both senses.** -/
theorem eval_ofRibbon : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y),
    (ofRibbon (k := k) (hγ := hγ) h₁ D).eval ≫ (ofRowIso k hγ h₁ Y).hom =
      (ofRowIso k hγ h₁ X).hom ≫
        RibbonDiagramB.eval (pivotalTwist C pivotalIso pivotalIso_naturality) D
  | _, _, .id X => by
    change (rowFunctor _).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  | _, _, .comp f g => by
    change ((ofRibbon h₁ f).eval ≫ (ofRibbon h₁ g).eval) ≫ _ = _ ≫
      RibbonDiagramB.eval _ f ≫ RibbonDiagramB.eval _ g
    rw [Category.assoc, eval_ofRibbon g, ← Category.assoc, eval_ofRibbon f, Category.assoc]
  | _, _, .tensor f g =>
    (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·) (eval_ofRibbon f)
      (eval_ofRibbon g)).trans (tensorHom_comp_tensorHom _ _ _ _).symm)
  | _, _, .struct s => ofRowIso_naturality h₁ s
  | _, _, .crossing X Y =>
    (congrArg (· ≫ _) (eval_crossing_ofRow h₁ X Y)).trans
      (BraidedCategory.braiding_naturality (ofRowIso k hγ h₁ X).hom (ofRowIso k hγ h₁ Y).hom).symm
  | _, _, .crossingInv X Y =>
    (congrArg (· ≫ _) (eval_crossingInv_ofRow h₁ X Y)).trans
      (BraidedCategory.braiding_inv_naturality (ofRowIso k hγ h₁ Y).hom
        (ofRowIso k hγ h₁ X).hom).symm
  | _, _, .twist X => by
    have h : (rightClosure _ (.crossing _ _ _ (moveRow_ofRow (k := k) (hγ := hγ) h₁ X X))).eval =
        (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app
          ((rowFunctor _).obj ((ofRow k hγ h₁).obj X)) := by
      rw [eval_rightClosure, eval_crossing_ofRow]
      exact (pivotalTwist_hom_app_eq_rightPartialTrace _).symm
    exact (congrArg (· ≫ _) h).trans ((pivotalTwist C pivotalIso
      pivotalIso_naturality).hom.naturality _).symm
  | _, _, .twistInv X => by
    have h : (leftClosure _ (.crossingInv _ _ _
        (moveRow_ofRow (k := k) (hγ := hγ) h₁ X X))).eval =
        (pivotalTwist C pivotalIso pivotalIso_naturality).inv.app
          ((rowFunctor _).obj ((ofRow k hγ h₁).obj X)) := by
      rw [eval_leftClosure, eval_crossingInv_ofRow]
      exact (pivotalTwist_inv_app_eq_leftPartialTrace _).symm
    exact (congrArg (· ≫ _) h).trans ((pivotalTwist C pivotalIso
      pivotalIso_naturality).inv.naturality _).symm
  | _, _, .cup V => by
    change η_ V (Vᘁ : C) ≫ (𝟙 V ⊗ₘ 𝟙 (Vᘁ : C)) = 𝟙 (𝟙_ C) ≫ η_ V (Vᘁ : C)
    simp
  | _, _, .cap V => by
    change ε_ V (Vᘁ : C) ≫ 𝟙 (𝟙_ C) = (𝟙 (Vᘁ : C) ⊗ₘ 𝟙 V) ≫ ε_ V (Vᘁ : C)
    simp
  | _, _, .coupon X Y f => by
    change ((ofRowIso k hγ h₁ X).hom ≫ f ≫ (ofRowIso k hγ h₁ Y).inv) ≫ _ = _ ≫ f
    simp

end GraphDiagram

end FurtherTheory.GraphHQFT

end
