/-
Actions of a bimonoid on objects and on tensor products, and maps linear for them.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.ActionAlgebra
import Canon.Lemmas.HandleCalculus.BPHopf.Integrals

/-!
# Actions of a Hopf algebra used for layered states

An action is a morphism `X ⊗ Y ⟶ Y`.  Two actions on one object compose through the
comultiplication,
`compAct c b` letting the second part of the comultiplication act first by `c`, and the action on a
tensor product is the composite of the actions on the two factors.

## Main definitions

* `HandleCalculus.FreeBP.IsModule`, `IsLinear`: modules and linear maps.
* `compAct`, `tensorAct`, `trivialAct`, `rightAct`, `adjointAct`: the actions.

## Main results

* `IsLinear.of_generate_left`, `IsLinear.of_generate_right`: linearity need only be checked next to
  the unit of a free factor, and linear maps agreeing there are equal.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y Z W : C}

/-- An action of a monoid: unital and associative. -/
structure IsModule (a : X ⊗ Y ⟶ Y) : Prop where
  one_act : η[X] ▷ Y ≫ a = (λ_ Y).hom
  mul_act : μ[X] ▷ Y ≫ a = (α_ X X Y).hom ≫ X ◁ a ≫ a

/-- A map intertwining two actions. -/
def IsLinear (a : X ⊗ Y ⟶ Y) (b : X ⊗ Z ⟶ Z) (f : Y ⟶ Z) : Prop :=
  X ◁ f ≫ b = a ≫ f

/-- The composite of two actions through the comultiplication, the right part acting first. -/
def compAct (c b : X ⊗ Y ⟶ Y) : X ⊗ Y ⟶ Y :=
  Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ c ≫ b

/-- The action on a tensor product. -/
def tensorAct (a : X ⊗ Y ⟶ Y) (b : X ⊗ Z ⟶ Z) : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ Z :=
  compAct (actRight Y b) (actLeft a Z)

/-- The action through the counit. -/
def trivialAct (X Y : C) [HopfObj X] : X ⊗ Y ⟶ Y :=
  ε[X] ▷ Y ≫ (λ_ Y).hom

/-- Multiplication from the right by the antipode of an element passing over. -/
def rightAct (X : C) [HopfObj X] : X ⊗ X ⟶ X :=
  (β_ X X).hom ≫ X ◁ 𝒮[X] ≫ μ[X]

/-- The adjoint action. -/
def adjointAct (X : C) [HopfObj X] : X ⊗ X ⟶ X :=
  compAct (rightAct X) μ[X]

omit [BraidedCategory C] [HopfObj X] in
/-- The identity is linear. -/
theorem IsLinear.id (a : X ⊗ Y ⟶ Y) : IsLinear a a (𝟙 Y) := by simp [IsLinear]

omit [BraidedCategory C] [HopfObj X] in
/-- Linear maps compose. -/
theorem IsLinear.comp {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {c : X ⊗ W ⟶ W} {f : Y ⟶ Z} {g : Z ⟶ W}
    (hf : IsLinear a b f) (hg : IsLinear b c g) : IsLinear a c (f ≫ g) := by
  simp only [IsLinear] at hf hg ⊢
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, reassoc_of% hf]

omit [BraidedCategory C] [HopfObj X] in
/-- The inverse of a linear map is linear. -/
theorem IsLinear.inverse {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {f : Y ⟶ Z} {g : Z ⟶ Y}
    (hf : IsLinear a b f) (hfg : f ≫ g = 𝟙 Y) (hgf : g ≫ f = 𝟙 Z) : IsLinear b a g := by
  simp only [IsLinear] at hf ⊢
  calc X ◁ g ≫ a = X ◁ g ≫ (a ≫ f) ≫ g := by simp [hfg]
    _ = (X ◁ g ≫ X ◁ f) ≫ b ≫ g := by
        rw [← hf]
        simp
    _ = b ≫ g := by
        rw [← MonoidalCategory.whiskerLeft_comp, hgf]
        simp

/-- A map linear for two actions is linear for their composite. -/
theorem IsLinear.compose {c b : X ⊗ Y ⟶ Y} {c' b' : X ⊗ Z ⟶ Z} {f : Y ⟶ Z}
    (hc : IsLinear c c' f) (hb : IsLinear b b' f) :
    IsLinear (compAct c b) (compAct c' b') f := by
  simp only [IsLinear, compAct] at hc hb ⊢
  calc _ = 𝟙 _ ⊗≫ (X ◁ f ≫ Δ[X] ▷ Z) ⊗≫ X ◁ c' ⊗≫ b' := by monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (X ◁ f ≫ c') ⊗≫ b' := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ c ⊗≫ (X ◁ f ≫ b') := by
        rw [hc]
        monoidal
    _ = _ := by
        rw [hb]
        monoidal

omit [BraidedCategory C] [HopfObj X] in
/-- Products with a linear map are linear for the action on the first factor. -/
theorem actLeft_linear {a : X ⊗ Y ⟶ Y} {a' : X ⊗ W ⟶ W} {f : Y ⟶ W} (hf : IsLinear a a' f)
    {Z' : C} (g : Z ⟶ Z') : IsLinear (actLeft a Z) (actLeft a' Z') (f ⊗ₘ g) := by
  simp only [IsLinear] at hf ⊢
  simp only [actLeft, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ (X ◁ f) ▷ Z ⊗≫ ((X ⊗ W) ◁ g ≫ a' ▷ Z') := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ f ≫ a') ▷ Z ⊗≫ W ◁ g := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [hf]
        monoidal

omit [HopfObj X] in
/-- Products with a linear map are linear for the action on the second factor. -/
theorem actRight_linear {b : X ⊗ Z ⟶ Z} {b' : X ⊗ W ⟶ W} {g : Z ⟶ W} (hg : IsLinear b b' g)
    {Y' : C} (f : Y ⟶ Y') : IsLinear (actRight Y b) (actRight Y' b') (f ⊗ₘ g) := by
  simp only [IsLinear] at hg ⊢
  simp only [actRight, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ (X ◁ f) ▷ Z ⊗≫ ((X ⊗ Y') ◁ g ≫ (β_ X Y').hom ▷ W) ⊗≫ Y' ◁ b' := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ◁ f) ≫ (β_ X Y').hom) ▷ Z ⊗≫ Y' ◁ (X ◁ g ≫ b') := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ X Y).hom ▷ Z ⊗≫ (f ▷ (X ⊗ Z) ≫ Y' ◁ b) ⊗≫ Y' ◁ g := by
        rw [BraidedCategory.braiding_naturality_right, hg]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- Tensor products of linear maps are linear. -/
theorem IsLinear.tensor {a : X ⊗ Y ⟶ Y} {a' : X ⊗ W ⟶ W} {f : Y ⟶ W} {V : C} {b : X ⊗ Z ⟶ Z}
    {b' : X ⊗ V ⟶ V} {g : Z ⟶ V} (hf : IsLinear a a' f) (hg : IsLinear b b' g) :
    IsLinear (tensorAct a b) (tensorAct a' b') (f ⊗ₘ g) :=
  (actRight_linear hg f).compose (actLeft_linear hf g)

/-- Composing actions is associative. -/
theorem compAct_assoc (c d e : X ⊗ Y ⟶ Y) :
    compAct c (compAct d e) = compAct (compAct c d) e := by
  simp only [compAct]
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ (X ◁ c ≫ Δ[X] ▷ Y) ⊗≫ X ◁ d ⊗≫ e := by monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ Y ⊗≫ X ◁ X ◁ c ⊗≫ X ◁ d ⊗≫ e := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [← ComonObj.comul_assoc]
        monoidal

/-- The trivial action is a left identity for composition of actions. -/
theorem compAct_trivial_left (b : X ⊗ Y ⟶ Y) : compAct (trivialAct X Y) b = b := by
  simp only [compAct, trivialAct]
  calc _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ▷ Y ⊗≫ b := by monoidal
    _ = _ := by
        rw [ComonObj.comul_counit]
        monoidal

/-- The trivial action is a right identity for composition of actions. -/
theorem compAct_trivial_right (c : X ⊗ Y ⟶ Y) : compAct c (trivialAct X Y) = c := by
  simp only [compAct, trivialAct]
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ (X ◁ c ≫ ε[X] ▷ Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ Y ⊗≫ c := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ComonObj.counit_comul]
        monoidal

/-- Acting on a first factor respects composition of actions. -/
theorem actLeft_compAct (c b : X ⊗ Y ⟶ Y) (Z : C) :
    actLeft (compAct c b) Z = compAct (actLeft c Z) (actLeft b Z) := by
  simp only [actLeft, compAct]
  monoidal

/-- Acting on a second factor respects composition of actions. -/
theorem actRight_compAct (c b : X ⊗ Z ⟶ Z) (Y : C) :
    actRight Y (compAct c b) = compAct (actRight Y c) (actRight Y b) := by
  simp only [actRight, compAct]
  calc _ = 𝟙 _ ⊗≫ ((β_ X Y).hom ≫ Y ◁ Δ[X]) ▷ Z ⊗≫ Y ◁ X ◁ c ⊗≫ Y ◁ b := by monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ▷ Z ⊗≫ X ◁ (β_ X Y).hom ▷ Z ⊗≫
        ((β_ X Y).hom ▷ (X ⊗ Z) ≫ (Y ⊗ X) ◁ c) ⊗≫ Y ◁ b := by
        rw [← BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- The trivial action on a first factor is trivial. -/
theorem actLeft_trivial (Z : C) :
    actLeft (trivialAct X Y) Z = trivialAct X (Y ⊗ Z) := by
  simp only [actLeft, trivialAct]
  monoidal

/-- The trivial action on a second factor is trivial. -/
theorem actRight_trivial (Y : C) :
    actRight Y (trivialAct X Z) = trivialAct X (Y ⊗ Z) := by
  simp only [actRight, trivialAct]
  calc _ = 𝟙 _ ⊗≫ ((β_ X Y).hom ≫ Y ◁ ε[X]) ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
        monoidal

/-- With a trivial first factor only the second one is acted on. -/
theorem tensorAct_trivial_left (b : X ⊗ Z ⟶ Z) :
    tensorAct (trivialAct X Y) b = actRight Y b := by
  rw [tensorAct, actLeft_trivial, compAct_trivial_right]

/-- With a trivial second factor only the first one is acted on. -/
theorem tensorAct_trivial_right (a : X ⊗ Y ⟶ Y) :
    tensorAct a (trivialAct X Z) = actLeft a Z := by
  rw [tensorAct, actRight_trivial, compAct_trivial_left]

/-- The associator is linear. -/
theorem associator_linear {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {c : X ⊗ W ⟶ W} :
    IsLinear (tensorAct (tensorAct a b) c) (tensorAct a (tensorAct b c)) (α_ Y Z W).hom := by
  simp only [tensorAct, actLeft_compAct, actRight_compAct, compAct_assoc]
  refine (IsLinear.compose (IsLinear.compose ?_ ?_) ?_) <;>
    simp only [IsLinear, actLeft, actRight, BraidedCategory.braiding_tensor_right_hom]
  · monoidal
  · monoidal
  · monoidal

/-- The left unitor is linear. -/
theorem leftUnitor_linear {a : X ⊗ Y ⟶ Y} :
    IsLinear (tensorAct (trivialAct X (𝟙_ C)) a) a (λ_ Y).hom := by
  rw [tensorAct_trivial_left]
  simp only [IsLinear, actRight, braiding_tensorUnit_right]
  monoidal

/-- The right unitor is linear. -/
theorem rightUnitor_linear {a : X ⊗ Y ⟶ Y} :
    IsLinear (tensorAct a (trivialAct X (𝟙_ C))) a (ρ_ Y).hom := by
  rw [tensorAct_trivial_right]
  simp only [IsLinear, actLeft]
  monoidal

/-- Every map is linear for the trivial actions. -/
theorem trivialAct_linear (f : Y ⟶ Z) : IsLinear (trivialAct X Y) (trivialAct X Z) f := by
  simp only [IsLinear, trivialAct]
  rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

/-- A product of trivial actions is trivial. -/
theorem tensorAct_trivial : tensorAct (trivialAct X Y) (trivialAct X Z) = trivialAct X (Y ⊗ Z) := by
  rw [tensorAct_trivial_left, actRight_trivial]

/-- The action on a tensor product as a pair action. -/
theorem tensorAct_eq (a : X ⊗ Y ⟶ Y) (b : X ⊗ Z ⟶ Z) :
    tensorAct a b = Δ[X] ▷ (Y ⊗ Z) ≫ pairAct a b := by
  rw [tensorAct, compAct, pairAct_eq]

/-- The trivial action is a module. -/
theorem IsModule.trivial : IsModule (trivialAct X Y) := by
  refine ⟨?_, ?_⟩
  · simp only [trivialAct]
    rw [← comp_whiskerRight_assoc, BimonObj.one_counit]
    simp
  · simp only [trivialAct]
    rw [← comp_whiskerRight_assoc, Bimon.mul_counit]
    simp only [tensorHom_def']
    monoidal

/-- The algebra acts on itself. -/
theorem IsModule.mul : IsModule (μ[X]) :=
  ⟨MonObj.one_mul X, MonObj.mul_assoc X⟩

/-- The tensor product of two modules is a module. -/
theorem IsModule.tensor {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} (ha : IsModule a) (hb : IsModule b) :
    IsModule (tensorAct a b) := by
  refine ⟨?_, ?_⟩
  · rw [tensorAct_eq, ← comp_whiskerRight_assoc, BimonObj.one_comul, MonObj.tensorObj.one_def,
      comp_whiskerRight, Category.assoc, whisker_pairAct, ha.one_act, hb.one_act, pairAct,
      tensor_left_unitality]
  · simp only [tensorAct_eq]
    rw [← comp_whiskerRight_assoc, BimonObj.mul_comul]
    simp only [comp_whiskerRight, Category.assoc]
    rw [whisker_pairAct, ha.mul_act, hb.mul_act]
    simp only [pairAct, ← tensorHom_comp_tensorHom]
    rw [tensor_associativity_assoc, ← tensorμ_natural_right_assoc, tensorHom_def',
      comp_whiskerRight, Category.assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, associator_naturality_middle_assoc]
    simp only [whisker_exchange_assoc]

/-- A module structure passes along a linear split epimorphism. -/
theorem IsModule.of_splitEpi {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {f : Y ⟶ Z} (s : Z ⟶ Y)
    (hs : s ≫ f = 𝟙 Z) (hf : IsLinear a b f) (ha : IsModule a) : IsModule b := by
  simp only [IsLinear] at hf
  refine ⟨?_, ?_⟩
  · calc η[X] ▷ Z ≫ b = η[X] ▷ Z ≫ X ◁ (s ≫ f) ≫ b := by simp [hs]
      _ = 𝟙_ C ◁ s ≫ (η[X] ▷ Y ≫ a) ≫ f := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hf, ← whisker_exchange_assoc]
          simp
      _ = _ := by
          rw [ha.one_act, leftUnitor_naturality_assoc, hs, Category.comp_id]
  · calc μ[X] ▷ Z ≫ b = μ[X] ▷ Z ≫ X ◁ (s ≫ f) ≫ b := by simp [hs]
      _ = (X ⊗ X) ◁ s ≫ (μ[X] ▷ Y ≫ a) ≫ f := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hf, ← whisker_exchange_assoc]
          simp
      _ = (α_ X X Z).hom ≫ X ◁ X ◁ s ≫ X ◁ (a ≫ f) ≫ b := by
          rw [ha.mul_act]
          simp [hf]
      _ = _ := by
          rw [← hf]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, hs]
          simp

/-- Multiplication from the right through the antipode is an action. -/
theorem IsModule.right : IsModule (rightAct X) := by
  refine ⟨?_, ?_⟩
  · simp only [rightAct]
    rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left,
      ← MonoidalCategory.whiskerLeft_comp_assoc, HopfObj.one_antipode]
    simp
  · simp only [rightAct]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      HopfObj.mul_antipode, BraidedCategory.braiding_tensor_left_hom]
    symm
    calc _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ⊗≫
          (X ◁ (X ◁ 𝒮[X] ≫ μ[X]) ≫ (β_ X X).hom) ⊗≫ X ◁ 𝒮[X] ⊗≫ μ[X] := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫
          (X ◁ 𝒮[X]) ▷ X ⊗≫ (μ[X] ▷ X ≫ X ◁ 𝒮[X]) ⊗≫ μ[X] := by
          rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫
          X ◁ ((β_ X X).hom ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
          rw [← whisker_exchange, tensorHom_def]
          monoidal
      _ = _ := by
          rw [MonObj.mul_assoc, ← BraidedCategory.braiding_naturality]
          monoidal

/-- The product is linear from left multiplication on the first factor. -/
theorem mul_linear_left : IsLinear (actLeft μ[X] X) μ[X] μ[X] := by
  simp only [IsLinear, actLeft]
  rw [Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]

/-- The product is linear from right multiplication on the second factor. -/
theorem mul_linear_right : IsLinear (actRight X (rightAct X)) (rightAct X) μ[X] := by
  simp only [IsLinear, actRight, rightAct]
  calc _ = 𝟙 _ ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫
        (μ[X] ▷ X ≫ X ◁ 𝒮[X]) ⊗≫ μ[X] := by
        rw [BraidedCategory.braiding_naturality_right_assoc,
          BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫
        X ◁ (X ◁ 𝒮[X]) ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]
        monoidal

/-- The product is linear from multiplication on both sides to the adjoint action. -/
theorem mul_linear_adjoint : IsLinear (tensorAct μ[X] (rightAct X)) (adjointAct X) μ[X] :=
  mul_linear_right.compose mul_linear_left

/-- The adjoint action is a module. -/
theorem IsModule.adjoint : IsModule (adjointAct X) :=
  (IsModule.mul.tensor IsModule.right).of_splitEpi ((λ_ X).inv ≫ η[X] ▷ X) (by simp)
    mul_linear_adjoint

/-- Acting through the antipode on the right of a factor and on a module, and then by that factor,
is trivial. -/
theorem IsModule.rightAct_act {a : X ⊗ Y ⟶ Y} (ha : IsModule a) :
    tensorAct (rightAct X) a ≫ a = trivialAct X (X ⊗ Y) ≫ a := by
  rw [tensorAct]
  simp only [compAct, actLeft, actRight, trivialAct, Category.assoc, rightAct]
  have n := BraidedCategory.braiding_naturality_left Δ[X] X
  rw [BraidedCategory.braiding_tensor_left_hom] at n
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ▷ Y ⊗≫ X ◁ (β_ X X).hom ▷ Y ⊗≫
        ((X ⊗ X) ◁ a ≫ (β_ X X).hom ▷ Y) ⊗≫ (X ◁ 𝒮[X] ≫ μ[X]) ▷ Y ⊗≫ a := by monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ▷ Y ⊗≫ X ◁ (β_ X X).hom ▷ Y ⊗≫ (β_ X X).hom ▷ (X ⊗ Y) ⊗≫
        ((X ⊗ X) ◁ a ≫ (X ◁ 𝒮[X]) ▷ Y) ⊗≫ (μ[X] ▷ Y ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
          (β_ X X).hom ▷ X ≫ (α_ X X X).hom) ▷ Y ⊗≫
        X ◁ (𝒮[X] ▷ (X ⊗ Y) ≫ X ◁ a) ⊗≫ X ◁ a ⊗≫ a := by
        rw [whisker_exchange, ha.mul_act]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X X).hom ≫ X ◁ Δ[X]) ▷ Y ⊗≫
        X ◁ ((𝒮[X] ▷ X) ▷ Y ⊗≫ (X ◁ a ≫ a)) ⊗≫ a := by
        rw [← n]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X X).hom ≫ X ◁ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X])) ▷ Y ⊗≫ X ◁ a ⊗≫ a := by
        have e : X ◁ a ≫ a = (α_ X X Y).inv ≫ μ[X] ▷ Y ≫ a := by
          rw [ha.mul_act, Iso.inv_hom_id_assoc]
        rw [e]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X X).hom ≫ X ◁ ε[X]) ▷ Y ⊗≫ X ◁ (η[X] ▷ Y ≫ a) ⊗≫ a := by
        rw [HopfObj.antipode_left]
        monoidal
    _ = _ := by
        rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, ha.one_act]
        monoidal

/-- A module is acted on compatibly through the adjoint action on the algebra. -/
theorem IsModule.act_linear {a : X ⊗ Y ⟶ Y} (ha : IsModule a) :
    IsLinear (tensorAct (adjointAct X) a) a a := by
  have h := ha.rightAct_act
  rw [tensorAct] at h
  have hl : actLeft μ[X] Y ≫ a = X ◁ a ≫ a := by
    rw [actLeft, Category.assoc, ha.mul_act, Iso.inv_hom_id_assoc]
  rw [IsLinear, tensorAct, adjointAct, actLeft_compAct, compAct_assoc]
  set c := compAct (actRight X a) (actLeft (rightAct X) Y)
  symm
  calc _ = Δ[X] ▷ (X ⊗ Y) ≫ (α_ X X (X ⊗ Y)).hom ≫ X ◁ (c ≫ a) ≫ a := by
        simp only [compAct, Category.assoc, hl, MonoidalCategory.whiskerLeft_comp]
    _ = compAct (trivialAct X (X ⊗ Y)) (actLeft μ[X] Y) ≫ a := by
        simp only [h, compAct, Category.assoc, hl, MonoidalCategory.whiskerLeft_comp]
    _ = _ := by rw [compAct_trivial_left, hl]

/-- The product is linear for the adjoint action. -/
theorem mul_linear_adjoint_adjoint :
    IsLinear (tensorAct (adjointAct X) (adjointAct X)) (adjointAct X) μ[X] := by
  have e : tensorAct (adjointAct X) (adjointAct X) =
      compAct (actRight X (rightAct X)) (tensorAct (adjointAct X) μ[X]) := by
    rw [tensorAct, tensorAct, compAct_assoc, adjointAct, actRight_compAct]
  rw [e]
  exact mul_linear_right.compose IsModule.mul.act_linear

/-- The unit is invariant under the adjoint action. -/
theorem one_linear : IsLinear (trivialAct X (𝟙_ C)) (adjointAct X) η[X] := by
  simp only [IsLinear, adjointAct, compAct, rightAct, trivialAct]
  calc _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ Δ[X] ▷ X) ⊗≫ X ◁ ((β_ X X).hom ≫ X ◁ 𝒮[X] ≫ μ[X]) ⊗≫ μ[X] := by
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ 𝟙_ C ⊗≫ X ◁ ((X ◁ η[X] ≫ (β_ X X).hom) ≫ X ◁ 𝒮[X] ≫ μ[X]) ⊗≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ 𝒮[X]) ⊗≫ X ◁ (η[X] ▷ X ≫ μ[X]) ⊗≫ μ[X] := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        calc _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ X ◁ (η[X] ▷ X ≫ X ◁ 𝒮[X]) ⊗≫ X ◁ μ[X] ⊗≫ μ[X] := by monoidal
          _ = _ := by
              rw [← whisker_exchange]
              monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]) := by
        rw [MonObj.one_mul]
        monoidal
    _ = _ := by
        rw [HopfObj.antipode_right]
        monoidal

/-- The element `y` next to the unit of a free factor on the right. -/
def nextUnit (X Y : C) [HopfObj X] : Y ⟶ Y ⊗ X :=
  (ρ_ Y).inv ≫ Y ◁ η[X]

/-- The element `y` next to the unit of a free factor on the left. -/
def unitNext (X Y : C) [HopfObj X] : Y ⟶ X ⊗ Y :=
  (λ_ Y).inv ≫ η[X] ▷ Y

/-- Acting next to the unit of a free factor on the left is invertible. -/
theorem generate_left {a : X ⊗ Y ⟶ Y} (ha : IsModule a) :
    (Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (𝒮[X] ▷ Y ≫ a)) ≫
      X ◁ unitNext X Y ≫ tensorAct μ[X] a = 𝟙 _ := by
  have hn : X ◁ unitNext X Y ≫ tensorAct μ[X] a =
      Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ a := by
    simp only [unitNext, tensorAct, compAct, actRight, actLeft]
    calc _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ Δ[X] ▷ X) ▷ Y ⊗≫
          X ◁ ((β_ X X).hom ▷ Y) ⊗≫ (X ⊗ X) ◁ a ⊗≫ μ[X] ▷ Y := by monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (X ◁ η[X] ≫ (β_ X X).hom) ▷ Y ⊗≫
          ((X ⊗ X) ◁ a ≫ μ[X] ▷ Y) := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ (X ⊗ Y) ⊗≫ X ◁ a := by
          rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
            whisker_exchange]
          monoidal
      _ = _ := by
          rw [MonObj.mul_one]
          monoidal
  rw [hn]
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (𝒮[X] ▷ Y) ⊗≫ (X ◁ a ≫ Δ[X] ▷ Y) ⊗≫ X ◁ a := by monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ ((X ◁ 𝒮[X] ≫ Δ[X] ▷ X) ▷ Y) ⊗≫ X ◁ (X ◁ a ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ Y ⊗≫ X ◁ (X ◁ 𝒮[X]) ▷ Y ⊗≫
        X ◁ ((α_ X X Y).inv ≫ μ[X] ▷ Y ≫ a) := by
        rw [whisker_exchange, ha.mul_act, Iso.inv_hom_id_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X])) ▷ Y ⊗≫ X ◁ a := by
        rw [← ComonObj.comul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ▷ Y ⊗≫ X ◁ (η[X] ▷ Y ≫ a) := by
        rw [HopfObj.antipode_right]
        monoidal
    _ = _ := by
        rw [ComonObj.comul_counit, ha.one_act]
        monoidal

/-- Acting next to the unit of a free factor on the right is invertible, the antipode being so. -/
theorem generate_right (I : Integrals X) {a : X ⊗ Y ⟶ Y} (ha : IsModule a) :
    ((β_ X Y).inv ≫ Δ[X] ▷ Y ≫ ((β_ X X).inv ≫ X ◁ I.antiInv) ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ a) ≫
      X ◁ nextUnit X Y ≫ tensorAct a μ[X] = 𝟙 _ := by
  have hn : X ◁ nextUnit X Y ≫ tensorAct a μ[X] =
      Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv ≫ a ▷ X := by
    simp only [nextUnit, tensorAct, compAct, actRight, actLeft]
    calc _ = 𝟙 _ ⊗≫ (X ◁ (Y ◁ η[X]) ≫ Δ[X] ▷ (Y ⊗ X)) ⊗≫
          X ◁ ((β_ X Y).hom ▷ X) ⊗≫ X ◁ (Y ◁ μ[X]) ⊗≫ a ▷ X := by monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ ((X ⊗ Y) ◁ η[X] ≫ (β_ X Y).hom ▷ X) ⊗≫
          X ◁ Y ◁ μ[X] ⊗≫ a ▷ X := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (β_ X Y).hom ⊗≫
          X ◁ Y ◁ (X ◁ η[X] ≫ μ[X]) ⊗≫ a ▷ X := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [MonObj.mul_one]
          monoidal
  rw [hn]
  calc _ = (β_ X Y).inv ≫ (𝟙 _ ⊗≫ (Δ[X] ≫ (β_ X X).inv ≫ X ◁ I.antiInv) ▷ Y ⊗≫
        (X ◁ a ≫ Δ[X] ▷ Y) ⊗≫ X ◁ (β_ X Y).hom ⊗≫ a ▷ X) := by monoidal
    _ = (β_ X Y).inv ≫ (𝟙 _ ⊗≫ (Δ[X] ≫ (β_ X X).inv ≫ X ◁ I.antiInv) ▷ Y ⊗≫
        Δ[X] ▷ (X ⊗ Y) ⊗≫ X ◁ (X ◁ a ≫ (β_ X Y).hom) ⊗≫ a ▷ X) := by
        rw [whisker_exchange]
        monoidal
    _ = (β_ X Y).inv ≫ (𝟙 _ ⊗≫ (Δ[X] ≫ (β_ X X).inv ≫ (X ◁ I.antiInv ≫ Δ[X] ▷ X)) ▷ Y ⊗≫
        X ◁ (β_ X X).hom ▷ Y ⊗≫ (X ⊗ X) ◁ (β_ X Y).hom ⊗≫ (X ◁ a ≫ a) ▷ X) := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = (β_ X Y).inv ≫ (𝟙 _ ⊗≫ (Δ[X] ≫ (β_ X X).inv ≫ (Δ[X] ⊗ₘ I.antiInv)) ▷ Y ⊗≫
        X ◁ (β_ X X).hom ▷ Y ⊗≫ ((X ⊗ X) ◁ (β_ X Y).hom ≫ μ[X] ▷ (Y ⊗ X)) ⊗≫ a ▷ X) := by
        have e : X ◁ a ≫ a = (α_ X X Y).inv ≫ μ[X] ▷ Y ≫ a := by
          rw [ha.mul_act, Iso.inv_hom_id_assoc]
        rw [e, tensorHom_def, whisker_exchange Δ[X] I.antiInv]
        monoidal
    _ = (β_ X Y).inv ≫ (𝟙 _ ⊗≫ (Δ[X] ≫ (β_ X X).inv ≫ (Δ[X] ⊗ₘ I.antiInv) ≫ (α_ X X X).hom ≫
        X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ▷ Y ⊗≫ X ◁ (β_ X Y).hom ⊗≫ a ▷ X) := by
        rw [whisker_exchange]
        monoidal
    _ = (β_ X Y).inv ≫ (𝟙 _ ⊗≫ (η[X] ▷ (X ⊗ Y) ≫ X ◁ (β_ X Y).hom) ⊗≫ a ▷ X) := by
        rw [← I.unit_whiskerRight_eq]
        monoidal
    _ = (β_ X Y).inv ≫ (𝟙 _ ⊗≫ (β_ X Y).hom ⊗≫ (η[X] ▷ Y ≫ a) ▷ X) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ha.one_act]
        calc _ = (β_ X Y).inv ≫ (β_ X Y).hom := by monoidal
          _ = _ := by simp

omit [BraidedCategory C] [HopfObj X] in
/-- Linear maps agreeing on generators are equal. -/
theorem IsLinear.ext_generate {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {V : C} {i : V ⟶ Y}
    {s : Y ⟶ X ⊗ V} (hs : s ≫ X ◁ i ≫ a = 𝟙 Y) {f g : Y ⟶ Z} (hf : IsLinear a b f)
    (hg : IsLinear a b g) (h : i ≫ f = i ≫ g) : f = g := by
  simp only [IsLinear] at hf hg
  calc f = (s ≫ X ◁ i ≫ a) ≫ f := by rw [hs, Category.id_comp]
    _ = (s ≫ X ◁ i ≫ a) ≫ g := by
        simp only [Category.assoc, ← hf, ← hg, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
    _ = g := by rw [hs, Category.id_comp]

/-- A map linear on generators is linear. -/
theorem IsLinear.of_generate {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {V : C} {i : V ⟶ Y}
    {s : Y ⟶ X ⊗ V} (hs : s ≫ X ◁ i ≫ a = 𝟙 Y) (ha : IsModule a) (hb : IsModule b)
    {f : Y ⟶ Z} (h : X ◁ (i ≫ f) ≫ b = X ◁ i ≫ a ≫ f) : IsLinear a b f := by
  have ha' : X ◁ a ≫ a = (α_ X X Y).inv ≫ μ[X] ▷ Y ≫ a := by
    rw [ha.mul_act, Iso.inv_hom_id_assoc]
  have hb' : (α_ X X Z).inv ≫ μ[X] ▷ Z ≫ b = X ◁ b ≫ b := by
    rw [hb.mul_act, Iso.inv_hom_id_assoc]
  have e : X ◁ f ≫ b = X ◁ (s ≫ X ◁ i ≫ a) ≫ X ◁ f ≫ b := by simp [hs]
  rw [IsLinear, e]
  calc _ = X ◁ s ≫ X ◁ X ◁ (i ≫ f) ≫ X ◁ b ≫ b := by
        simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, h]
    _ = X ◁ s ≫ (α_ X X V).inv ≫ μ[X] ▷ V ≫ X ◁ i ≫ a ≫ f := by
        rw [← hb', associator_inv_naturality_right_assoc, whisker_exchange_assoc, h]
    _ = X ◁ (s ≫ X ◁ i) ≫ (X ◁ a ≫ a) ≫ f := by
        rw [ha', ← whisker_exchange_assoc]
        simp
    _ = _ := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hs]
        simp

/-- Linearity from a product of a free factor and a module is checked next to the unit. -/
theorem IsLinear.of_generate_left {a : X ⊗ Y ⟶ Y} (ha : IsModule a) {b : X ⊗ Z ⟶ Z}
    (hb : IsModule b) {f : X ⊗ Y ⟶ Z}
    (h : X ◁ (unitNext X Y ≫ f) ≫ b = X ◁ unitNext X Y ≫ tensorAct μ[X] a ≫ f) :
    IsLinear (tensorAct μ[X] a) b f :=
  IsLinear.of_generate (generate_left ha) (IsModule.mul.tensor ha) hb h

/-- Linearity from a product of a module and a free factor is checked next to the unit. -/
theorem IsLinear.of_generate_right (I : Integrals X) {a : X ⊗ Y ⟶ Y} (ha : IsModule a)
    {b : X ⊗ Z ⟶ Z} (hb : IsModule b) {f : Y ⊗ X ⟶ Z}
    (h : X ◁ (nextUnit X Y ≫ f) ≫ b = X ◁ nextUnit X Y ≫ tensorAct a μ[X] ≫ f) :
    IsLinear (tensorAct a μ[X]) b f :=
  IsLinear.of_generate (generate_right I ha) (ha.tensor IsModule.mul) hb h

end HandleCalculus.FreeBP
