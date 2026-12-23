/-
The swings of a string end at a splitting vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingVertex

/-!
# Swings at a splitting vertex

A braiding moves an end from one gap of the word of the legs to another, over or under the legs
between (`SplittingVertex.move`). A move past one leg carries the morphism of a state and a
junction on one side of the leg to those on the other side, with the exchange matrix of the leg;
a move past both legs does the same on the root, by naturality of the braiding.

## Main definitions

* `FusionTheory.Braiding.exchangeMatrix`: the exchange matrices of the two senses.
* `FusionTheory.SplittingVertex.move`: the moves between gaps.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The exchange matrices in which the left strand goes over (`o = true`) or under. -/
noncomputable def Braiding.exchangeMatrix (o : Bool) (a b c : M) :
    Matrix (T.V a b c) (T.V b a c) ℂ :=
  bif o then B.R a b c else B.clockwise a b c

/-- A crossing is the exchange by the matrices of its sense. -/
theorem Braiding.crossing_hom (o : Bool) (X Y : T.Obj) :
    letI := B.braidedCategory
    (crossing o X Y).hom = exchange (B.exchangeMatrix o) X Y := by
  cases o <;> rfl

/-- The inverse of a crossing is the exchange by the matrices of the other sense. -/
theorem Braiding.crossing_inv (o : Bool) (X Y : T.Obj) :
    letI := B.braidedCategory
    (crossing o X Y).inv = exchange (B.exchangeMatrix (!o)) Y X := by
  cases o <;> rfl

namespace SplittingVertex

/-- The move of an end from the gap `g` to the gap `g'`, over (`o = true`) or under. -/
noncomputable def move (o : Bool) (S : T.Obj) (a b : M) (g g' : ℕ) :
    posWord T S a b g ≅ posWord T S a b g' :=
  letI := B.braidedCategory
  (place o S [simpleObj T a, simpleObj T b] g).symm ≪≫ place o S [simpleObj T a, simpleObj T b] g'

/-- A move past the first letter, seen beside a rebracketing. -/
theorem move_fst (o : Bool) (S : T.Obj) (a b : M) :
    letI := B.braidedCategory
    ((α_ (simpleObj T a) S (simpleObj T b)).hom ≫
        simpleObj T a ◁ S ◁ (ρ_ (simpleObj T b)).inv) ≫ (move B o S a b 1 0).hom =
      (crossing o S (simpleObj T a)).inv ▷ simpleObj T b ≫
        (α_ S (simpleObj T a) (simpleObj T b)).hom ≫
          S ◁ simpleObj T a ◁ (ρ_ (simpleObj T b)).inv := by
  let _ := B.braidedCategory
  change ((α_ (simpleObj T a) S (simpleObj T b)).hom ≫
      simpleObj T a ◁ S ◁ (ρ_ (simpleObj T b)).inv) ≫
      ((simpleObj T a ◁ 𝟙 (S ⊗ (simpleObj T b ⊗ 𝟙_ T.Obj))) ≫
        ((α_ (simpleObj T a) S (simpleObj T b ⊗ 𝟙_ T.Obj)).inv ≫
          (crossing o S (simpleObj T a)).inv ▷ (simpleObj T b ⊗ 𝟙_ T.Obj)) ≫
        (α_ S (simpleObj T a) (simpleObj T b ⊗ 𝟙_ T.Obj)).hom) ≫
        𝟙 (S ⊗ (simpleObj T a ⊗ (simpleObj T b ⊗ 𝟙_ T.Obj))) = _
  monoidal

/-- A move past the second letter. -/
theorem move_snd (o : Bool) (S : T.Obj) (a b : M) :
    letI := B.braidedCategory
    simpleObj T a ◁ simpleObj T b ◁ (ρ_ S).inv ≫ (move B o S a b 2 1).hom =
      simpleObj T a ◁ (crossing o S (simpleObj T b)).inv ≫
        simpleObj T a ◁ S ◁ (ρ_ (simpleObj T b)).inv := by
  let _ := B.braidedCategory
  change simpleObj T a ◁ simpleObj T b ◁ (ρ_ S).inv ≫
      ((simpleObj T a ◁ (simpleObj T b ◁ 𝟙 (S ⊗ 𝟙_ T.Obj) ≫
          ((α_ (simpleObj T b) S (𝟙_ T.Obj)).inv ≫
            (crossing o S (simpleObj T b)).inv ▷ 𝟙_ T.Obj) ≫
          (α_ S (simpleObj T b) (𝟙_ T.Obj)).hom) ≫
        ((α_ (simpleObj T a) S (simpleObj T b ⊗ 𝟙_ T.Obj)).inv ≫
          (crossing o S (simpleObj T a)).inv ▷ (simpleObj T b ⊗ 𝟙_ T.Obj)) ≫
        (α_ S (simpleObj T a) (simpleObj T b ⊗ 𝟙_ T.Obj)).hom) ≫
      (((α_ S (simpleObj T a) (simpleObj T b ⊗ 𝟙_ T.Obj)).inv ≫
        (crossing o S (simpleObj T a)).hom ▷ (simpleObj T b ⊗ 𝟙_ T.Obj) ≫
          (α_ (simpleObj T a) S (simpleObj T b ⊗ 𝟙_ T.Obj)).hom) ≫
        simpleObj T a ◁ 𝟙 (S ⊗ (simpleObj T b ⊗ 𝟙_ T.Obj)))) = _
  simp only [whiskerLeft_id, Category.comp_id, Category.assoc, whiskerLeft_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]
  monoidal

/-- A move past both letters, seen beside a rebracketing. -/
theorem move_root (o : Bool) (S : T.Obj) (a b : M) :
    letI := B.braidedCategory
    S ◁ simpleObj T a ◁ (ρ_ (simpleObj T b)).inv ≫ (move B o S a b 0 2).hom =
      (crossing o S (simpleObj T a ⊗ simpleObj T b)).hom ≫
        (α_ (simpleObj T a) (simpleObj T b) S).hom ≫
          simpleObj T a ◁ simpleObj T b ◁ (ρ_ S).inv := by
  let _ := B.braidedCategory
  rw [crossing_tensor_right]
  change S ◁ simpleObj T a ◁ (ρ_ (simpleObj T b)).inv ≫
      𝟙 (S ⊗ (simpleObj T a ⊗ (simpleObj T b ⊗ 𝟙_ T.Obj))) ≫
      (((α_ S (simpleObj T a) (simpleObj T b ⊗ 𝟙_ T.Obj)).inv ≫
        (crossing o S (simpleObj T a)).hom ▷ (simpleObj T b ⊗ 𝟙_ T.Obj) ≫
          (α_ (simpleObj T a) S (simpleObj T b ⊗ 𝟙_ T.Obj)).hom) ≫
        simpleObj T a ◁ (((α_ S (simpleObj T b) (𝟙_ T.Obj)).inv ≫
          (crossing o S (simpleObj T b)).hom ▷ 𝟙_ T.Obj ≫
          (α_ (simpleObj T b) S (𝟙_ T.Obj)).hom) ≫
          simpleObj T b ◁ 𝟙 (S ⊗ 𝟙_ T.Obj))) = _
  monoidal

/-- A swing on the first leg, from its right to its left. -/
theorem vec_fst_right_move (o : Bool) {s u a b : M} (t : Tree T s (.fst, false) u a b) :
    vec t ≫ (move B o (simpleObj T s) a b 1 0).hom =
      ∑ j, B.exchangeMatrix (!o) a s t.1 t.2.1 j •
        vec (P := (.fst, true)) (b := b) (⟨t.1, j, t.2.2⟩ : Tree T s (.fst, true) u a b) := by
  let _ := B.braidedCategory
  obtain ⟨d, j, i⟩ := t
  refine (Category.assoc _ _ _).trans ((congrArg (splitting i ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (splitting j ▷ simpleObj T b ≫ ·) (move_fst B o (simpleObj T s) a b)))).trans ?_)
  rw [← comp_whiskerRight_assoc, B.crossing_inv]
  refine (congrArg (splitting i ≫ ·) (congrArg (· ≫ _) (congrArg (· ▷ simpleObj T b)
    (Braiding.splitting_comp_exchange _ j)))).trans ?_
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- A swing on the second leg, from its right to its left. -/
theorem vec_snd_right_move (o : Bool) {s u a b : M} (t : Tree T s (.snd, false) u a b) :
    vec t ≫ (move B o (simpleObj T s) a b 2 1).hom =
      ∑ j, B.exchangeMatrix (!o) b s t.1 t.2.1 j •
        vec (P := (.snd, true)) (a := a) (⟨t.1, j, t.2.2⟩ : Tree T s (.snd, true) u a b) := by
  let _ := B.braidedCategory
  obtain ⟨d, j, i⟩ := t
  refine (Category.assoc _ _ _).trans ((congrArg (splitting i ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (simpleObj T a ◁ splitting j ≫ ·) (move_snd B o (simpleObj T s) a b)))).trans ?_)
  rw [← whiskerLeft_comp_assoc, B.crossing_inv]
  refine (congrArg (splitting i ≫ ·) (congrArg (· ≫ _) (congrArg (simpleObj T a ◁ ·)
    (Braiding.splitting_comp_exchange _ j)))).trans ?_
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- A swing on the root, from its left to its right as drawn. -/
theorem vec_root_left_move (o : Bool) {s u a b : M} (t : Tree T s (.root, true) u a b) :
    vec t ≫ (move B o (simpleObj T s) a b 0 2).hom =
      ∑ j, B.exchangeMatrix o s t.1 u t.2.1 j •
        vec (P := (.root, false)) (a := a) (b := b)
          (⟨t.1, j, t.2.2⟩ : Tree T s (.root, false) u a b) := by
  let _ := B.braidedCategory
  obtain ⟨d, j, i⟩ := t
  refine (Category.assoc _ _ _).trans ((congrArg (splitting j ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (simpleObj T s ◁ splitting i ≫ ·) (move_root B o (simpleObj T s) a b)))).trans ?_)
  rw [reassoc_of% crossing_naturality_right, B.crossing_hom, ← Category.assoc (splitting j)]
  refine (congrArg (· ≫ _) (Braiding.splitting_comp_exchange _ j)).trans ?_
  simp only [Preadditive.sum_comp, Linear.smul_comp]
  rfl

end SplittingVertex

end FusionTheory
