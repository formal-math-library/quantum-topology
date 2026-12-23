/-
Tangles between the powers of a power tower, closed on the last strands.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleSpan
import Canon.Lemmas.KazhdanWenzl.BCD.TowerGenerated
import Canon.Lemmas.BMW.MarkovModel.Quotient
import Canon.Lemmas.KazhdanWenzl.ShiftJuxt
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Caps and cups on the last strands

A morphism between the tensor powers of a self-dual object becomes square when caps and cups are
put on its last strands. For a power tower whose tangle diagrams span the morphisms this square
morphism is in the image of the algebra of Birman, Wenzl and Murakami, and the conditional
expectations remove the caps and cups again.

* `TubaWenzl.lastCap`, `TubaWenzl.lastCup`: the cap and the cup on the last two strands.
* `TubaWenzl.Tower.IsPowerTower.genHom_surjective_of_span`: if tangles span, the tower is reached
  by its generators.
* `TubaWenzl.Tower.IsPowerTower.finite_hom_of_span`: and the morphisms between powers are finite
  dimensional.
* `TubaWenzl.Tower.IsPowerTower.exists_comp_eq_mul_e_mul`: a composite through fewer strands is in
  the ideal of the cup over a cap on the last two strands.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl

namespace TubaWenzl

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

section Basic

variable (p : ExactPairing X X)

/-- The cap on the last two strands. -/
def lastCap (n : ℕ) : lpow X (n + 2) ⟶ lpow X n :=
  (α_ (lpow X n) X X).hom ≫ lpow X n ◁ p.evaluation' ≫ (ρ_ (lpow X n)).hom

/-- The cup on the last two strands. -/
def lastCup (n : ℕ) : lpow X n ⟶ lpow X (n + 2) :=
  (ρ_ (lpow X n)).inv ≫ lpow X n ◁ p.coevaluation' ≫ (α_ (lpow X n) X X).inv

/-- Caps on the last strands, from `L` strands down to `n`. -/
inductive IsCaps : ∀ L n : ℕ, (lpow X L ⟶ lpow X n) → Prop
  | refl (n : ℕ) : IsCaps n n (𝟙 _)
  | step {L n : ℕ} {c : lpow X L ⟶ lpow X n} :
      IsCaps L n c → IsCaps (L + 2) n (lastCap p L ≫ c)

/-- Cups on the last strands, from `n` strands up to `L`. -/
inductive IsCups : ∀ L n : ℕ, (lpow X n ⟶ lpow X L) → Prop
  | refl (n : ℕ) : IsCups n n (𝟙 _)
  | step {L n : ℕ} {c : lpow X n ⟶ lpow X L} :
      IsCups L n c → IsCups (L + 2) n (c ≫ lastCup p L)

/-- The cap on the last two strands and a morphism of the strands before them. -/
theorem lastCap_comp {n m : ℕ} (x : lpow X n ⟶ lpow X m) :
    lastCap p n ≫ x = x ▷ X ▷ X ≫ lastCap p m := by
  simp only [lastCap, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The cup on the last two strands and a morphism of the strands before them. -/
theorem comp_lastCup {n m : ℕ} (x : lpow X n ⟶ lpow X m) :
    x ≫ lastCup p m = lastCup p n ≫ x ▷ X ▷ X := by
  simp only [lastCup, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- The zigzag of a cup on the last strands with a cap one strand further to the left. -/
theorem lastCup_lastCap_whiskerRight (n : ℕ) :
    lastCup p (n + 1) ≫ lastCap p n ▷ X = 𝟙 (lpow X (n + 1)) := by
  calc lastCup p (n + 1) ≫ lastCap p n ▷ X
      = 𝟙 _ ⊗≫ lpow X n ◁ (X ◁ p.coevaluation' ≫ (α_ X X X).inv ≫ p.evaluation' ▷ X) ⊗≫ 𝟙 _ := by
        simp only [lastCup, lastCap, lpow_succ]
        monoidal
    _ = 𝟙 (lpow X (n + 1)) := by
        rw [p.coevaluation_evaluation']
        show _ = 𝟙 (lpow X n ⊗ X)
        monoidal

/-- The zigzag of a cap on the last strands with a cup one strand further to the left. -/
theorem lastCup_whiskerRight_lastCap (n : ℕ) :
    lastCup p n ▷ X ≫ lastCap p (n + 1) = 𝟙 (lpow X (n + 1)) := by
  calc lastCup p n ▷ X ≫ lastCap p (n + 1)
      = 𝟙 _ ⊗≫ lpow X n ◁ (p.coevaluation' ▷ X ≫ (α_ X X X).hom ≫ X ◁ p.evaluation') ⊗≫ 𝟙 _ := by
        simp only [lastCup, lastCap, lpow_succ]
        monoidal
    _ = 𝟙 (lpow X (n + 1)) := by
        rw [p.evaluation_coevaluation']
        show _ = 𝟙 (lpow X n ⊗ X)
        monoidal

/-- The cap on the last two strands with one more strand on the left. -/
theorem shiftL_lastCap (n : ℕ) : shiftL (lastCap p n) = lastCap p (n + 1) := by
  calc shiftL (lastCap p n)
      = ((whiskerRightIso (lpowSuccIso X n) X ≪≫ α_ X (lpow X n) X).hom ▷ X ≫
          (α_ X (lpow X n ⊗ X) X).hom) ≫ X ◁ lastCap p n ≫ (lpowSuccIso X n).inv := by
        rw [shiftL_eq]
        rfl
    _ = (lpowSuccIso X n).hom ▷ X ▷ X ≫
          ((α_ (X ⊗ lpow X n) X X).hom ≫ (X ⊗ lpow X n) ◁ p.evaluation' ≫
            (ρ_ (X ⊗ lpow X n)).hom) ≫ (lpowSuccIso X n).inv := by
        simp only [lastCap, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight]
        monoidal
    _ = lastCap p (n + 1) := by
        simp only [Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
        rfl

/-- The cup on the last two strands with one more strand on the left. -/
theorem shiftL_lastCup (n : ℕ) : shiftL (lastCup p n) = lastCup p (n + 1) := by
  calc shiftL (lastCup p n)
      = (lpowSuccIso X n).hom ≫ X ◁ lastCup p n ≫ ((α_ X (lpow X n ⊗ X) X).inv ≫
          (whiskerRightIso (lpowSuccIso X n) X ≪≫ α_ X (lpow X n) X).inv ▷ X) := by
        rw [shiftL_eq]
        rfl
    _ = (lpowSuccIso X n).hom ≫ ((ρ_ (X ⊗ lpow X n)).inv ≫
          (X ⊗ lpow X n) ◁ p.coevaluation' ≫ (α_ (X ⊗ lpow X n) X X).inv) ≫
          (lpowSuccIso X n).inv ▷ X ▷ X := by
        simp only [lastCup, Iso.trans_inv, whiskerRightIso_inv, comp_whiskerRight]
        monoidal
    _ = lastCup p (n + 1) := by
        simp only [Category.assoc]
        rw [← associator_inv_naturality_left, whisker_exchange_assoc,
          rightUnitor_inv_naturality_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
          id_whiskerRight, Category.id_comp]
        rfl

variable {p}

theorem IsCaps.le {L n : ℕ} {c : lpow X L ⟶ lpow X n} (h : IsCaps p L n c) :
    n ≤ L ∧ n % 2 = L % 2 := by
  induction h with
  | refl n => exact ⟨le_rfl, rfl⟩
  | step _ ih => omega

theorem IsCaps.eq {L n : ℕ} {c c' : lpow X L ⟶ lpow X n} (h : IsCaps p L n c)
    (h' : IsCaps p L n c') : c = c' := by
  induction h with
  | refl n =>
    cases h' with
    | refl _ => rfl
    | step h' => have := h'.le; omega
  | @step L n c hc ih =>
    cases h' with
    | refl _ => have := hc.le; omega
    | step h' => rw [ih h']

theorem IsCups.le {L n : ℕ} {c : lpow X n ⟶ lpow X L} (h : IsCups p L n c) :
    n ≤ L ∧ n % 2 = L % 2 := by
  induction h with
  | refl n => exact ⟨le_rfl, rfl⟩
  | step _ ih => omega

theorem IsCups.eq {L n : ℕ} {c c' : lpow X n ⟶ lpow X L} (h : IsCups p L n c)
    (h' : IsCups p L n c') : c = c' := by
  induction h with
  | refl n =>
    cases h' with
    | refl _ => rfl
    | step h' => have := h'.le; omega
  | @step L n c hc ih =>
    cases h' with
    | refl _ => have := hc.le; omega
    | step h' => rw [ih h']

/-- From a larger number of strands of the same parity there are caps and cups. -/
theorem exists_isCaps {n : ℕ} : ∀ j, ∃ c c', IsCaps p (n + 2 * j) n c ∧ IsCups p (n + 2 * j) n c'
  | 0 => ⟨𝟙 _, 𝟙 _, .refl n, .refl n⟩
  | j + 1 => by
    obtain ⟨c, c', h, h'⟩ := exists_isCaps (n := n) j
    exact ⟨_, _, h.step, h'.step⟩

/-- Caps with one more strand on the left. -/
theorem IsCaps.shift {L n : ℕ} {c : lpow X L ⟶ lpow X n} (h : IsCaps p L n c) :
    IsCaps p (L + 1) (n + 1) (shiftL c) := by
  induction h with
  | refl n => rw [shiftL_id]; exact .refl _
  | @step L n c _ ih => rw [shiftL_comp, shiftL_lastCap]; exact ih.step

/-- Cups with one more strand on the left. -/
theorem IsCups.shift {L n : ℕ} {c : lpow X n ⟶ lpow X L} (h : IsCups p L n c) :
    IsCups p (L + 1) (n + 1) (shiftL c) := by
  induction h with
  | refl n => rw [shiftL_id]; exact .refl _
  | @step L n c _ ih => rw [shiftL_comp, shiftL_lastCup]; exact ih.step

/-- The cup on the first two strands. -/
def firstCup (p : ExactPairing X X) : ∀ n, lpow X n ⟶ lpow X (n + 2)
  | 0 => lastCup p 0
  | n + 1 => firstCup p n ▷ X

/-- The cap on the first two strands. -/
def firstCap (p : ExactPairing X X) : ∀ n, lpow X (n + 2) ⟶ lpow X n
  | 0 => lastCap p 0
  | n + 1 => firstCap p n ▷ X

theorem whiskerRight_conj_cup {L₀ L₁ L₂ : C} (s : L₂ ≅ X ⊗ L₁) (t : L₁ ≅ X ⊗ L₀)
    (η : 𝟙_ C ⟶ X ⊗ X) :
    ((((λ_ L₀).inv ≫ η ▷ L₀ ≫ (α_ X X L₀).hom) ≫ X ◁ t.inv) ≫ s.inv) ▷ X =
      (((λ_ (L₀ ⊗ X)).inv ≫ η ▷ (L₀ ⊗ X) ≫ (α_ X X (L₀ ⊗ X)).hom) ≫
        X ◁ (whiskerRightIso t X ≪≫ α_ X L₀ X).inv) ≫ (whiskerRightIso s X ≪≫ α_ X L₁ X).inv := by
  simp only [Iso.trans_inv, whiskerRightIso_inv, comp_whiskerRight, Category.assoc]
  monoidal

theorem whiskerRight_conj_cap {L₀ L₁ L₂ : C} (s : L₂ ≅ X ⊗ L₁) (t : L₁ ≅ X ⊗ L₀)
    (ε : X ⊗ X ⟶ 𝟙_ C) :
    (s.hom ≫ X ◁ t.hom ≫ (α_ X X L₀).inv ≫ ε ▷ L₀ ≫ (λ_ L₀).hom) ▷ X =
      (whiskerRightIso s X ≪≫ α_ X L₁ X).hom ≫ X ◁ (whiskerRightIso t X ≪≫ α_ X L₀ X).hom ≫
        (α_ X X (L₀ ⊗ X)).inv ≫ ε ▷ (L₀ ⊗ X) ≫ (λ_ (L₀ ⊗ X)).hom := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  monoidal

theorem conj_cup {L₀ L₁ L₂ B : C} (s : L₂ ≅ X ⊗ L₁) (t : L₁ ≅ X ⊗ L₀) (φ : L₀ ≅ B)
    (η : 𝟙_ C ⟶ X ⊗ X) :
    φ.inv ≫ ((((λ_ L₀).inv ≫ η ▷ L₀ ≫ (α_ X X L₀).hom) ≫ X ◁ t.inv) ≫ s.inv) ≫
        (s ≪≫ whiskerLeftIso X (t ≪≫ whiskerLeftIso X φ)).hom =
      (λ_ B).inv ≫ η ▷ B ≫ (α_ X X B).hom := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc,
    ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

theorem conj_cap {L₀ L₁ L₂ B : C} (s : L₂ ≅ X ⊗ L₁) (t : L₁ ≅ X ⊗ L₀) (φ : L₀ ≅ B)
    (ε : X ⊗ X ⟶ 𝟙_ C) :
    (s ≪≫ whiskerLeftIso X (t ≪≫ whiskerLeftIso X φ)).inv ≫
        (s.hom ≫ X ◁ t.hom ≫ (α_ X X L₀).inv ≫ ε ▷ L₀ ≫ (λ_ L₀).hom) ≫ φ.hom =
      (α_ X X B).inv ≫ ε ▷ B ≫ (λ_ B).hom := by
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]
  simp

/-- The cup on the first two strands through the isomorphisms that split off two strands. -/
theorem firstCup_eq (p : ExactPairing X X) : ∀ n, firstCup p n =
    (((λ_ (lpow X n)).inv ≫ p.coevaluation' ▷ lpow X n ≫ (α_ X X (lpow X n)).hom) ≫
      X ◁ (lpowSuccIso X n).inv) ≫ (lpowSuccIso X (n + 1)).inv
  | 0 => by
    show (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ p.coevaluation' ≫ (α_ (𝟙_ C) X X).inv =
      (((λ_ (𝟙_ C)).inv ≫ p.coevaluation' ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom) ≫
        X ◁ (λ_ X ≪≫ (ρ_ X).symm).inv) ≫
        (whiskerRightIso (λ_ X ≪≫ (ρ_ X).symm) X ≪≫ α_ X (𝟙_ C) X).inv
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
    monoidal
  | n + 1 => by
    show firstCup p n ▷ X = _
    rw [firstCup_eq p n]
    exact whiskerRight_conj_cup (lpowSuccIso X (n + 1)) (lpowSuccIso X n) p.coevaluation'

/-- The cap on the first two strands through the isomorphisms that split off two strands. -/
theorem firstCap_eq (p : ExactPairing X X) : ∀ n, firstCap p n =
    (lpowSuccIso X (n + 1)).hom ≫ X ◁ (lpowSuccIso X n).hom ≫ (α_ X X (lpow X n)).inv ≫
      p.evaluation' ▷ lpow X n ≫ (λ_ (lpow X n)).hom
  | 0 => by
    show (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ p.evaluation' ≫ (ρ_ (𝟙_ C)).hom =
      (whiskerRightIso (λ_ X ≪≫ (ρ_ X).symm) X ≪≫ α_ X (𝟙_ C) X).hom ≫
        X ◁ (λ_ X ≪≫ (ρ_ X).symm).hom ≫ (α_ X X (𝟙_ C)).inv ≫ p.evaluation' ▷ 𝟙_ C ≫
          (λ_ (𝟙_ C)).hom
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    monoidal
  | n + 1 => by
    show firstCap p n ▷ X = _
    rw [firstCap_eq p n]
    exact whiskerRight_conj_cap (lpowSuccIso X (n + 1)) (lpowSuccIso X n) p.evaluation'

/-- The cup on the first two strands is the cup of the tangle diagrams. -/
theorem toTensorPow_firstCup (p : ExactPairing X X) (n : ℕ) :
    toTensorPow (firstCup p n) = (λ_ (BraidRep.tensorPow X n)).inv ≫
      p.coevaluation' ▷ BraidRep.tensorPow X n ≫ (α_ X X (BraidRep.tensorPow X n)).hom := by
  rw [toTensorPow, firstCup_eq]
  exact conj_cup (lpowSuccIso X (n + 1)) (lpowSuccIso X n) (lpowTensorPowIso X n) _

/-- The cap on the first two strands is the cap of the tangle diagrams. -/
theorem toTensorPow_firstCap (p : ExactPairing X X) (n : ℕ) :
    toTensorPow (firstCap p n) = (α_ X X (BraidRep.tensorPow X n)).inv ≫
      p.evaluation' ▷ BraidRep.tensorPow X n ≫ (λ_ (BraidRep.tensorPow X n)).hom := by
  rw [toTensorPow, firstCap_eq]
  exact conj_cap (lpowSuccIso X (n + 1)) (lpowSuccIso X n) (lpowTensorPowIso X n) _

end Basic

namespace Tower.IsPowerTower

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {P : Param k}
  {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- The image of the algebra of Birman, Wenzl and Murakami contains the products of two of its
elements, in the order of composition. -/
theorem comp_mem_range {n : ℕ} {x y : End (lpow X n)} (hx : x ∈ (T.genHom n).range)
    (hy : y ∈ (T.genHom n).range) : x ≫ y ∈ (T.genHom n).range :=
  mul_mem hy hx

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- The image contains the multiples of its elements. -/
theorem smul_mem_range {n : ℕ} (c : k) {x : End (lpow X n)} (hx : x ∈ (T.genHom n).range) :
    c • x ∈ (T.genHom n).range :=
  Subalgebra.smul_mem _ hx c

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The image is stable under the tensoring with `X`. -/
theorem whiskerRight_mem_range (hT : T.IsPowerTower p γ) {n : ℕ} {x : End (lpow X n)}
    (hx : x ∈ (T.genHom n).range) :
    (x ▷ X : End (lpow X (n + 1))) ∈ (T.genHom (n + 1)).range := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨BWMAlgebra.ι y, (T.genHom_incl n y).trans (hT.incl_eq n _)⟩

/-- The image is stable under adding a strand on the left. -/
theorem shiftL_mem_range (hT : T.IsPowerTower p γ) {n : ℕ} {x : End (lpow X n)}
    (hx : x ∈ (T.genHom n).range) : shiftL x ∈ (T.genHom (n + 1)).range := by
  obtain ⟨y, rfl⟩ := hx
  show shiftLAlgHom k X n (T.genHom n y) ∈ (T.genHom (n + 1)).range
  have hg : ∀ i : Fin (n - 1),
      shiftLAlgHom k X n (T.gAt n i) = T.gAt (n + 1) (i + 1) ∧
      shiftLAlgHom k X n (T.eAt n i) = T.eAt (n + 1) (i + 1) := fun i => by
    have hi : (i : ℕ) + 2 ≤ n := by omega
    rw [hT.gAt_eq hi, hT.eAt_eq hi, hT.gAt_eq (by omega), hT.eAt_eq (by omega), map_smul,
      map_smul, shiftLAlgHom_apply, shiftLAlgHom_apply, shiftL_ePlace _ hi, shiftL_ePlace _ hi]
    exact ⟨rfl, rfl⟩
  induction y using BWMAlgebra.induction with
  | halg c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | hg i =>
    rw [T.genHom_g, (hg i).1]
    exact ⟨_, T.genHom_g (n + 1) ⟨i + 1, by omega⟩⟩
  | hginv i =>
    rw [BWMAlgebra.g_inv_eq]
    simp only [map_sub, map_smul, map_one, T.genHom_g, T.genHom_e, (hg i).1, (hg i).2]
    refine sub_mem ⟨_, T.genHom_g (n + 1) ⟨i + 1, by omega⟩⟩
      (Subalgebra.smul_mem _ (sub_mem ?_ (one_mem _)) _)
    exact ⟨_, T.genHom_e (n + 1) ⟨i + 1, by omega⟩⟩
  | he i =>
    rw [T.genHom_e, (hg i).2]
    exact ⟨_, T.genHom_e (n + 1) ⟨i + 1, by omega⟩⟩
  | hadd x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | hmul x y hx hy =>
    rw [map_mul, map_mul]
    exact mul_mem hx hy

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- The conditional expectation keeps the images. -/
theorem cond_mem_range {n : ℕ} {x : End (lpow X (n + 1))}
    (hx : x ∈ (T.genHom (n + 1)).range) : T.cond n x ∈ (T.genHom n).range := by
  obtain ⟨y, rfl⟩ := hx
  show T.cond n (T.genHom (n + 1) y) ∈ _
  rcases n with _ | n
  · obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl y
    rw [AlgHom.commutes, ← (T.incl 0).commutes, T.cond_incl]
    exact Subalgebra.smul_mem _ (Subalgebra.algebraMap_mem _ c) _
  induction y using BWMAlgebra.induction_last with
  | hone u v =>
    rw [← map_mul, T.genHom_incl, T.cond_incl, map_mul]
    exact Subalgebra.smul_mem _ (mul_mem (AlgHom.mem_range_self _ u) (AlgHom.mem_range_self _ v)) _
  | hg u v =>
    rw [map_mul (T.genHom (n + 2)), map_mul (T.genHom (n + 2)), T.genHom_incl, T.genHom_incl,
      T.genHom_gLast, mul_assoc, T.cond_mul_left,
      T.cond_mul_right, T.cond_g, smul_one_mul, mul_smul_comm]
    exact Subalgebra.smul_mem _ (mul_mem (AlgHom.mem_range_self _ u) (AlgHom.mem_range_self _ v)) _
  | he u v =>
    rw [map_mul (T.genHom (n + 2)), map_mul (T.genHom (n + 2)), T.genHom_incl, T.genHom_incl,
      T.genHom_eLast, mul_assoc, T.cond_mul_left,
      T.cond_mul_right, T.cond_e, one_mul]
    exact mul_mem (AlgHom.mem_range_self _ u) (AlgHom.mem_range_self _ v)
  | hadd x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | hsmul c x hx =>
    rw [map_smul, map_smul]
    exact Subalgebra.smul_mem _ hx c

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The last cup over a cap of a power tower. -/
theorem e_eq_lastCap_comp_lastCup (hT : T.IsPowerTower p γ) (L : ℕ) :
    T.e L = γ ^ 2 • (lastCap p L ≫ lastCup p L) := by
  rw [hT.e_eq]
  simp [lastTwo, lastCap, lastCup]

/-- A cup closed by a cap is the loop value. -/
theorem lastCup_lastCap (hT : T.IsPowerTower p γ) (L : ℕ) :
    lastCup p L ≫ lastCap p L = (P.d / γ ^ 2) • 𝟙 (lpow X L) := by
  simp only [lastCup, lastCap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, hT.loop, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The last cup over a cap is in the image. -/
theorem lastCap_comp_lastCup_mem (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) (L : ℕ) :
    (lastCap p L ≫ lastCup p L : End (lpow X (L + 2))) ∈ (T.genHom (L + 2)).range := by
  have h : (lastCap p L ≫ lastCup p L : End (lpow X (L + 2))) = (γ ^ 2)⁻¹ • T.e L := by
    rw [hT.e_eq_lastCap_comp_lastCup, inv_smul_smul₀ (pow_ne_zero 2 hγ)]
  rw [h]
  exact smul_mem_range _ ⟨_, T.genHom_eLast L⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A square morphism is in the image if it is so between a cap and a cup. -/
theorem mem_range_iff_lastCap_comp (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {L : ℕ}
    (x : End (lpow X L)) :
    (lastCap p L ≫ x ≫ lastCup p L : End (lpow X (L + 2))) ∈ (T.genHom (L + 2)).range ↔
      x ∈ (T.genHom L).range := by
  rw [← Category.assoc, lastCap_comp, Category.assoc]
  refine ⟨fun h => ?_, fun h => comp_mem_range
    (hT.whiskerRight_mem_range (hT.whiskerRight_mem_range h))
    (hT.lastCap_comp_lastCup_mem hγ L)⟩
  have e : (x ▷ X ▷ X ≫ lastCap p L ≫ lastCup p L : End (lpow X (L + 2))) =
      (γ ^ 2)⁻¹ • (T.e L * T.incl (L + 1) (T.incl L x)) := by
    rw [hT.e_eq_lastCap_comp_lastCup, smul_mul_assoc, inv_smul_smul₀ (pow_ne_zero 2 hγ),
      hT.incl_eq, hT.incl_eq]
    rfl
  have := cond_mem_range (cond_mem_range h)
  rw [e, map_smul, map_smul, T.cond_mul_right, T.cond_e, one_mul, T.cond_incl, smul_smul] at this
  have h' := Subalgebra.smul_mem _ this ((γ ^ 2)⁻¹ * P.d)⁻¹
  rwa [inv_smul_smul₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hγ)) P.d_ne)] at h'

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- With caps and cups on the last strands a morphism lands in the image, whatever their
number. -/
theorem comp_mem_range_iff (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {n m L L' : ℕ}
    {c : lpow X L ⟶ lpow X n} {c' : lpow X m ⟶ lpow X L} (hc : IsCaps p L n c)
    (hc' : IsCups p L m c') {d : lpow X L' ⟶ lpow X n} {d' : lpow X m ⟶ lpow X L'}
    (hd : IsCaps p L' n d) (hd' : IsCups p L' m d') (hle : L ≤ L') (h : lpow X n ⟶ lpow X m) :
    (c ≫ h ≫ c' : End (lpow X L)) ∈ (T.genHom L).range ↔
      (d ≫ h ≫ d' : End (lpow X L')) ∈ (T.genHom L').range := by
  induction hd with
  | refl n =>
    obtain rfl : L = n := le_antisymm hle hc.le.1
    rw [hc.eq (.refl L), hc'.eq hd']
  | @step L' n e he ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hc.eq he.step, hc'.eq hd']
    · have hle' : L ≤ L' := by
        have := hc.le
        have := he.le
        omega
      cases hd' with
      | refl _ => have := hc'.le; omega
      | @step _ _ e' he' =>
        rw [ih hc he' hle' h, ← hT.mem_range_iff_lastCap_comp hγ]
        simp only [Category.assoc]

/-- Cups followed by caps are a multiple of the identity. -/
theorem cups_comp_caps (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {L n : ℕ}
    {c : lpow X L ⟶ lpow X n} {c' : lpow X n ⟶ lpow X L} (hc : IsCaps p L n c)
    (hc' : IsCups p L n c') : ∃ s : k, s ≠ 0 ∧ c' ≫ c = s • 𝟙 (lpow X n) := by
  induction hc with
  | refl n => exact ⟨1, one_ne_zero, by rw [hc'.eq (.refl _), Category.comp_id, one_smul]⟩
  | @step L n c hc ih =>
    cases hc' with
    | refl _ => have := hc.le; omega
    | @step _ _ c' hc' =>
      obtain ⟨s, hs, e⟩ := ih hc'
      refine ⟨P.d / γ ^ 2 * s, mul_ne_zero (div_ne_zero P.d_ne (pow_ne_zero 2 hγ)) hs, ?_⟩
      rw [Category.assoc, ← Category.assoc (lastCup p L), hT.lastCup_lastCap, Linear.smul_comp,
        Category.id_comp, Linear.comp_smul, e, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Caps on the last strands and caps one strand further to the left differ by an element of
the image. -/
theorem exists_caps_whiskerRight (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {L n : ℕ}
    {c : lpow X L ⟶ lpow X n} (hc : IsCaps p L n c) : ∃ d, IsCaps p (L + 1) (n + 1) d ∧
      ∃ x ∈ (T.genHom (L + 1)).range, d = x ≫ c ▷ X := by
  induction hc with
  | refl n => exact ⟨_, .refl _, 1, one_mem _, by simp [lpow_succ, End.one_def]⟩
  | @step L n c hc ih =>
    obtain ⟨d, hd, x, hx, rfl⟩ := ih
    refine ⟨_, hd.step, x ▷ X ▷ X ≫ lastCap p (L + 1) ≫ lastCup p (L + 1), comp_mem_range
      (hT.whiskerRight_mem_range (hT.whiskerRight_mem_range hx))
      (hT.lastCap_comp_lastCup_mem hγ _), ?_⟩
    simp only [comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (lastCup p (L + 1)), lastCup_lastCap_whiskerRight, Category.id_comp,
      ← Category.assoc, lastCap_comp, Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Cups on the last strands and cups one strand further to the left differ by an element of
the image. -/
theorem exists_cups_whiskerRight (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {L n : ℕ}
    {c : lpow X n ⟶ lpow X L} (hc : IsCups p L n c) : ∃ d, IsCups p (L + 1) (n + 1) d ∧
      ∃ x ∈ (T.genHom (L + 1)).range, d = c ▷ X ≫ x := by
  induction hc with
  | refl n => exact ⟨_, .refl _, 1, one_mem _, by simp [lpow_succ, End.one_def]⟩
  | @step L n c hc ih =>
    obtain ⟨d, hd, x, hx, rfl⟩ := ih
    refine ⟨_, hd.step, (lastCap p (L + 1) ≫ lastCup p (L + 1)) ≫ x ▷ X ▷ X, comp_mem_range
      (hT.lastCap_comp_lastCup_mem hγ _)
      (hT.whiskerRight_mem_range (hT.whiskerRight_mem_range hx)), ?_⟩
    simp only [comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (lastCup p L ▷ X), lastCup_whiskerRight_lastCap, Category.id_comp,
      comp_lastCup]

/-- A morphism between powers that is in the image once caps and cups are put on it. -/
def IsPadded (T : Tower P fun n => End (lpow X n)) (p : ExactPairing X X) {n m : ℕ}
    (h : lpow X n ⟶ lpow X m) : Prop :=
  ∃ L c c', IsCaps p L n c ∧ IsCups p L m c' ∧
    (c ≫ h ≫ c' : End (lpow X L)) ∈ (T.genHom L).range

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- A square morphism in the image is padded. -/
theorem isPadded_of_mem_range {n : ℕ} {x : End (lpow X n)} (hx : x ∈ (T.genHom n).range) :
    IsPadded T p (n := n) (m := n) x :=
  ⟨n, _, _, .refl n, .refl n, by simpa using hx⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A padded square morphism is in the image. -/
theorem mem_range_of_isPadded (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {n : ℕ}
    {x : End (lpow X n)} (hx : IsPadded T p (n := n) (m := n) x) :
    x ∈ (T.genHom n).range := by
  obtain ⟨L, c, c', hc, hc', h⟩ := hx
  simpa using (hT.comp_mem_range_iff hγ (.refl n) (.refl n) hc hc' hc.le.1 x).2 h

/-- Composites of padded morphisms are padded. -/
theorem isPadded_comp (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {n m l : ℕ}
    {h : lpow X n ⟶ lpow X m} {h' : lpow X m ⟶ lpow X l} (hh : IsPadded T p h)
    (hh' : IsPadded T p h') : IsPadded T p (h ≫ h') := by
  obtain ⟨L, c₁, c₂, h₁, h₂, hx⟩ := hh
  obtain ⟨L', c₃, c₄, h₃, h₄, hy⟩ := hh'
  have := h₁.le; have := h₂.le; have := h₃.le; have := h₄.le
  obtain ⟨a, a', ha, ha'⟩ := exists_isCaps (p := p) (n := m) ((max L L' - m) / 2)
  obtain ⟨b, -, hb, -⟩ := exists_isCaps (p := p) (n := n) ((max L L' - n) / 2)
  obtain ⟨-, e, -, he⟩ := exists_isCaps (p := p) (n := l) ((max L L' - l) / 2)
  obtain ⟨M, hM⟩ : ∃ M, M = max L L' := ⟨_, rfl⟩
  generalize e₁ : m + 2 * ((max L L' - m) / 2) = M₁ at a a' ha ha'
  generalize e₂ : n + 2 * ((max L L' - n) / 2) = M₂ at b hb
  generalize e₃ : l + 2 * ((max L L' - l) / 2) = M₃ at e he
  obtain rfl : M₁ = M := by omega
  obtain rfl : M₂ = M₁ := by omega
  obtain rfl : M₃ = M₂ := by omega
  obtain ⟨s, hs, hsm⟩ := hT.cups_comp_caps hγ ha ha'
  refine ⟨_, b, e, hb, he, ?_⟩
  have hm := comp_mem_range ((hT.comp_mem_range_iff hγ h₁ h₂ hb ha' (by omega) h).1 hx)
    ((hT.comp_mem_range_iff hγ h₃ h₄ ha he (by omega) h').1 hy)
  have e' : (b ≫ h ≫ a') ≫ a ≫ h' ≫ e = s • (b ≫ (h ≫ h') ≫ e) := by
    simp only [Category.assoc, reassoc_of% hsm, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul]
  rw [e'] at hm
  simpa [inv_smul_smul₀ hs] using smul_mem_range s⁻¹ hm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Padded morphisms stay padded with a strand on the right. -/
theorem isPadded_whiskerRight (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {n m : ℕ}
    {h : lpow X n ⟶ lpow X m} (hh : IsPadded T p h) :
    IsPadded T p (n := n + 1) (m := m + 1) (h ▷ X) := by
  obtain ⟨L, c, c', hc, hc', hx⟩ := hh
  obtain ⟨d, hd, x, hxm, rfl⟩ := hT.exists_caps_whiskerRight hγ hc
  obtain ⟨d', hd', y, hym, rfl⟩ := hT.exists_cups_whiskerRight hγ hc'
  refine ⟨_, _, _, hd, hd', ?_⟩
  have := comp_mem_range (comp_mem_range hxm (hT.whiskerRight_mem_range hx)) hym
  simpa only [comp_whiskerRight, Category.assoc] using this

/-- Padded morphisms stay padded with a strand on the left. -/
theorem isPadded_shiftL (hT : T.IsPowerTower p γ) {n m : ℕ}
    {h : lpow X n ⟶ lpow X m} (hh : IsPadded T p h) : IsPadded T p (shiftL h) := by
  obtain ⟨L, c, c', hc, hc', hx⟩ := hh
  refine ⟨_, _, _, hc.shift, hc'.shift, ?_⟩
  rw [← shiftL_comp, ← shiftL_comp]
  exact hT.shiftL_mem_range hx

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cup and the cap on the first strands are padded. -/
theorem isPadded_firstCup_firstCap (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) :
    ∀ n, IsPadded T p (firstCup p n) ∧ IsPadded T p (firstCap p n)
  | 0 => by
    refine ⟨⟨2, _, _, (IsCaps.refl 0).step, .refl 2, ?_⟩, ⟨2, _, _, .refl 2, (IsCups.refl 0).step,
      ?_⟩⟩
    · simpa [firstCup] using hT.lastCap_comp_lastCup_mem hγ 0
    · simpa [firstCap] using hT.lastCap_comp_lastCup_mem hγ 0
  | n + 1 => ⟨hT.isPadded_whiskerRight hγ (hT.isPadded_firstCup_firstCap hγ n).1,
      hT.isPadded_whiskerRight hγ (hT.isPadded_firstCup_firstCap hγ n).2⟩

/-- Tangle diagrams are padded. -/
theorem exists_isPadded_of_isTangleValue (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {n m : ℕ}
    {f : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m} (hf : IsTangleValue p n m f) :
    ∃ h, toTensorPow h = f ∧ IsPadded T p h := by
  induction hf with
  | id n => exact ⟨𝟙 _, toTensorPow_id n, isPadded_of_mem_range (one_mem _)⟩
  | comp _ _ ih ih' =>
    obtain ⟨h, rfl, hh⟩ := ih
    obtain ⟨h', rfl, hh'⟩ := ih'
    exact ⟨h ≫ h', toTensorPow_comp h h', hT.isPadded_comp hγ hh hh'⟩
  | strand _ ih =>
    obtain ⟨h, rfl, hh⟩ := ih
    exact ⟨shiftL h, toTensorPow_shiftL h, hT.isPadded_shiftL hh⟩
  | cup n => exact ⟨_, toTensorPow_firstCup p n, (hT.isPadded_firstCup_firstCap hγ n).1⟩
  | cap n => exact ⟨_, toTensorPow_firstCap p n, (hT.isPadded_firstCup_firstCap hγ n).2⟩
  | crossing n =>
    refine ⟨ePlace (β_ X X).hom (n + 2) 0, toTensorPow_ePlace _ (n + 1) 0,
      isPadded_of_mem_range ?_⟩
    have e := hT.gAt_eq (n := n + 2) (i := 0) (by omega)
    have e' := congrArg (γ • ·) e
    simp only [smul_smul, mul_inv_cancel₀ hγ, one_smul] at e'
    rw [← e']
    exact smul_mem_range _ ⟨_, T.genHom_g (n + 2) ⟨0, by omega⟩⟩
  | crossingInv n =>
    obtain ⟨g, hg⟩ := toTensorPow_surjective (X := X) (n := n + 2) (m := n + 2)
      (BraidRep.braidFirst X (BraidRep.tensorPow X n)).inv
    refine ⟨g, hg, isPadded_of_mem_range ?_⟩
    have hcross : toTensorPow (ePlace (β_ X X).hom (n + 2) 0) =
        (BraidRep.braidFirst X (BraidRep.tensorPow X n)).hom := toTensorPow_ePlace _ (n + 1) 0
    have hinv : g ≫ ePlace (β_ X X).hom (n + 2) 0 = 𝟙 _ := by
      have h := (toTensorPow_comp g (ePlace (β_ X X).hom (n + 2) 0)).trans
        ((congrArg₂ (· ≫ ·) hg hcross).trans
          ((Iso.inv_hom_id _).trans (toTensorPow_id (X := X) (n + 2)).symm))
      simp only [toTensorPow, cancel_epi, cancel_mono] at h
      exact h
    have e' := congrArg (γ • ·) (hT.gAt_eq (n := n + 2) (i := 0) (by omega))
    simp only [smul_smul, mul_inv_cancel₀ hγ, one_smul] at e'
    rw [← e'] at hinv
    have hu : (γ • (T.gAt (n + 2) 0 : End (lpow X (n + 2)))) * End.of g = 1 := hinv
    have hgu : End.of g = γ⁻¹ • (↑(T.gAt (n + 2) 0)⁻¹ : End (lpow X (n + 2))) := by
      rw [← mul_one (γ⁻¹ • _), ← hu, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        Units.inv_mul_cancel_left, inv_smul_smul₀ hγ]
    show End.of g ∈ _
    rw [hgu]
    refine smul_mem_range _
      ⟨(↑(BWMAlgebra.g P.r P.d (-P.eta) (n := n + 2) ⟨0, by omega⟩)⁻¹ : BWMAlgebra k P.r P.d
        (-P.eta) (n + 2)), ?_⟩
    show T.genHom (n + 2) _ = _
    rw [← MonoidHom.coe_coe, ← Units.coe_map_inv]
    congr 2
    exact Units.ext (T.genHom_g (n + 2) ⟨0, by omega⟩)

/-- **Tangles span, hence the tower is reached by its generators.** -/
theorem genHom_surjective_of_span (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hspan : ∀ n, Submodule.span k {f | IsTangleValue p n n f} = ⊤) (n : ℕ) :
    Function.Surjective (T.genHom n) := by
  intro x
  let R : Submodule k (End (lpow X n)) := Subalgebra.toSubmodule (T.genHom n).range
  let L : (BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X n) →ₗ[k] End (lpow X n) :=
    (Linear.leftComp k _ (lpowTensorPowIso X n).hom).comp
      (Linear.rightComp k _ (lpowTensorPowIso X n).inv)
  have hle : ⊤ ≤ R.comap L := by
    rw [← hspan n, Submodule.span_le]
    intro f hf
    obtain ⟨h, rfl, hh⟩ := hT.exists_isPadded_of_isTangleValue hγ hf
    show L (toTensorPow h) ∈ R
    have e : L (toTensorPow h) = h := by simp [L, toTensorPow]
    rw [e]
    exact hT.mem_range_of_isPadded hγ hh
  have hx : L (toTensorPow x) ∈ R := hle Submodule.mem_top
  have e : L (toTensorPow x) = x := by simp [L, toTensorPow]
  rwa [e] at hx

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive C] [Linear k C] in
/-- Tangles keep the parity of the number of strands. -/
theorem mod_two_eq_of_isTangleValue {n m : ℕ}
    {f : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m} (hf : IsTangleValue p n m f) :
    n % 2 = m % 2 := by
  induction hf with
  | comp _ _ ih ih' => exact ih.trans ih'
  | strand _ ih => omega
  | _ => omega

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- If tangles span, powers of different parity have no morphisms between them. -/
theorem eq_zero_of_span {n m : ℕ}
    (hspan : Submodule.span k {f | IsTangleValue p n m f} = ⊤) (hne : ¬ n ≡ m [MOD 2])
    (f : lpow X n ⟶ lpow X m) : f = 0 := by
  have h : {f | IsTangleValue p n m f} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun g hg => hne (mod_two_eq_of_isTangleValue hg)
  rw [h, Submodule.span_empty] at hspan
  have h0 : toTensorPow f = 0 := (Submodule.mem_bot k).1 (hspan ▸ Submodule.mem_top)
  have h' := congrArg (fun g => (lpowTensorPowIso X n).hom ≫ g ≫ (lpowTensorPowIso X m).inv) h0
  simpa [toTensorPow] using h'

/-- If tangles span, the morphisms between the powers are finite dimensional. -/
theorem finite_hom_of_span (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hspan : ∀ n m, Submodule.span k {f | IsTangleValue p n m f} = ⊤) (n m : ℕ) :
    Module.Finite k (lpow X n ⟶ lpow X m) := by
  by_cases hmod : n ≡ m [MOD 2]
  · obtain ⟨c, d, hc, hd⟩ := exists_isCaps (p := p) (n := n) ((max n m - n) / 2)
    obtain ⟨d', c', hd', hc'⟩ := exists_isCaps (p := p) (n := m) ((max n m - m) / 2)
    have hmod' : n % 2 = m % 2 := hmod
    generalize e₁ : n + 2 * ((max n m - n) / 2) = M at c d hc hd
    generalize e₂ : m + 2 * ((max n m - m) / 2) = M' at c' d' hc' hd'
    obtain rfl : M' = M := by omega
    have := BWMAlgebra.finite P.r P.d (-P.eta) M'
    have : Module.Finite k (lpow X M' ⟶ lpow X M') :=
      Module.Finite.of_surjective (T.genHom M').toLinearMap
        (hT.genHom_surjective_of_span hγ (fun n => hspan n n) M')
    refine Module.Finite.of_injective
      ((Linear.leftComp k (lpow X M') c).comp (Linear.rightComp k (lpow X n) c') :
        (lpow X n ⟶ lpow X m) →ₗ[k] (lpow X M' ⟶ lpow X M')) fun f g h => ?_
    obtain ⟨s, hs, hdc⟩ := hT.cups_comp_caps hγ hc hd
    obtain ⟨t, ht, hcd⟩ := hT.cups_comp_caps hγ hd' hc'
    have h' := congrArg (fun x => d ≫ x ≫ d') h
    simp only [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc,
      hcd, reassoc_of% hdc, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id,
      smul_smul] at h'
    exact smul_right_injective _ (mul_ne_zero hs ht) (by simpa [mul_comm] using h')
  · have : Subsingleton (lpow X n ⟶ lpow X m) :=
      ⟨fun f g => by rw [eq_zero_of_span (hspan n m) hmod f, eq_zero_of_span (hspan n m) hmod g]⟩
    infer_instance

/-- A composite through fewer strands is in the ideal of the last cup over a cap. -/
theorem exists_comp_eq_mul_e_mul (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {n m : ℕ} (hle : m ≤ n)
    (hmod : m % 2 = n % 2) (a : lpow X (n + 2) ⟶ lpow X m) (b : lpow X m ⟶ lpow X (n + 2)) :
    ∃ x y : End (lpow X (n + 2)), (a ≫ b : End (lpow X (n + 2))) = x * T.e n * y := by
  obtain ⟨c, c', hc, hc'⟩ := exists_isCaps (p := p) (n := m) ((n - m) / 2)
  generalize e₁ : m + 2 * ((n - m) / 2) = M at c c' hc hc'
  obtain rfl : M = n := by omega
  obtain ⟨s, hs, hsm⟩ := hT.cups_comp_caps hγ hc.step hc'.step
  refine ⟨(s * P.d)⁻¹ • (lastCap p M ≫ c ≫ b), a ≫ c' ≫ lastCup p M, ?_⟩
  rw [hT.e_eq_lastCap_comp_lastCup]
  simp only [End.mul_def, Linear.comp_smul, Linear.smul_comp, Category.assoc]
  rw [← Category.assoc (lastCup p M) (lastCap p M), hT.lastCup_lastCap, Linear.smul_comp,
    Category.id_comp]
  simp only [Linear.comp_smul, smul_smul]
  rw [reassoc_of% hsm, Linear.smul_comp, Category.id_comp, Linear.comp_smul, smul_smul]
  have : (s * P.d)⁻¹ * (γ ^ 2 * (P.d / γ ^ 2)) * s = 1 := by
    field_simp [P.d_ne]
  rw [this, one_smul]

end Tower.IsPowerTower

end TubaWenzl
