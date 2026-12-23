/-
The values of tangle diagrams that are drawn side by side.
-/
import Canon.Diagram.StripTangle
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleValue
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Values of tangle diagrams side by side

The value `TubaWenzl.tangleValue` of a tangle diagram is composed of the values of its rows, and a
row is evaluated from the left.  Here rows and diagrams are evaluated whose parts stand side by
side, so that a diagram may be put between vertical strands.

## Main definitions

* `TubaWenzl.beside`: two morphisms between tensor powers side by side.
* `TubaWenzl.IsRowValue`, `TubaWenzl.IsWordValue`: the value of a row or of a diagram, the numbers
  of its ends being written in any way.

## Main results

* `TubaWenzl.IsRowValue.append`: rows side by side have their values side by side.
* `TubaWenzl.IsWordValue.left`, `TubaWenzl.IsWordValue.right`, `TubaWenzl.IsWordValue.pad`: the
  value of a diagram with vertical strands beside it.
-/

open BraidRep (tensorPow)
open CategoryTheory MonoidalCategory Diagram

namespace TubaWenzl

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {V : D} {a a' a'' b b' b'' : ℕ}

/-! ### Morphisms side by side -/

/-- The tensor product of two powers is a power. -/
def powAppend (V : D) : ∀ a b : ℕ, tensorPow V a ⊗ tensorPow V b ≅ tensorPow V (b + a)
  | 0, b => λ_ (tensorPow V b)
  | a + 1, b => α_ V (tensorPow V a) (tensorPow V b) ≪≫ whiskerLeftIso V (powAppend V a b)

/-- Two morphisms between powers side by side. -/
def beside (f : tensorPow V a ⟶ tensorPow V a') (g : tensorPow V b ⟶ tensorPow V b') :
    tensorPow V (b + a) ⟶ tensorPow V (b' + a') :=
  (powAppend V a b).inv ≫ (f ⊗ₘ g) ≫ (powAppend V a' b').hom

/-- Identities side by side. -/
theorem beside_id_id : beside (𝟙 (tensorPow V a)) (𝟙 (tensorPow V b)) = 𝟙 _ := by
  simp [beside]

/-- Composites side by side. -/
theorem beside_comp (f : tensorPow V a ⟶ tensorPow V a') (f' : tensorPow V a' ⟶ tensorPow V a'')
    (g : tensorPow V b ⟶ tensorPow V b') (g' : tensorPow V b' ⟶ tensorPow V b'') :
    beside (f ≫ f') (g ≫ g') = beside f g ≫ beside f' g' := by
  simp [beside]

/-- Nothing on the left. -/
theorem beside_unit (g : tensorPow V b ⟶ tensorPow V b') : beside (𝟙 (tensorPow V 0)) g = g := by
  change (λ_ (tensorPow V b)).inv ≫ (𝟙 (𝟙_ D) ⊗ₘ g) ≫ (λ_ (tensorPow V b')).hom = g
  simp

/-- One more factor on the left. -/
theorem beside_whiskerLeft (f : tensorPow V a ⟶ tensorPow V a')
    (g : tensorPow V b ⟶ tensorPow V b') :
    beside (a := a + 1) (a' := a' + 1) (V ◁ f) g = V ◁ beside f g := by
  change (α_ V _ _ ≪≫ whiskerLeftIso V (powAppend V a b)).inv ≫ (V ◁ f ⊗ₘ g) ≫
    (α_ V _ _ ≪≫ whiskerLeftIso V (powAppend V a' b')).hom = _
  simp only [beside, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    Category.assoc, whiskerLeft_comp, MonoidalCategory.tensorHom_def]
  monoidal

/-! ### Pieces on the left -/

/-- A cup on the left of the object `Y`. -/
abbrev cupOn (c : 𝟙_ D ⟶ V ⊗ V) (Y : D) : Y ⟶ V ⊗ V ⊗ Y :=
  (λ_ Y).inv ≫ c ▷ Y ≫ (α_ V V Y).hom

/-- A cap on the left of the object `Y`. -/
abbrev capOn (e : V ⊗ V ⟶ 𝟙_ D) (Y : D) : V ⊗ V ⊗ Y ⟶ Y :=
  (α_ V V Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom

/-- A morphism of two strands on the left of the object `Y`. -/
abbrev crossOn (x : V ⊗ V ⟶ V ⊗ V) (Y : D) : V ⊗ V ⊗ Y ⟶ V ⊗ V ⊗ Y :=
  (α_ V V Y).inv ≫ x ▷ Y ≫ (α_ V V Y).hom

variable {Y Z W : D}

/-- A morphism moves past a cup on its left. -/
theorem comp_cupOn (c : 𝟙_ D ⟶ V ⊗ V) (φ : Y ⟶ W) :
    φ ≫ cupOn c W = cupOn c Y ≫ V ◁ V ◁ φ := by
  simp only [cupOn, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- A morphism moves past a cap on its left. -/
theorem capOn_comp (e : V ⊗ V ⟶ 𝟙_ D) (φ : Y ⟶ W) :
    capOn e Y ≫ φ = V ◁ V ◁ φ ≫ capOn e W := by
  simp only [capOn, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- A morphism moves past a morphism of two strands on its left. -/
theorem crossOn_comp (x : V ⊗ V ⟶ V ⊗ V) (φ : Y ⟶ W) :
    crossOn x Y ≫ V ◁ V ◁ φ = V ◁ V ◁ φ ≫ crossOn x W := by
  simp only [crossOn, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- Identities of the strands on the right may be left out. -/
theorem whiskerLeft_id_comp (g : V ⊗ V ⊗ Y ⟶ Z) : V ◁ V ◁ 𝟙 Y ≫ g = g := by
  simp

/-- A cup with more strands on its right. -/
theorem beside_cupOn (c : 𝟙_ D ⟶ V ⊗ V) (n : ℕ) :
    beside (a := n) (a' := n + 2) (cupOn c (tensorPow V n)) (𝟙 (tensorPow V b)) =
      cupOn c (tensorPow V (b + n)) := by
  have h : beside (a := n) (a' := n + 2) (cupOn c (tensorPow V n)) (𝟙 (tensorPow V b)) =
      (powAppend V n b).inv ≫ cupOn c _ ≫ V ◁ V ◁ (powAppend V n b).hom := by
    change (powAppend V n b).inv ≫ (cupOn c _ ⊗ₘ 𝟙 _) ≫
      (α_ V (V ⊗ _) _ ≪≫ whiskerLeftIso V (α_ V _ _ ≪≫ whiskerLeftIso V (powAppend V n b))).hom = _
    simp only [cupOn, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, tensorHom_id]
    monoidal
  rw [h, ← comp_cupOn, Iso.inv_hom_id_assoc]

/-- A cap with more strands on its right. -/
theorem beside_capOn (e : V ⊗ V ⟶ 𝟙_ D) (n : ℕ) :
    beside (a := n + 2) (a' := n) (capOn e (tensorPow V n)) (𝟙 (tensorPow V b)) =
      capOn e (tensorPow V (b + n)) := by
  have h : beside (a := n + 2) (a' := n) (capOn e (tensorPow V n)) (𝟙 (tensorPow V b)) =
      V ◁ V ◁ (powAppend V n b).inv ≫ capOn e _ ≫ (powAppend V n b).hom := by
    change (α_ V (V ⊗ _) _ ≪≫ whiskerLeftIso V (α_ V _ _ ≪≫
      whiskerLeftIso V (powAppend V n b))).inv ≫ (capOn e _ ⊗ₘ 𝟙 _) ≫ (powAppend V n b).hom = _
    simp only [capOn, Iso.trans_inv, whiskerLeftIso_inv, whiskerLeft_comp, tensorHom_id]
    monoidal
  rw [h, capOn_comp, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    whiskerLeft_id, Category.id_comp]

/-- A morphism of two strands with more strands on its right. -/
theorem beside_crossOn (x : V ⊗ V ⟶ V ⊗ V) (n : ℕ) :
    beside (a := n + 2) (a' := n + 2) (crossOn x (tensorPow V n)) (𝟙 (tensorPow V b)) =
      crossOn x (tensorPow V (b + n)) := by
  have h : beside (a := n + 2) (a' := n + 2) (crossOn x (tensorPow V n)) (𝟙 (tensorPow V b)) =
      V ◁ V ◁ (powAppend V n b).inv ≫ crossOn x _ ≫ V ◁ V ◁ (powAppend V n b).hom := by
    change (α_ V (V ⊗ _) _ ≪≫ whiskerLeftIso V (α_ V _ _ ≪≫
      whiskerLeftIso V (powAppend V n b))).inv ≫ (crossOn x _ ⊗ₘ 𝟙 _) ≫
        (α_ V (V ⊗ _) _ ≪≫ whiskerLeftIso V (α_ V _ _ ≪≫
          whiskerLeftIso V (powAppend V n b))).hom = _
    simp only [crossOn, Iso.trans_inv, whiskerLeftIso_inv, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerLeft_comp, tensorHom_id]
    monoidal
  rw [h, crossOn_comp, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    whiskerLeft_id, Category.id_comp]

/-- A crossing on top of a morphism, with another morphism on their right. -/
theorem beside_comp_crossOn (x : V ⊗ V ⟶ V ⊗ V) (f : tensorPow V a ⟶ tensorPow V a')
    (g : tensorPow V b ⟶ tensorPow V b') :
    beside (a := a + 2) (a' := a' + 2) (V ◁ V ◁ f ≫ crossOn x (tensorPow V a')) g =
      V ◁ V ◁ beside f g ≫ crossOn x (tensorPow V (b' + a')) := by
  have h := beside_comp (a := a + 2) (a' := a' + 2) (a'' := a' + 2) (V ◁ V ◁ f)
    (crossOn x (tensorPow V a')) g (𝟙 _)
  rw [Category.comp_id] at h
  exact h.trans (congrArg₂ (· ≫ ·) ((beside_whiskerLeft (a := a + 1) (a' := a' + 1)
    (V ◁ f) g).trans (congrArg (V ◁ ·) (beside_whiskerLeft f g))) (beside_crossOn x a'))

/-- A cup on top of a morphism, with another morphism on their right. -/
theorem beside_comp_cupOn (c : 𝟙_ D ⟶ V ⊗ V) (f : tensorPow V a ⟶ tensorPow V a')
    (g : tensorPow V b ⟶ tensorPow V b') :
    beside (a := a) (a' := a' + 2) (f ≫ cupOn c (tensorPow V a')) g =
      beside f g ≫ cupOn c (tensorPow V (b' + a')) := by
  have h := beside_comp (a'' := a' + 2) f (cupOn c (tensorPow V a')) g (𝟙 _)
  rw [Category.comp_id] at h
  exact h.trans (congrArg (beside f g ≫ ·) (beside_cupOn c a'))

/-- A cap below a morphism, with another morphism on their right. -/
theorem beside_capOn_comp (e : V ⊗ V ⟶ 𝟙_ D) (f : tensorPow V a ⟶ tensorPow V a')
    (g : tensorPow V b ⟶ tensorPow V b') :
    beside (a := a + 2) (a' := a') (capOn e (tensorPow V a) ≫ f) g =
      capOn e (tensorPow V (b + a)) ≫ beside f g := by
  have h := beside_comp (a := a + 2) (capOn e (tensorPow V a)) f (𝟙 _) g
  rw [Category.id_comp] at h
  exact h.trans (congrArg (· ≫ beside f g) (beside_capOn e a))

/-! ### Values of rows -/

omit [MonoidalCategory D] in
/-- Casts around a composite cancel. -/
theorem cast_comp_comp_cast {A A' B C C' : D} (f : A ⟶ B) (g : B ⟶ C) (h : A = A') (h' : A' = A)
    (i : C = C') (i' : C' = C) :
    eqToHom h ≫ (eqToHom h' ≫ f ≫ g ≫ eqToHom i) ≫ eqToHom i' = f ≫ g := by
  subst h i
  simp

variable [BraidedCategory D] {p : ExactPairing V V} {s s' : List Elementary}

/-- The row `s` has `a` ends below and `b` above and the value `f`. -/
def IsRowValue (p : ExactPairing V V) (s : List Elementary) (a b : ℕ)
    (f : tensorPow V a ⟶ tensorPow V b) : Prop :=
  ∃ (ha : a = simpleEnds s false) (hb : simpleEnds s true = b),
    eqToHom (congrArg (tensorPow V) ha) ≫ rowValue p s ≫ eqToHom (congrArg (tensorPow V) hb) = f

namespace IsRowValue

/-- Every row has its value. -/
theorem self (s : List Elementary) :
    IsRowValue p s (simpleEnds s false) (simpleEnds s true) (rowValue p s) :=
  ⟨rfl, rfl, by simp⟩

/-- A row has one value. -/
theorem unique {f g : tensorPow V a ⟶ tensorPow V b} (h : IsRowValue p s a b f)
    (h' : IsRowValue p s a b g) : f = g := by
  obtain ⟨_, _, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := h'
  rfl

/-- The value may be written in another way. -/
theorem congr {f g : tensorPow V a ⟶ tensorPow V b} (h : IsRowValue p s a b f) (e : f = g) :
    IsRowValue p s a b g :=
  e ▸ h

/-- A property of the value of a row does not depend on how its numbers of ends are written. -/
theorem transport {f : tensorPow V a ⟶ tensorPow V b} {g : tensorPow V a' ⟶ tensorPow V b'}
    (h : IsRowValue p s a b f) (h' : IsRowValue p s a' b' g)
    (P : ∀ a b : ℕ, (tensorPow V a ⟶ tensorPow V b) → Prop) (H : P a' b' g) : P a b f := by
  obtain ⟨ha, hb, e⟩ := h
  obtain rfl : a = a' := ha.trans h'.1.symm
  obtain rfl : b = b' := hb.symm.trans h'.2.1
  exact unique h' ⟨ha, hb, e⟩ ▸ H

/-- The row without pieces. -/
theorem nil : IsRowValue p [] 0 0 (𝟙 (tensorPow V 0)) :=
  self []

/-- A vertical strand on the left of a row. -/
theorem id {f : tensorPow V a ⟶ tensorPow V b} (h : IsRowValue p s a b f) :
    IsRowValue p (.id :: s) (a + 1) (b + 1) (V ◁ f) :=
  h.transport (self s) (fun a b f => IsRowValue p (.id :: s) (a + 1) (b + 1) (V ◁ f))
    ⟨Nat.add_comm _ 1, Nat.add_comm 1 _, cast_comp_cast _ _ _ _ _⟩

/-- A crossing `crossPos` on the left of a row. -/
theorem crossPos {f : tensorPow V a ⟶ tensorPow V b} (h : IsRowValue p s a b f) :
    IsRowValue p (.crossPos :: s) (a + 2) (b + 2)
      (V ◁ V ◁ f ≫ crossOn (β_ V V).hom (tensorPow V b)) :=
  h.transport (self s) (fun a b f => IsRowValue p (.crossPos :: s) (a + 2) (b + 2)
      (V ◁ V ◁ f ≫ crossOn (β_ V V).hom (tensorPow V b)))
    ⟨Nat.add_comm _ 2, Nat.add_comm 2 _, cast_comp_comp_cast _ _ _ _ _ _⟩

/-- A crossing `crossNeg` on the left of a row. -/
theorem crossNeg {f : tensorPow V a ⟶ tensorPow V b} (h : IsRowValue p s a b f) :
    IsRowValue p (.crossNeg :: s) (a + 2) (b + 2)
      (V ◁ V ◁ f ≫ crossOn (β_ V V).inv (tensorPow V b)) :=
  h.transport (self s) (fun a b f => IsRowValue p (.crossNeg :: s) (a + 2) (b + 2)
      (V ◁ V ◁ f ≫ crossOn (β_ V V).inv (tensorPow V b)))
    ⟨Nat.add_comm _ 2, Nat.add_comm 2 _, (cast_comp_comp_cast _ _ _ _ _ _).trans
      (congrArg _ (Category.assoc _ _ _))⟩

/-- A maximum on the left of a row. -/
theorem max {f : tensorPow V a ⟶ tensorPow V b} (h : IsRowValue p s a b f) :
    IsRowValue p (.max :: s) (a + 2) b (capOn p.evaluation' (tensorPow V a) ≫ f) :=
  h.transport (self s)
    (fun a b f => IsRowValue p (.max :: s) (a + 2) b (capOn p.evaluation' (tensorPow V a) ≫ f))
    ⟨Nat.add_comm _ 2, Nat.zero_add _, cast_comp_comp_cast _ _ _ _ _ _⟩

/-- A minimum on the left of a row. -/
theorem min {f : tensorPow V a ⟶ tensorPow V b} (h : IsRowValue p s a b f) :
    IsRowValue p (.min :: s) a (b + 2) (f ≫ cupOn p.coevaluation' (tensorPow V b)) :=
  h.transport (self s)
    (fun a b f => IsRowValue p (.min :: s) a (b + 2) (f ≫ cupOn p.coevaluation' (tensorPow V b)))
    ⟨(Nat.zero_add _).symm, Nat.add_comm 2 _, cast_comp_comp_cast _ _ _ _ _ _⟩

/-- **Rows side by side** have their values side by side. -/
theorem append {f : tensorPow V a ⟶ tensorPow V a'} {g : tensorPow V b ⟶ tensorPow V b'}
    (hf : IsRowValue p s a a' f) (hg : IsRowValue p s' b b' g) :
    IsRowValue p (s ++ s') (b + a) (b' + a') (beside f g) := by
  induction s generalizing a a' with
  | nil =>
    refine hf.transport nil (fun a a' f => IsRowValue p s' (b + a) (b' + a') (beside f g)) ?_
    rwa [beside_unit]
  | cons e s ih =>
    have h := ih (self s)
    have hP : ∀ {a a' : ℕ} {f : tensorPow V a ⟶ tensorPow V a'}, IsRowValue p (e :: s) a a' f →
        IsRowValue p (e :: (s ++ s')) (b + a) (b' + a') (beside f g) →
          IsRowValue p (e :: s ++ s') (b + _) (b' + _) (beside _ g) := fun h H =>
      hf.transport h (fun a a' f => IsRowValue p (e :: s ++ s') (b + a) (b' + a') (beside f g)) H
    cases e with
    | id => exact hP (self s).id (h.id.congr (beside_whiskerLeft _ _).symm)
    | crossPos => exact hP (self s).crossPos (h.crossPos.congr (beside_comp_crossOn _ _ _).symm)
    | crossNeg => exact hP (self s).crossNeg (h.crossNeg.congr (beside_comp_crossOn _ _ _).symm)
    | max => exact hP (self s).max (h.max.congr (beside_capOn_comp _ _ _).symm)
    | min => exact hP (self s).min (h.min.congr (beside_comp_cupOn _ _ _).symm)

/-- The value of a row of vertical strands. -/
theorem replicate : ∀ n : ℕ, IsRowValue p (.replicate n .id) n n (𝟙 (tensorPow V n))
  | 0 => nil
  | n + 1 => (replicate n).id.congr (whiskerLeft_id _ _)

variable (n : ℕ)

/-- A crossing `crossPos` beside vertical strands. -/
theorem crossPosRow : IsRowValue p (.crossPos :: .replicate n .id) (n + 2) (n + 2)
    (crossOn (β_ V V).hom (tensorPow V n)) :=
  (replicate n).crossPos.congr (whiskerLeft_id_comp _)

/-- A crossing `crossNeg` beside vertical strands. -/
theorem crossNegRow : IsRowValue p (.crossNeg :: .replicate n .id) (n + 2) (n + 2)
    (crossOn (β_ V V).inv (tensorPow V n)) :=
  (replicate n).crossNeg.congr (whiskerLeft_id_comp _)

/-- A maximum beside vertical strands. -/
theorem maxRow : IsRowValue p (.max :: .replicate n .id) (n + 2) n
    (capOn p.evaluation' (tensorPow V n)) :=
  (replicate n).max.congr (Category.comp_id _)

/-- A minimum beside vertical strands. -/
theorem minRow : IsRowValue p (.min :: .replicate n .id) n (n + 2)
    (cupOn p.coevaluation' (tensorPow V n)) :=
  (replicate n).min.congr (Category.id_comp _)

end IsRowValue

/-! ### Values of diagrams -/

/-- The diagram `w` has `a` ends below and `b` above and the value `f`. -/
def IsWordValue (p : ExactPairing V V) (w : List (List Elementary)) (a b : ℕ)
    (f : tensorPow V a ⟶ tensorPow V b) : Prop :=
  ∃ h : IsSliced w a b, tangleValue p w a b h = f

namespace IsWordValue

variable {w w' : List (List Elementary)}

/-- Every diagram has its value. -/
theorem self (h : IsSliced w a b) : IsWordValue p w a b (tangleValue p w a b h) :=
  ⟨h, rfl⟩

/-- The diagram without rows. -/
theorem nil (a : ℕ) : IsWordValue p [] a a (𝟙 (tensorPow V a)) :=
  self (w := []) rfl

/-- A diagram has one value. -/
theorem unique {f g : tensorPow V a ⟶ tensorPow V b} (h : IsWordValue p w a b f)
    (h' : IsWordValue p w a b g) : f = g := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- The value may be written in another way. -/
theorem congr {f g : tensorPow V a ⟶ tensorPow V b} (h : IsWordValue p w a b f) (e : f = g) :
    IsWordValue p w a b g :=
  e ▸ h

/-- The value of a diagram whose numbers of ends are written in another way. -/
theorem tangleValue_eq {f : tensorPow V a ⟶ tensorPow V b} (h : IsWordValue p w a b f)
    (ha : a' = a) (hb : b = b') (h' : IsSliced w a' b') : tangleValue p w a' b' h' =
      eqToHom (congrArg (tensorPow V) ha) ≫ f ≫ eqToHom (congrArg (tensorPow V) hb) := by
  subst ha hb
  simpa using (self h').unique h

/-- A row on top of a diagram. -/
theorem cons {f : tensorPow V a ⟶ tensorPow V b} {g : tensorPow V b ⟶ tensorPow V b'}
    (hg : IsRowValue p s b b' g) (hf : IsWordValue p w a b f) :
    IsWordValue p (s :: w) a b' (f ≫ g) := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨hb, ht, rfl⟩ := hg
  exact tangleValue_cons s w h hb.symm ht

/-- A diagram of one row. -/
theorem row {f : tensorPow V a ⟶ tensorPow V b} (h : IsRowValue p s a b f) :
    IsWordValue p [s] a b f :=
  (cons h (nil a)).congr (Category.id_comp _)

/-- A diagram on top of a diagram. -/
theorem append {f : tensorPow V a ⟶ tensorPow V b} {g : tensorPow V b ⟶ tensorPow V b'}
    (hg : IsWordValue p w' b b' g) (hf : IsWordValue p w a b f) :
    IsWordValue p (w' ++ w) a b' (f ≫ g) := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  exact tangleValue_append w' w a b b' h h'

/-- Vertical strands on the left of a diagram. -/
theorem left (l : ℕ) : ∀ {w : List (List Elementary)} {b : ℕ} {f : tensorPow V a ⟶ tensorPow V b},
    IsWordValue p w a b f → IsWordValue p (w.map (.replicate l .id ++ ·)) (a + l) (b + l)
      (beside (𝟙 (tensorPow V l)) f)
  | [], b, f, ⟨h, hf⟩ => by
    obtain rfl : a = b := h
    obtain rfl : 𝟙 (tensorPow V a) = f := (nil a).unique ⟨rfl, hf⟩
    exact (nil _).congr beside_id_id.symm
  | s :: w, b, f, ⟨h, hf⟩ => by
    obtain ⟨rfl, hw⟩ := h
    have hs := IsRowValue.self (p := p) s
    obtain rfl : tangleValue p w a _ hw ≫ rowValue p s = f := (cons hs (self hw)).unique ⟨_, hf⟩
    refine (cons ((IsRowValue.replicate l).append hs) (left l (self hw))).congr ?_
    rw [← beside_comp, Category.comp_id]

/-- Vertical strands on the right of a diagram. -/
theorem right (r : ℕ) : ∀ {w : List (List Elementary)} {b : ℕ} {f : tensorPow V a ⟶ tensorPow V b},
    IsWordValue p w a b f → IsWordValue p (w.map (· ++ .replicate r .id)) (r + a) (r + b)
      (beside f (𝟙 (tensorPow V r)))
  | [], b, f, ⟨h, hf⟩ => by
    obtain rfl : a = b := h
    obtain rfl : 𝟙 (tensorPow V a) = f := (nil a).unique ⟨rfl, hf⟩
    exact (nil _).congr beside_id_id.symm
  | s :: w, b, f, ⟨h, hf⟩ => by
    obtain ⟨rfl, hw⟩ := h
    have hs := IsRowValue.self (p := p) s
    obtain rfl : tangleValue p w a _ hw ≫ rowValue p s = f := (cons hs (self hw)).unique ⟨_, hf⟩
    refine (cons (hs.append (.replicate r)) (right r (self hw))).congr ?_
    rw [← beside_comp, Category.comp_id]

/-- **A diagram between vertical strands.** -/
theorem pad {f : tensorPow V a ⟶ tensorPow V b} (h : IsWordValue p w a b f) (l r : ℕ) :
    IsWordValue p (w.map (Sliced.pad l r)) (r + (a + l)) (r + (b + l))
      (beside (beside (𝟙 (tensorPow V l)) f) (𝟙 (tensorPow V r))) := by
  have e : w.map (Sliced.pad l r) =
      (w.map (.replicate l .id ++ ·)).map (· ++ .replicate r .id) := by
    simp [Sliced.pad]
  exact e ▸ (h.left l).right r

end IsWordValue

end TubaWenzl
