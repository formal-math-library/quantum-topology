/-
Moves on short composites of 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Moves on short composites

A 2-morphism between composites of two 1-morphisms can be applied to the first two factors of a
longer composite and be carried along a pseudofunctor.  The moves on composites of three and of
four 1-morphisms obtained in this way commute in the expected manners.

* `HigherFusion.Reduction.moveFst`, `HigherFusion.Reduction.mapTwo`: the two operations.
* `HigherFusion.Reduction.moveFst_natural`: a strong transformation passes the image of a move.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

section Moves

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {o p q r s p' q' p'' q'' : B}

/-- A move on the first two factors of a composite of three. -/
def moveFst {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'} {b' : p' ⟶ q} (β : a ≫ b ⟶ a' ≫ b')
    (c : q ⟶ r) : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c :=
  (α_ a b c).inv ≫ β ▷ c ≫ (α_ a' b' c).hom

/-- A move on composites of three, made on the first three factors of a composite of four. -/
def moveHead {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r} {a' : o ⟶ p'} {b' : p' ⟶ q'} {c' : q' ⟶ r}
    (β : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c') (d : r ⟶ s) :
    a ≫ b ≫ c ≫ d ⟶ a' ≫ b' ≫ c' ≫ d :=
  a ◁ (α_ b c d).inv ≫ (α_ a (b ≫ c) d).inv ≫ β ▷ d ≫ (α_ a' (b' ≫ c') d).hom ≫
    a' ◁ (α_ b' c' d).hom

instance isIso_moveFst {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'} {b' : p' ⟶ q}
    (β : a ≫ b ⟶ a' ≫ b') [IsIso β] (c : q ⟶ r) : IsIso (moveFst β c) := by
  unfold moveFst
  infer_instance

/-- Making two moves one after the other on the first three factors. -/
theorem moveHead_comp {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r} {a' : o ⟶ p'} {b' : p' ⟶ q'}
    {c' : q' ⟶ r} {a'' : o ⟶ p''} {b'' : p'' ⟶ q''} {c'' : q'' ⟶ r}
    (β : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c') (γ : a' ≫ b' ≫ c' ⟶ a'' ≫ b'' ≫ c'') (d : r ⟶ s) :
    moveHead (β ≫ γ) d = moveHead β d ≫ moveHead γ d := by
  simp [moveHead]

/-- A move on the first two factors, seen among four. -/
theorem moveHead_moveFst {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'} {b' : p' ⟶ q}
    (β : a ≫ b ⟶ a' ≫ b') (c : q ⟶ r) (d : r ⟶ s) :
    moveHead (moveFst β c) d = moveFst β (c ≫ d) := by
  simp [moveHead, moveFst]

/-- A move on the last two of three factors, seen among four. -/
theorem moveHead_whiskerLeft (a : o ⟶ p) {b : p ⟶ q} {c : q ⟶ r} {b' : p ⟶ q'} {c' : q' ⟶ r}
    (β : b ≫ c ⟶ b' ≫ c') (d : r ⟶ s) :
    moveHead (a ◁ β) d = a ◁ moveFst β d := by
  simp [moveHead, moveFst]

/-- Moves on disjoint pairs of factors commute. -/
theorem moveFst_comm {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'} {b' : p' ⟶ q}
    (β : a ≫ b ⟶ a' ≫ b') {x y : q ⟶ r} (γ : x ⟶ y) :
    moveFst β x ≫ a' ◁ b' ◁ γ = a ◁ b ◁ γ ≫ moveFst β y := by
  unfold moveFst
  simp only [Category.assoc]
  rw [← associator_naturality_right, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]

end Moves

variable {A : Type u₂} [Bicategory.{w₂, v₂} A] {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The image of a move under a pseudofunctor. -/
def mapTwo (P : A ⥤ᵖ B) {o p q p' : A} {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'} {b' : p' ⟶ q}
    (β : a ≫ b ⟶ a' ≫ b') : P.map a ≫ P.map b ⟶ P.map a' ≫ P.map b' :=
  (P.mapComp a b).inv ≫ P.map₂ β ≫ (P.mapComp a' b').hom

instance isIso_mapTwo (P : A ⥤ᵖ B) {o p q p' : A} {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'}
    {b' : p' ⟶ q} (β : a ≫ b ⟶ a' ≫ b') [IsIso β] : IsIso (mapTwo P β) := by
  unfold mapTwo
  infer_instance

/-- The image of a move on composites of three under a pseudofunctor. -/
def mapThree (P : A ⥤ᵖ B) {o p q r p' q' : A} {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r}
    {a' : o ⟶ p'} {b' : p' ⟶ q'} {c' : q' ⟶ r} (β : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c') :
    P.map a ≫ P.map b ≫ P.map c ⟶ P.map a' ≫ P.map b' ≫ P.map c' :=
  P.map a ◁ (P.mapComp b c).inv ≫ mapTwo P β ≫ P.map a' ◁ (P.mapComp b' c').hom

/-- Images of moves compose. -/
theorem mapThree_comp (P : A ⥤ᵖ B) {o p q r p' q' p'' q'' : A} {a : o ⟶ p} {b : p ⟶ q}
    {c : q ⟶ r} {a' : o ⟶ p'} {b' : p' ⟶ q'} {c' : q' ⟶ r} {a'' : o ⟶ p''} {b'' : p'' ⟶ q''}
    {c'' : q'' ⟶ r} (β : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c') (γ : a' ≫ b' ≫ c' ⟶ a'' ≫ b'' ≫ c'') :
    mapThree P (β ≫ γ) = mapThree P β ≫ mapThree P γ := by
  simp [mapThree, mapTwo, P.map₂_comp]

/-- The image of a move on the first two of three factors. -/
theorem mapThree_moveFst (P : A ⥤ᵖ B) {o p q r p' : A} {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'}
    {b' : p' ⟶ q} (β : a ≫ b ⟶ a' ≫ b') (c : q ⟶ r) :
    mapThree P (moveFst β c) = moveFst (mapTwo P β) (P.map c) := by
  simp [mapThree, mapTwo, moveFst, P.map₂_comp, P.map₂_whisker_right, P.map₂_associator,
    P.map₂_iso_inv]

/-- The image of a move on the last two of three factors. -/
theorem mapThree_whiskerLeft (P : A ⥤ᵖ B) {o p q r q' : A} (a : o ⟶ p) {b : p ⟶ q} {c : q ⟶ r}
    {b' : p ⟶ q'} {c' : q' ⟶ r} (β : b ≫ c ⟶ b' ≫ c') :
    mapThree P (a ◁ β) = P.map a ◁ mapTwo P β := by
  simp [mapThree, mapTwo, P.map₂_whisker_left]

/-- Images along a composite of pseudofunctors. -/
theorem mapTwo_comp {C : Type u₃} [Bicategory.{w₃, v₃} C] (P : A ⥤ᵖ B) (Q : B ⥤ᵖ C)
    {o p q p' : A} {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'} {b' : p' ⟶ q}
    (β : a ≫ b ⟶ a' ≫ b') : mapTwo (P.comp Q) β = mapTwo Q (mapTwo P β) := by
  simp [mapTwo, Q.map₂_comp, show (P.comp Q).map₂ β = Q.map₂ (P.map₂ β) from rfl]
  exact Category.assoc _ _ _

/-- **A strong transformation passes the image of a move.** -/
theorem moveFst_natural {P Q : A ⥤ᵖ B} (θ : P ⟶ Q) {o p q p' : A} {a : o ⟶ p} {b : p ⟶ q}
    {a' : o ⟶ p'} {b' : p' ⟶ q} (β : a ≫ b ⟶ a' ≫ b') :
    moveFst (mapTwo P β) (θ.app q) ≫ P.map a' ◁ (θ.naturality b').hom ≫
        moveFst (θ.naturality a').hom (Q.map b') =
      P.map a ◁ (θ.naturality b).hom ≫ moveFst (θ.naturality a).hom (Q.map b) ≫
        θ.app o ◁ mapTwo Q β := by
  have h := θ.naturality_naturality β
  rw [θ.naturality_comp_hom, θ.naturality_comp_hom] at h
  unfold moveFst mapTwo
  simp only [Category.assoc] at h ⊢
  rw [← cancel_mono (θ.app o ◁ (Q.mapComp a' b').inv)]
  rw [← cancel_epi ((P.mapComp a b).hom ▷ θ.app q ≫ (α_ _ _ _).hom)]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id] at h ⊢
  convert h using 1

section Linear

variable (k : Type w) [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {o p q r s p' q' : B}

/-- Moves on the first two factors are linear. -/
theorem moveFst_smul {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'} {b' : p' ⟶ q}
    (t : k) (β : a ≫ b ⟶ a' ≫ b') (c : q ⟶ r) : moveFst (t • β) c = t • moveFst β c := by
  simp [moveFst, LocallyLinear.smul_whiskerRight]

/-- Moves on the first three factors are linear. -/
theorem moveHead_smul {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r} {a' : o ⟶ p'} {b' : p' ⟶ q'}
    {c' : q' ⟶ r} (t : k) (β : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c') (d : r ⟶ s) :
    moveHead (t • β) d = t • moveHead β d := by
  simp [moveHead, LocallyLinear.smul_whiskerRight]

variable [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)] (P : A ⥤ᵖ B)
  [P.IsLinear k]

omit [LocallyLinear k B] in
/-- Images of moves are linear. -/
theorem mapTwo_smul {o p q p' : A} {a : o ⟶ p} {b : p ⟶ q} {a' : o ⟶ p'} {b' : p' ⟶ q}
    (t : k) (β : a ≫ b ⟶ a' ≫ b') : mapTwo P (t • β) = t • mapTwo P β := by
  have := Pseudofunctor.IsLinear.linear (k := k) (F := P) o q
  have h : P.map₂ (t • β) = t • P.map₂ β := (P.mapFunctor o q).map_smul t β
  simp [mapTwo, h]

omit [LocallyLinear k B] in
/-- Images of moves on composites of three are linear. -/
theorem mapThree_smul {o p q r p' q' : A} {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r}
    {a' : o ⟶ p'} {b' : p' ⟶ q'} {c' : q' ⟶ r} (t : k) (β : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c') :
    mapThree P (t • β) = t • mapThree P β := by
  simp [mapThree, mapTwo_smul]

end Linear

end HigherFusion.Reduction
