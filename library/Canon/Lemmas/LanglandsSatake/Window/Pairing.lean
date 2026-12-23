import Canon.Lemmas.LanglandsSatake.Window.Product
import Mathlib.Logic.Function.Basic

/-!
# Products along windows from universal pairings

A pairing assigns to `Z` in `S a c`, `X` in `S b c` and `Y` in `S a b` a type of classes
`Z → X ⊠ Y`, and composites of two and of three classes land in types of classes into threefold
and fourfold products. When every pair has a universal class and the composites of universal
classes are universal, the representing objects form an associative product: the associator is the
unique map between the two composites and the pentagon follows from uniqueness.

## Main definitions

* `LanglandsSatake.Window.Pairing`, `LanglandsSatake.Window.Pairing.Universal`.
* `LanglandsSatake.Window.Pairing.Universal.product`: the associative product.
-/

noncomputable section

universe w v u

open CategoryTheory

namespace LanglandsSatake.Window

/-- Classes of pairings along windows, with their composites. -/
structure Pairing (S : ℕ → ℕ → Type u) [∀ a b, Category.{v} (S a b)] where
  /-- The classes `Z → X ⊠ Y`. -/
  Two {a b c : ℕ} : S a c → S b c → S a b → Type w
  /-- The classes `Z → A ⊠ B ⊠ C`. -/
  Three {a b c d : ℕ} : S a d → S c d → S b c → S a b → Type w
  /-- The classes `Z → A ⊠ B ⊠ C ⊠ D`. -/
  Four {a b c d e : ℕ} : S a e → S d e → S c d → S b c → S a b → Type w
  /-- Precomposition of a class. -/
  pre {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} : (Z' ⟶ Z) → Two Z X Y → Two Z' X Y
  /-- A map on the left factor. -/
  postL {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y : S a b} : (X ⟶ X') → Two Z X Y → Two Z X' Y
  /-- A map on the right factor. -/
  postR {a b c : ℕ} {Z : S a c} {X : S b c} {Y Y' : S a b} : (Y ⟶ Y') → Two Z X Y → Two Z X Y'
  /-- Precomposition of a threefold class. -/
  pre₃ {a b c d : ℕ} {Z' Z : S a d} {A : S c d} {B : S b c} {C : S a b} :
    (Z' ⟶ Z) → Three Z A B C → Three Z' A B C
  /-- A map on the first of three factors. -/
  post₁ {a b c d : ℕ} {Z : S a d} {A A' : S c d} {B : S b c} {C : S a b} :
    (A ⟶ A') → Three Z A B C → Three Z A' B C
  /-- A map on the middle of three factors. -/
  post₂ {a b c d : ℕ} {Z : S a d} {A : S c d} {B B' : S b c} {C : S a b} :
    (B ⟶ B') → Three Z A B C → Three Z A B' C
  /-- A map on the last of three factors. -/
  post₃ {a b c d : ℕ} {Z : S a d} {A : S c d} {B : S b c} {C C' : S a b} :
    (C ⟶ C') → Three Z A B C → Three Z A B C'
  /-- Precomposition of a fourfold class. -/
  pre₄ {a b c d e : ℕ} {Z' Z : S a e} {A : S d e} {B : S c d} {C : S b c} {D : S a b} :
    (Z' ⟶ Z) → Four Z A B C D → Four Z' A B C D
  /-- The composite bracketed on the left. -/
  compL {a b c d : ℕ} {Z : S a d} {U : S b d} {A : S c d} {B : S b c} {C : S a b} :
    Two Z U C → Two U A B → Three Z A B C
  /-- The composite bracketed on the right. -/
  compR {a b c d : ℕ} {Z : S a d} {U : S a c} {A : S c d} {B : S b c} {C : S a b} :
    Two Z A U → Two U B C → Three Z A B C
  /-- A class followed by one into its first factor. -/
  comp₁ {a b c d e : ℕ} {Z : S a e} {U : S c e} {A : S d e} {B : S c d} {C : S b c} {D : S a b} :
    Three Z U C D → Two U A B → Four Z A B C D
  /-- A class followed by one into its middle factor. -/
  comp₂ {a b c d e : ℕ} {Z : S a e} {U : S b d} {A : S d e} {B : S c d} {C : S b c} {D : S a b} :
    Three Z A U D → Two U B C → Four Z A B C D
  /-- A class followed by one into its last factor. -/
  comp₃ {a b c d e : ℕ} {Z : S a e} {U : S a c} {A : S d e} {B : S c d} {C : S b c} {D : S a b} :
    Three Z A B U → Two U C D → Four Z A B C D
  /-- A class followed by a threefold one into its left factor. -/
  compL₄ {a b c d e : ℕ} {Z : S a e} {U : S b e} {A : S d e} {B : S c d} {C : S b c} {D : S a b} :
    Two Z U D → Three U A B C → Four Z A B C D
  /-- A class followed by a threefold one into its right factor. -/
  compR₄ {a b c d e : ℕ} {Z : S a e} {U : S a d} {A : S d e} {B : S c d} {C : S b c} {D : S a b} :
    Two Z A U → Three U B C D → Four Z A B C D
  pre_comp {a b c : ℕ} {Z'' Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z'' ⟶ Z') (g : Z' ⟶ Z)
    (p : Two Z X Y) : pre (f ≫ g) p = pre f (pre g p)
  pre_id {a b c : ℕ} {Z : S a c} {X : S b c} {Y : S a b} (p : Two Z X Y) : pre (𝟙 Z) p = p
  postL_comp {a b c : ℕ} {Z : S a c} {X X' X'' : S b c} {Y : S a b} (f : X ⟶ X') (g : X' ⟶ X'')
    (p : Two Z X Y) : postL (f ≫ g) p = postL g (postL f p)
  postR_comp {a b c : ℕ} {Z : S a c} {X : S b c} {Y Y' Y'' : S a b} (f : Y ⟶ Y') (g : Y' ⟶ Y'')
    (p : Two Z X Y) : postR (f ≫ g) p = postR g (postR f p)
  postL_id {a b c : ℕ} {Z : S a c} {X : S b c} {Y : S a b} (p : Two Z X Y) : postL (𝟙 X) p = p
  postR_id {a b c : ℕ} {Z : S a c} {X : S b c} {Y : S a b} (p : Two Z X Y) : postR (𝟙 Y) p = p
  pre_postL {a b c : ℕ} {Z' Z : S a c} {X X' : S b c} {Y : S a b} (f : Z' ⟶ Z) (g : X ⟶ X')
    (p : Two Z X Y) : pre f (postL g p) = postL g (pre f p)
  pre_postR {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y Y' : S a b} (f : Z' ⟶ Z) (g : Y ⟶ Y')
    (p : Two Z X Y) : pre f (postR g p) = postR g (pre f p)
  postL_postR {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : Two Z X Y) : postL f (postR g p) = postR g (postL f p)
  pre₃_comp {a b c d : ℕ} {Z'' Z' Z : S a d} {A : S c d} {B : S b c} {C : S a b} (f : Z'' ⟶ Z')
    (g : Z' ⟶ Z) (p : Three Z A B C) : pre₃ (f ≫ g) p = pre₃ f (pre₃ g p)
  pre₃_id {a b c d : ℕ} {Z : S a d} {A : S c d} {B : S b c} {C : S a b} (p : Three Z A B C) :
    pre₃ (𝟙 Z) p = p
  pre₃_post₁ {a b c d : ℕ} {Z' Z : S a d} {A A' : S c d} {B : S b c} {C : S a b} (f : Z' ⟶ Z)
    (g : A ⟶ A') (p : Three Z A B C) : pre₃ f (post₁ g p) = post₁ g (pre₃ f p)
  pre₃_post₂ {a b c d : ℕ} {Z' Z : S a d} {A : S c d} {B B' : S b c} {C : S a b} (f : Z' ⟶ Z)
    (g : B ⟶ B') (p : Three Z A B C) : pre₃ f (post₂ g p) = post₂ g (pre₃ f p)
  pre₃_post₃ {a b c d : ℕ} {Z' Z : S a d} {A : S c d} {B : S b c} {C C' : S a b} (f : Z' ⟶ Z)
    (g : C ⟶ C') (p : Three Z A B C) : pre₃ f (post₃ g p) = post₃ g (pre₃ f p)
  pre₄_comp {a b c d e : ℕ} {Z'' Z' Z : S a e} {A : S d e} {B : S c d} {C : S b c} {D : S a b}
    (f : Z'' ⟶ Z') (g : Z' ⟶ Z) (p : Four Z A B C D) : pre₄ (f ≫ g) p = pre₄ f (pre₄ g p)
  compL_pre {a b c d : ℕ} {Z' Z : S a d} {U : S b d} {A : S c d} {B : S b c} {C : S a b}
    (f : Z' ⟶ Z) (p : Two Z U C) (q : Two U A B) : compL (pre f p) q = pre₃ f (compL p q)
  compR_pre {a b c d : ℕ} {Z' Z : S a d} {U : S a c} {A : S c d} {B : S b c} {C : S a b}
    (f : Z' ⟶ Z) (p : Two Z A U) (q : Two U B C) : compR (pre f p) q = pre₃ f (compR p q)
  compL_postL {a b c d : ℕ} {Z : S a d} {U U' : S b d} {A : S c d} {B : S b c} {C : S a b}
    (g : U ⟶ U') (p : Two Z U C) (q : Two U' A B) : compL (postL g p) q = compL p (pre g q)
  compR_postR {a b c d : ℕ} {Z : S a d} {U U' : S a c} {A : S c d} {B : S b c} {C : S a b}
    (g : U ⟶ U') (p : Two Z A U) (q : Two U' B C) : compR (postR g p) q = compR p (pre g q)
  compL_post₁ {a b c d : ℕ} {Z : S a d} {U : S b d} {A A' : S c d} {B : S b c} {C : S a b}
    (g : A ⟶ A') (p : Two Z U C) (q : Two U A B) : compL p (postL g q) = post₁ g (compL p q)
  compL_post₂ {a b c d : ℕ} {Z : S a d} {U : S b d} {A : S c d} {B B' : S b c} {C : S a b}
    (g : B ⟶ B') (p : Two Z U C) (q : Two U A B) : compL p (postR g q) = post₂ g (compL p q)
  compL_post₃ {a b c d : ℕ} {Z : S a d} {U : S b d} {A : S c d} {B : S b c} {C C' : S a b}
    (g : C ⟶ C') (p : Two Z U C) (q : Two U A B) : compL (postR g p) q = post₃ g (compL p q)
  compR_post₁ {a b c d : ℕ} {Z : S a d} {U : S a c} {A A' : S c d} {B : S b c} {C : S a b}
    (g : A ⟶ A') (p : Two Z A U) (q : Two U B C) : compR (postL g p) q = post₁ g (compR p q)
  compR_post₂ {a b c d : ℕ} {Z : S a d} {U : S a c} {A : S c d} {B B' : S b c} {C : S a b}
    (g : B ⟶ B') (p : Two Z A U) (q : Two U B C) : compR p (postL g q) = post₂ g (compR p q)
  compR_post₃ {a b c d : ℕ} {Z : S a d} {U : S a c} {A : S c d} {B : S b c} {C C' : S a b}
    (g : C ⟶ C') (p : Two Z A U) (q : Two U B C) : compR p (postR g q) = post₃ g (compR p q)
  comp₁_pre {a b c d e : ℕ} {Z' Z : S a e} {U : S c e} {A : S d e} {B : S c d} {C : S b c}
    {D : S a b} (f : Z' ⟶ Z) (p : Three Z U C D) (q : Two U A B) :
    comp₁ (pre₃ f p) q = pre₄ f (comp₁ p q)
  comp₂_pre {a b c d e : ℕ} {Z' Z : S a e} {U : S b d} {A : S d e} {B : S c d} {C : S b c}
    {D : S a b} (f : Z' ⟶ Z) (p : Three Z A U D) (q : Two U B C) :
    comp₂ (pre₃ f p) q = pre₄ f (comp₂ p q)
  comp₃_pre {a b c d e : ℕ} {Z' Z : S a e} {U : S a c} {A : S d e} {B : S c d} {C : S b c}
    {D : S a b} (f : Z' ⟶ Z) (p : Three Z A B U) (q : Two U C D) :
    comp₃ (pre₃ f p) q = pre₄ f (comp₃ p q)
  compL₄_pre {a b c d e : ℕ} {Z' Z : S a e} {U : S b e} {A : S d e} {B : S c d} {C : S b c}
    {D : S a b} (f : Z' ⟶ Z) (p : Two Z U D) (q : Three U A B C) :
    compL₄ (pre f p) q = pre₄ f (compL₄ p q)
  compR₄_pre {a b c d e : ℕ} {Z' Z : S a e} {U : S a d} {A : S d e} {B : S c d} {C : S b c}
    {D : S a b} (f : Z' ⟶ Z) (p : Two Z A U) (q : Three U B C D) :
    compR₄ (pre f p) q = pre₄ f (compR₄ p q)
  compL₄_postL {a b c d e : ℕ} {Z : S a e} {U U' : S b e} {A : S d e} {B : S c d} {C : S b c}
    {D : S a b} (g : U ⟶ U') (p : Two Z U D) (q : Three U' A B C) :
    compL₄ (postL g p) q = compL₄ p (pre₃ g q)
  compR₄_postR {a b c d e : ℕ} {Z : S a e} {U U' : S a d} {A : S d e} {B : S c d} {C : S b c}
    {D : S a b} (g : U ⟶ U') (p : Two Z A U) (q : Three U' B C D) :
    compR₄ (postR g p) q = compR₄ p (pre₃ g q)
  comp₁_compL {a b c d e : ℕ} {Z : S a e} {U : S b e} {V : S c e} {A : S d e} {B : S c d}
    {C : S b c} {D : S a b} (p : Two Z U D) (q : Two U V C) (r : Two V A B) :
    comp₁ (compL p q) r = compL₄ p (compL q r)
  comp₂_compL {a b c d e : ℕ} {Z : S a e} {U : S b e} {V : S b d} {A : S d e} {B : S c d}
    {C : S b c} {D : S a b} (p : Two Z U D) (q : Two U A V) (r : Two V B C) :
    comp₂ (compL p q) r = compL₄ p (compR q r)
  comp₂_compR {a b c d e : ℕ} {Z : S a e} {U : S a d} {V : S b d} {A : S d e} {B : S c d}
    {C : S b c} {D : S a b} (p : Two Z A U) (q : Two U V D) (r : Two V B C) :
    comp₂ (compR p q) r = compR₄ p (compL q r)
  comp₃_compR {a b c d e : ℕ} {Z : S a e} {U : S a d} {V : S a c} {A : S d e} {B : S c d}
    {C : S b c} {D : S a b} (p : Two Z A U) (q : Two U B V) (r : Two V C D) :
    comp₃ (compR p q) r = compR₄ p (compR q r)
  comp₁_compR {a b c d e : ℕ} {Z : S a e} {U : S c e} {V : S a c} {A : S d e} {B : S c d}
    {C : S b c} {D : S a b} (p : Two Z U V) (q : Two V C D) (r : Two U A B) :
    comp₁ (compR p q) r = comp₃ (compL p r) q

namespace Pairing

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] (Q : Pairing.{w} S)

/-- Universal classes, whose composites are universal. -/
structure Universal where
  /-- The representing object. -/
  obj {a b c : ℕ} : S b c → S a b → S a c
  /-- The universal class. -/
  class' {a b c : ℕ} (X : S b c) (Y : S a b) : Q.Two (obj X Y) X Y
  bijective {a b c : ℕ} (X : S b c) (Y : S a b) (Z : S a c) :
    Function.Bijective fun f : Z ⟶ obj X Y => Q.pre f (class' X Y)
  injective_compL {a b c d : ℕ} (A : S c d) (B : S b c) (C : S a b) (Z : S a d) :
    Function.Injective fun f : Z ⟶ obj (obj A B) C =>
      Q.pre₃ f (Q.compL (class' (obj A B) C) (class' A B))
  injective_compR {a b c d : ℕ} (A : S c d) (B : S b c) (C : S a b) (Z : S a d) :
    Function.Injective fun f : Z ⟶ obj A (obj B C) =>
      Q.pre₃ f (Q.compR (class' A (obj B C)) (class' B C))
  exists_pre₃_compR {a b c d : ℕ} (A : S c d) (B : S b c) (C : S a b) :
    ∃ f : obj (obj A B) C ⟶ obj A (obj B C),
      Q.pre₃ f (Q.compR (class' A (obj B C)) (class' B C)) =
        Q.compL (class' (obj A B) C) (class' A B)
  exists_pre₃_compL {a b c d : ℕ} (A : S c d) (B : S b c) (C : S a b) :
    ∃ f : obj A (obj B C) ⟶ obj (obj A B) C,
      Q.pre₃ f (Q.compL (class' (obj A B) C) (class' A B)) =
        Q.compR (class' A (obj B C)) (class' B C)
  injective_comp₃ {a b c d e : ℕ} (A : S d e) (B : S c d) (C : S b c) (D : S a b) (Z : S a e) :
    Function.Injective fun f : Z ⟶ obj A (obj B (obj C D)) =>
      Q.pre₄ f (Q.comp₃ (Q.compR (class' A (obj B (obj C D))) (class' B (obj C D))) (class' C D))

namespace Universal

variable {Q} (U : Q.Universal) {a b c d e : ℕ}

/-- The map to a representing object given by a class. -/
def lift {Z : S a c} {X : S b c} {Y : S a b} (p : Q.Two Z X Y) : Z ⟶ U.obj X Y :=
  ((U.bijective X Y Z).2 p).choose

theorem pre_lift {Z : S a c} {X : S b c} {Y : S a b} (p : Q.Two Z X Y) :
    Q.pre (U.lift p) (U.class' X Y) = p :=
  ((U.bijective X Y Z).2 p).choose_spec

/-- The representing objects as a functor in both variables. -/
def tensor (a b c : ℕ) : S b c ⥤ S a b ⥤ S a c where
  obj X :=
    { obj := U.obj X
      map := fun {Y Y'} g => U.lift (Q.postR g (U.class' X Y))
      map_id := fun Y => (U.bijective X Y _).1 (by
        simp only [U.pre_lift, Q.postR_id, Q.pre_id])
      map_comp := fun {Y Y' Y''} g g' => (U.bijective X Y'' _).1 (by
        simp only [U.pre_lift, Q.pre_comp, Q.pre_postR, Q.postR_comp]) }
  map {X X'} f :=
    { app := fun Y => U.lift (Q.postL f (U.class' X Y))
      naturality := fun Y Y' g => (U.bijective X' Y' _).1 (by
        simp only [U.pre_lift, Q.pre_comp, Q.pre_postR, Q.pre_postL, Q.postL_postR]) }
  map_id X := by
    ext Y
    exact (U.bijective X Y _).1 (by simp [U.pre_lift, Q.postL_id, Q.pre_id])
  map_comp {X X' X''} f f' := by
    ext Y
    exact (U.bijective X'' Y _).1 (by
      simp [U.pre_lift, Q.pre_comp, Q.pre_postL, Q.postL_comp])

/-- The associator: the unique map between the two composite classes. -/
def assoc (A : S c d) (B : S b c) (C : S a b) : U.obj (U.obj A B) C ≅ U.obj A (U.obj B C) where
  hom := (U.exists_pre₃_compR A B C).choose
  inv := (U.exists_pre₃_compL A B C).choose
  hom_inv_id := U.injective_compL A B C _ (by
    simp only [Q.pre₃_comp, Q.pre₃_id, (U.exists_pre₃_compL A B C).choose_spec,
      (U.exists_pre₃_compR A B C).choose_spec])
  inv_hom_id := U.injective_compR A B C _ (by
    simp only [Q.pre₃_comp, Q.pre₃_id, (U.exists_pre₃_compR A B C).choose_spec,
      (U.exists_pre₃_compL A B C).choose_spec])

/-- The defining equation of the associator. -/
theorem pre₃_assoc (A : S c d) (B : S b c) (C : S a b) :
    Q.pre₃ (U.assoc A B C).hom (Q.compR (U.class' A (U.obj B C)) (U.class' B C)) =
      Q.compL (U.class' (U.obj A B) C) (U.class' A B) :=
  (U.exists_pre₃_compR A B C).choose_spec

/-- A map on the left factor of a representing object. -/
abbrev mapL {X X' : S b c} (f : X ⟶ X') (Y : S a b) : U.obj X Y ⟶ U.obj X' Y :=
  U.lift (Q.postL f (U.class' X Y))

/-- A map on the right factor of a representing object. -/
abbrev mapR (X : S b c) {Y Y' : S a b} (g : Y ⟶ Y') : U.obj X Y ⟶ U.obj X Y' :=
  U.lift (Q.postR g (U.class' X Y))

theorem assoc_mapL {A A' : S c d} (f : A ⟶ A') (B : S b c) (C : S a b) :
    U.mapL (U.mapL f B) C ≫ (U.assoc A' B C).hom =
      (U.assoc A B C).hom ≫ U.mapL f (U.obj B C) := by
  refine U.injective_compR A' B C _ ?_
  change Q.pre₃ (_ ≫ _) _ = Q.pre₃ (_ ≫ _) _
  rw [Q.pre₃_comp, Q.pre₃_comp, U.pre₃_assoc, ← Q.compL_pre, U.pre_lift, Q.compL_postL,
    U.pre_lift, Q.compL_post₁, ← Q.compR_pre, U.pre_lift, Q.compR_post₁, Q.pre₃_post₁,
    U.pre₃_assoc]

theorem assoc_mapM (A : S c d) {B B' : S b c} (g : B ⟶ B') (C : S a b) :
    U.mapL (U.mapR A g) C ≫ (U.assoc A B' C).hom =
      (U.assoc A B C).hom ≫ U.mapR A (U.mapL g C) := by
  refine U.injective_compR A B' C _ ?_
  change Q.pre₃ (_ ≫ _) _ = Q.pre₃ (_ ≫ _) _
  rw [Q.pre₃_comp, Q.pre₃_comp, U.pre₃_assoc, ← Q.compL_pre, U.pre_lift, Q.compL_postL,
    U.pre_lift, Q.compL_post₂, ← Q.compR_pre, U.pre_lift, Q.compR_postR, U.pre_lift,
    Q.compR_post₂, Q.pre₃_post₂, U.pre₃_assoc]

theorem assoc_mapR (A : S c d) (B : S b c) {C C' : S a b} (h : C ⟶ C') :
    U.mapR (U.obj A B) h ≫ (U.assoc A B C').hom =
      (U.assoc A B C).hom ≫ U.mapR A (U.mapR B h) := by
  refine U.injective_compR A B C' _ ?_
  change Q.pre₃ (_ ≫ _) _ = Q.pre₃ (_ ≫ _) _
  rw [Q.pre₃_comp, Q.pre₃_comp, U.pre₃_assoc, ← Q.compL_pre, U.pre_lift, Q.compL_post₃,
    ← Q.compR_pre, U.pre_lift, Q.compR_postR, U.pre_lift, Q.compR_post₃, Q.pre₃_post₃,
    U.pre₃_assoc]

/-- The pentagon of the associators. -/
theorem assoc_pentagon (A : S d e) (B : S c d) (C : S b c) (D : S a b) :
    U.mapL (U.assoc A B C).hom D ≫ (U.assoc A (U.obj B C) D).hom ≫
        U.mapR A (U.assoc B C D).hom =
      (U.assoc (U.obj A B) C D).hom ≫ (U.assoc A B (U.obj C D)).hom := by
  refine U.injective_comp₃ A B C D _ ?_
  change Q.pre₄ (_ ≫ _ ≫ _) _ = Q.pre₄ (_ ≫ _) _
  rw [Q.pre₄_comp, Q.pre₄_comp, Q.pre₄_comp]
  calc Q.pre₄ (U.mapL (U.assoc A B C).hom D) (Q.pre₄ (U.assoc A (U.obj B C) D).hom
        (Q.pre₄ (U.mapR A (U.assoc B C D).hom) (Q.comp₃ (Q.compR (U.class' A _) (U.class' B _))
          (U.class' C D))))
    _ = Q.pre₄ (U.mapL (U.assoc A B C).hom D) (Q.pre₄ (U.assoc A (U.obj B C) D).hom
        (Q.comp₂ (Q.compR (U.class' A _) (U.class' (U.obj B C) D)) (U.class' B C))) := by
      rw [Q.comp₃_compR, ← Q.compR₄_pre, U.pre_lift, Q.compR₄_postR, U.pre₃_assoc, Q.comp₂_compR]
    _ = Q.pre₄ (U.mapL (U.assoc A B C).hom D)
        (Q.compL₄ (U.class' _ D) (Q.compR (U.class' A _) (U.class' B C))) := by
      rw [← Q.comp₂_pre, U.pre₃_assoc, Q.comp₂_compL]
    _ = Q.comp₁ (Q.compL (U.class' _ D) (U.class' _ C)) (U.class' A B) := by
      rw [← Q.compL₄_pre, U.pre_lift, Q.compL₄_postL, U.pre₃_assoc, Q.comp₁_compL]
    _ = Q.pre₄ (U.assoc (U.obj A B) C D).hom (Q.pre₄ (U.assoc A B (U.obj C D)).hom
        (Q.comp₃ (Q.compR (U.class' A _) (U.class' B _)) (U.class' C D))) := by
      rw [← Q.comp₃_pre, U.pre₃_assoc, ← Q.comp₁_compR, ← Q.comp₁_pre, U.pre₃_assoc]

/-- **The associative product given by universal pairings.** -/
def product : Product S where
  tensor := U.tensor
  assoc _ _ _ _ := U.assoc
  assoc_naturality_left _ _ _ _ {_ _} f B C := U.assoc_mapL f B C
  assoc_naturality_middle _ _ _ _ A {_ _} g C := U.assoc_mapM A g C
  assoc_naturality_right _ _ _ _ A B {_ _} h := U.assoc_mapR A B h
  pentagon _ _ _ _ _ A B C D := U.assoc_pentagon A B C D

end Universal

end Pairing

end LanglandsSatake.Window
