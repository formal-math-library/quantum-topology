import Canon.Lemmas.Homology.ExtInterchange

/-!
# Classes acting through an exact bifunctor

Let `B` be a bifunctor exact in each variable. A class `a` in the first variable gives the class
`a ⊠ 1 = a.mapExactFunctor (B.flip.obj Y)` and one in the second variable gives
`1 ⊠ b = b.mapExactFunctor (B.obj X)`. These are natural in the other variable, the two commute
when one degree is even, and they are carried to one another by exact functors and natural maps:
by inverse images that commute with `⊠`, and by the associativity of two such bifunctors.

## Main results

* `LanglandsSatake.ExtAction.interchange_of_even`
* `LanglandsSatake.ExtAction.mapExactFunctor_square`: classes along a square of exact functors.
* `LanglandsSatake.ExtAction.left_compat`, `LanglandsSatake.ExtAction.right_compat`,
  `LanglandsSatake.ExtAction.product_compat`: compatibility with an exact functor commuting with
  the bifunctors.
* `LanglandsSatake.ExtAction.assoc_left`, `LanglandsSatake.ExtAction.assoc_middle`,
  `LanglandsSatake.ExtAction.assoc_right`: classes pass through an associativity map.
-/

noncomputable section

universe w w₁ w₂ w₃ w₄ w₅ w₆ v v₁ v₂ v₃ v₄ v₅ v₆ u u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory Limits Abelian

namespace LanglandsSatake.ExtAction

section Functors

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {D : Type u₁} [Category.{v₁} D] [Abelian D] [HasExt.{w₁} D]
  {E : Type u₂} [Category.{v₂} E] [Abelian E] [HasExt.{w₂} E]
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D'] [HasExt.{w₃} D']
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (F' : D ⥤ E) [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

/-- A composite of exact functors induces the composite of the maps of classes, the source having
enough injectives. -/
theorem mapExactFunctor_comp_functor [(F ⋙ F').Additive] [PreservesFiniteLimits (F ⋙ F')]
    [PreservesFiniteColimits (F ⋙ F')] {X Y : C} {n : ℕ} (a : Ext.{w} X Y n) :
    a.mapExactFunctor (F ⋙ F') = (a.mapExactFunctor F).mapExactFunctor F' := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 a
    simp [Ext.mapExactFunctor_mk₀]
  | succ n ih =>
    obtain ⟨b, rfl⟩ := ExtExternal.exists_comp_extClass a
    have hI := ExtExternal.shortExact_injective Y
    have h : hI.extClass.mapExactFunctor (F ⋙ F') =
        (hI.extClass.mapExactFunctor F).mapExactFunctor F' := by
      rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
      exact (Ext.mapExactFunctor_extClass F' (hI.map_of_exact F)).symm
    rw [Ext.mapExactFunctor_comp, h, ih, ← Ext.mapExactFunctor_comp, ← Ext.mapExactFunctor_comp]

variable (G : C ⥤ D') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (G' : D' ⥤ E) [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

/-- **Classes along a square of exact functors.** A natural map from `F ⋙ F'` to `G ⋙ G'` carries
the image of a class under the first composite to that under the second. -/
theorem mapExactFunctor_square (τ : F ⋙ F' ⟶ G ⋙ G') {X Y : C} {n : ℕ} (a : Ext.{w} X Y n) :
    ((a.mapExactFunctor F).mapExactFunctor F').comp (Ext.mk₀ (τ.app Y)) (add_zero n) =
      (Ext.mk₀ (τ.app X)).comp ((a.mapExactFunctor G).mapExactFunctor G') (zero_add n) := by
  have : (F ⋙ F').Additive := inferInstance
  have : (G ⋙ G').Additive := inferInstance
  have : PreservesFiniteLimits (F ⋙ F') := comp_preservesFiniteLimits F F'
  have : PreservesFiniteColimits (F ⋙ F') := comp_preservesFiniteColimits F F'
  have : PreservesFiniteLimits (G ⋙ G') := comp_preservesFiniteLimits G G'
  have : PreservesFiniteColimits (G ⋙ G') := comp_preservesFiniteColimits G G'
  rw [← mapExactFunctor_comp_functor F F' a, ← mapExactFunctor_comp_functor G G' a]
  exact ExtExternal.mapExactFunctor_naturality τ a

end Functors

section Bifunctor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w₁} C₁] [EnoughInjectives C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasExt.{w₂} C₂] [EnoughInjectives C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w₃} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- **`(a ⊠ 1)(1 ⊠ b) = (1 ⊠ b)(a ⊠ 1)` when one of the two degrees is even.** -/
theorem interchange_of_even {X X' : C₁} {Y Y' : C₂} {p q n : ℕ} (hpq : p + q = n)
    (he : Even p ∨ Even q) (a : Ext.{w₁} X X' p) (b : Ext.{w₂} Y Y' q) :
    (a.mapExactFunctor (B.flip.obj Y)).comp (b.mapExactFunctor (B.obj X')) hpq =
      (b.mapExactFunctor (B.obj X)).comp (a.mapExactFunctor (B.flip.obj Y'))
        ((add_comm q p).trans hpq) := by
  rw [ExtExternal.interchange B hpq a b, Even.neg_one_pow (Nat.even_mul.2 he), one_smul]

omit [HasExt.{w₂} C₂] [EnoughInjectives C₂] [∀ X, (B.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)] [Abelian C₂] in
/-- `a ⊠ 1` is natural in the second variable. -/
theorem left_naturality {X X' : C₁} {Y Y' : C₂} {p : ℕ} (a : Ext.{w₁} X X' p) (g : Y ⟶ Y') :
    (a.mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ ((B.obj X').map g)) (add_zero p) =
      (Ext.mk₀ ((B.obj X).map g)).comp (a.mapExactFunctor (B.flip.obj Y')) (zero_add p) :=
  ExtExternal.mapExactFunctor_naturality (B.flip.map g) a

omit [HasExt.{w₁} C₁] [EnoughInjectives C₁] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  [Abelian C₁] in
/-- `1 ⊠ b` is natural in the first variable. -/
theorem right_naturality {X X' : C₁} {Y Y' : C₂} {q : ℕ} (f : X ⟶ X') (b : Ext.{w₂} Y Y' q) :
    (b.mapExactFunctor (B.obj X)).comp (Ext.mk₀ ((B.map f).app Y')) (add_zero q) =
      (Ext.mk₀ ((B.map f).app Y)).comp (b.mapExactFunctor (B.obj X')) (zero_add q) :=
  ExtExternal.mapExactFunctor_naturality (B.map f) b

variable {C₁' : Type u₄} [Category.{v₄} C₁'] [Abelian C₁'] [HasExt.{w₄} C₁']
  {C₂' : Type u₅} [Category.{v₅} C₂'] [Abelian C₂'] [HasExt.{w₅} C₂']
  {D' : Type u₆} [Category.{v₆} D'] [Abelian D'] [HasExt.{w₆} D'] (B' : C₁' ⥤ C₂' ⥤ D')
  [∀ X, (B'.obj X).Additive] [∀ X, PreservesFiniteLimits (B'.obj X)]
  [∀ X, PreservesFiniteColimits (B'.obj X)] [∀ Y, (B'.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  {F : D ⥤ D'} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G₁ : C₁ ⥤ C₁'} [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  {G₂ : C₂ ⥤ C₂'} [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  (τ : B ⋙ (Functor.whiskeringRight C₂ D D').obj F ⟶
    G₁ ⋙ B' ⋙ (Functor.whiskeringLeft C₂ C₂' D').obj G₂)

omit [HasExt.{w₂} C₂] [EnoughInjectives C₂] [HasExt.{w₅} C₂'] [∀ X, (B'.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [G₂.Additive] [PreservesFiniteLimits G₂]
  [PreservesFiniteColimits G₂] [Abelian C₂] [Abelian C₂'] in
/-- An exact functor commuting with the bifunctors carries `a ⊠ 1` to `G₁ a ⊠ 1`. -/
theorem left_compat {X X' : C₁} {p : ℕ} (a : Ext.{w₁} X X' p) (Y : C₂) :
    ((a.mapExactFunctor (B.flip.obj Y)).mapExactFunctor F).comp
        (Ext.mk₀ ((τ.app X').app Y)) (add_zero p) =
      (Ext.mk₀ ((τ.app X).app Y)).comp
        ((a.mapExactFunctor G₁).mapExactFunctor (B'.flip.obj (G₂.obj Y))) (zero_add p) :=
  mapExactFunctor_square (B.flip.obj Y) F G₁ (B'.flip.obj (G₂.obj Y))
    { app := fun Z => (τ.app Z).app Y
      naturality := fun _ _ f => congr_app (τ.naturality f) Y } a

omit [HasExt.{w₁} C₁] [EnoughInjectives C₁] [HasExt.{w₄} C₁'] [∀ Y, (B'.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] [G₁.Additive] [PreservesFiniteLimits G₁]
  [PreservesFiniteColimits G₁] [Abelian C₁] [Abelian C₁'] in
/-- An exact functor commuting with the bifunctors carries `1 ⊠ b` to `1 ⊠ G₂ b`. -/
theorem right_compat (X : C₁) {Y Y' : C₂} {q : ℕ} (b : Ext.{w₂} Y Y' q) :
    ((b.mapExactFunctor (B.obj X)).mapExactFunctor F).comp
        (Ext.mk₀ ((τ.app X).app Y')) (add_zero q) =
      (Ext.mk₀ ((τ.app X).app Y)).comp
        ((b.mapExactFunctor G₂).mapExactFunctor (B'.obj (G₁.obj X))) (zero_add q) :=
  mapExactFunctor_square (B.obj X) F G₂ (B'.obj (G₁.obj X)) (τ.app X) b

/-- An exact functor commuting with the bifunctors carries the product of two classes to the
product of their images. -/
theorem product_compat {X X' : C₁} {Y Y' : C₂} {p q n : ℕ} (hpq : p + q = n)
    (a : Ext.{w₁} X X' p) (b : Ext.{w₂} Y Y' q) :
    (((a.mapExactFunctor (B.flip.obj Y)).comp (b.mapExactFunctor (B.obj X')) hpq).mapExactFunctor
        F).comp (Ext.mk₀ ((τ.app X').app Y')) (add_zero n) =
      (Ext.mk₀ ((τ.app X).app Y)).comp
        (((a.mapExactFunctor G₁).mapExactFunctor (B'.flip.obj (G₂.obj Y))).comp
          ((b.mapExactFunctor G₂).mapExactFunctor (B'.obj (G₁.obj X'))) hpq) (zero_add n) := by
  rw [Ext.mapExactFunctor_comp, Ext.comp_assoc _ _ _ hpq (add_zero q) (by omega),
    right_compat B B' τ X' b, ← Ext.comp_assoc_of_second_deg_zero, left_compat B B' τ a Y,
    Ext.comp_assoc _ _ _ (zero_add p) hpq (by omega)]

end Bifunctor

section Associativity

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃]
  {P : Type u₄} [Category.{v₄} P] [Abelian P] {R : Type u₅} [Category.{v₅} R] [Abelian R]
  {D : Type u₆} [Category.{v₆} D] [Abelian D] [HasExt.{w₆} D]
  (B₁₂ : C₁ ⥤ C₂ ⥤ P) (BL : P ⥤ C₃ ⥤ D) (B₂₃ : C₂ ⥤ C₃ ⥤ R) (BR : C₁ ⥤ R ⥤ D)
  (α : bifunctorComp₁₂ B₁₂ BL ⟶ bifunctorComp₂₃ BR B₂₃)

section Left

variable [HasExt.{w₁} C₁] [EnoughInjectives C₁] [HasExt.{w₄} P]
  [∀ Y, (B₁₂.flip.obj Y).Additive] [∀ Y, PreservesFiniteLimits (B₁₂.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B₁₂.flip.obj Y)]
  [∀ Z, (BL.flip.obj Z).Additive] [∀ Z, PreservesFiniteLimits (BL.flip.obj Z)]
  [∀ Z, PreservesFiniteColimits (BL.flip.obj Z)]
  [∀ Q, (BR.flip.obj Q).Additive] [∀ Q, PreservesFiniteLimits (BR.flip.obj Q)]
  [∀ Q, PreservesFiniteColimits (BR.flip.obj Q)]

omit [Abelian C₂] [Abelian C₃] [Abelian R] in
/-- Associativity carries `(a ⊠ 1) ⊠ 1` to `a ⊠ 1`. -/
theorem assoc_left {X X' : C₁} {p : ℕ} (a : Ext.{w₁} X X' p) (Y : C₂) (Z : C₃) :
    ((a.mapExactFunctor (B₁₂.flip.obj Y)).mapExactFunctor (BL.flip.obj Z)).comp
        (Ext.mk₀ (((α.app X').app Y).app Z)) (add_zero p) =
      (Ext.mk₀ (((α.app X).app Y).app Z)).comp
        (a.mapExactFunctor (BR.flip.obj ((B₂₃.obj Y).obj Z))) (zero_add p) := by
  have := comp_preservesFiniteLimits (B₁₂.flip.obj Y) (BL.flip.obj Z)
  have := comp_preservesFiniteColimits (B₁₂.flip.obj Y) (BL.flip.obj Z)
  rw [← mapExactFunctor_comp_functor (B₁₂.flip.obj Y) (BL.flip.obj Z) a]
  exact ExtExternal.mapExactFunctor_naturality
    (F := B₁₂.flip.obj Y ⋙ BL.flip.obj Z) (G := BR.flip.obj ((B₂₃.obj Y).obj Z))
    { app := fun W => ((α.app W).app Y).app Z
      naturality := fun _ _ f => congr_app (congr_app (α.naturality f) Y) Z } a

end Left

section Middle

variable [HasExt.{w₂} C₂] [EnoughInjectives C₂] [HasExt.{w₄} P] [HasExt.{w₅} R]
  [∀ X, (B₁₂.obj X).Additive] [∀ X, PreservesFiniteLimits (B₁₂.obj X)]
  [∀ X, PreservesFiniteColimits (B₁₂.obj X)]
  [∀ Z, (BL.flip.obj Z).Additive] [∀ Z, PreservesFiniteLimits (BL.flip.obj Z)]
  [∀ Z, PreservesFiniteColimits (BL.flip.obj Z)]
  [∀ Z, (B₂₃.flip.obj Z).Additive] [∀ Z, PreservesFiniteLimits (B₂₃.flip.obj Z)]
  [∀ Z, PreservesFiniteColimits (B₂₃.flip.obj Z)]
  [∀ X, (BR.obj X).Additive] [∀ X, PreservesFiniteLimits (BR.obj X)]
  [∀ X, PreservesFiniteColimits (BR.obj X)]

omit [Abelian C₁] [Abelian C₃] in
/-- Associativity carries `(1 ⊠ b) ⊠ 1` to `1 ⊠ (b ⊠ 1)`. -/
theorem assoc_middle (X : C₁) {Y Y' : C₂} {q : ℕ} (b : Ext.{w₂} Y Y' q) (Z : C₃) :
    ((b.mapExactFunctor (B₁₂.obj X)).mapExactFunctor (BL.flip.obj Z)).comp
        (Ext.mk₀ (((α.app X).app Y').app Z)) (add_zero q) =
      (Ext.mk₀ (((α.app X).app Y).app Z)).comp
        ((b.mapExactFunctor (B₂₃.flip.obj Z)).mapExactFunctor (BR.obj X)) (zero_add q) :=
  mapExactFunctor_square (B₁₂.obj X) (BL.flip.obj Z) (B₂₃.flip.obj Z) (BR.obj X)
    { app := fun W => ((α.app X).app W).app Z
      naturality := fun _ _ g => congr_app ((α.app X).naturality g) Z } b

end Middle

section Right

variable [HasExt.{w₃} C₃] [EnoughInjectives C₃] [HasExt.{w₅} R]
  [∀ V, (BL.obj V).Additive] [∀ V, PreservesFiniteLimits (BL.obj V)]
  [∀ V, PreservesFiniteColimits (BL.obj V)]
  [∀ Y, (B₂₃.obj Y).Additive] [∀ Y, PreservesFiniteLimits (B₂₃.obj Y)]
  [∀ Y, PreservesFiniteColimits (B₂₃.obj Y)]
  [∀ X, (BR.obj X).Additive] [∀ X, PreservesFiniteLimits (BR.obj X)]
  [∀ X, PreservesFiniteColimits (BR.obj X)]

omit [Abelian C₁] [Abelian C₂] [Abelian P] in
/-- Associativity carries `1 ⊠ c` to `1 ⊠ (1 ⊠ c)`. -/
theorem assoc_right (X : C₁) (Y : C₂) {Z Z' : C₃} {r : ℕ} (c : Ext.{w₃} Z Z' r) :
    (c.mapExactFunctor (BL.obj ((B₁₂.obj X).obj Y))).comp
        (Ext.mk₀ (((α.app X).app Y).app Z')) (add_zero r) =
      (Ext.mk₀ (((α.app X).app Y).app Z)).comp
        ((c.mapExactFunctor (B₂₃.obj Y)).mapExactFunctor (BR.obj X)) (zero_add r) := by
  have := comp_preservesFiniteLimits (B₂₃.obj Y) (BR.obj X)
  have := comp_preservesFiniteColimits (B₂₃.obj Y) (BR.obj X)
  rw [← mapExactFunctor_comp_functor (B₂₃.obj Y) (BR.obj X) c]
  exact ExtExternal.mapExactFunctor_naturality
    (F := BL.obj ((B₁₂.obj X).obj Y)) (G := B₂₃.obj Y ⋙ BR.obj X) ((α.app X).app Y) c

end Right

end Associativity

end LanglandsSatake.ExtAction
