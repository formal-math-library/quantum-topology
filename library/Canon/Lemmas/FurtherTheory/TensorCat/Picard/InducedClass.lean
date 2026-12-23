/-
Monoidal groupoids of bimodule categories whose tensor product is the relative product.
-/
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Tensor products that present the relative product of bimodule categories

A category with a faithful functor to the bimodule categories over `C` and the classes of their
equivalences is monoidal as soon as its tensor product, associator and unitors are those of the
relative product: all of them are determined by universal properties.

* `FurtherTheory.InducedClass.Induces`: the class induced by two classes, which is unique.
* `FurtherTheory.InducedClass.exists_monoidalCategory`: the laws of a monoidal category.
-/

noncomputable section

namespace FurtherTheory.InducedClass

open TensorCat TensorCat.FinBimodCat TensorCat.EquivClassCat CategoryTheory MonoidalCategory

universe u v₁ u₁

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}
  {M M' M'' N N' N'' P P' P'' : EquivClassCat C C}

/-- The class `h` is the one that the classes `f` and `g` induce between two composites. -/
def Induces (c : Composite M.as N.as P.as) (c' : Composite M'.as N'.as P'.as) (f : M ⟶ M')
    (g : N ⟶ N') (h : P ⟶ P') : Prop :=
  c.IsInduced c' (rep f) (rep g) (rep h)

variable {c : Composite M.as N.as P.as} {c' : Composite M'.as N'.as P'.as}
  {c'' : Composite M''.as N''.as P''.as} {f : M ⟶ M'} {g : N ⟶ N'} {h h' : P ⟶ P'}
  {f' : M' ⟶ M''} {g' : N' ⟶ N''} {j : P' ⟶ P''}

/-- The induced class is unique. -/
theorem Induces.unique {f₂ : M ⟶ M'} {g₂ : N ⟶ N'} (hh : Induces c c' f g h)
    (hh' : Induces c c' f₂ g₂ h') (hf : f = f₂) (hg : g = g₂) : h = h' := by
  subst hf hg
  exact hom_ext (hh.iso_of_iso hh' (Iso.refl _) (Iso.refl _))

/-- Induced classes compose. -/
theorem Induces.comp (hh : Induces c c' f g h) (hj : Induces c' c'' f' g' j) :
    Induces c c'' (f ≫ f') (g ≫ g') (h ≫ j) := by
  obtain ⟨e₁⟩ := rep_comp f f'
  obtain ⟨e₂⟩ := rep_comp g g'
  obtain ⟨e₃⟩ := rep_comp h j
  exact IsInducedFunctor.of_iso e₃.symm (IsInducedFunctor.congr c''.isBimoduleBalanced e₁.symm
    e₂.symm (IsInducedFunctor.comp hh hj))

/-- The class of an induced equivalence is induced by the classes. -/
theorem Induces.of_isInduced {F : M.as ⟶ M'.as} {G : N.as ⟶ N'.as} {H : P.as ⟶ P'.as}
    (hF : F.toFunctor.IsEquivalence) (hG : G.toFunctor.IsEquivalence)
    (hH : H.toFunctor.IsEquivalence) (hh : c.IsInduced c' F G H) :
    Induces c c' (homMk F hF) (homMk G hG) (homMk H hH) := by
  obtain ⟨e₁⟩ := rep_homMk F hF
  obtain ⟨e₂⟩ := rep_homMk G hG
  obtain ⟨e₃⟩ := rep_homMk H hH
  exact IsInducedFunctor.of_iso e₃.symm (IsInducedFunctor.congr c'.isBimoduleBalanced e₁.symm
    e₂.symm hh)

variable (c c' f g) in
/-- Two classes induce one between composites. -/
theorem exists_induces : ∃ h : P ⟶ P', Induces c c' f g h := by
  obtain ⟨H, hH, hE⟩ := c.exists_isInduced_isEquivalence c' (rep f) (rep g)
    (Class.rep_isEquivalence f) (Class.rep_isEquivalence g)
  obtain ⟨e⟩ := rep_homMk (M := P) (N := P') H hE
  exact ⟨homMk H hE, IsInducedFunctor.of_iso e.symm hH⟩

/-- Associativity classes are natural in the composites. -/
theorem comp_associator {K K' Q Q' X X' Y Y' : EquivClassCat C C} {cX : Composite P.as K.as X.as}
    {cQ : Composite N.as K.as Q.as} {cY : Composite M.as Q.as Y.as}
    {cX' : Composite P'.as K'.as X'.as} {cQ' : Composite N'.as K'.as Q'.as}
    {cY' : Composite M'.as Q'.as Y'.as} {a : X ⟶ Y} {a' : X' ⟶ Y'}
    (ha : Composite.IsAssociator c cX cQ cY (rep a))
    (ha' : Composite.IsAssociator c' cX' cQ' cY' (rep a')) {l : K ⟶ K'} {q : Q ⟶ Q'} {x : X ⟶ X'}
    {y : Y ⟶ Y'} (hh : Induces c c' f g h) (hx : Induces cX cX' h l x) (hq : Induces cQ cQ' g l q)
    (hy : Induces cY cY' f q y) : x ≫ a' = a ≫ y := by
  obtain ⟨e₁⟩ := rep_comp x a'
  obtain ⟨e₂⟩ := rep_comp a y
  obtain ⟨e⟩ := Composite.IsAssociator.nonempty_iso_comp ha ha' hh hx hq hy
  exact hom_ext ⟨e₁ ≪≫ e ≪≫ e₂.symm⟩

/-- The left unitor is induced by identities. -/
theorem induces_leftUnitor (M : EquivClassCat C C) :
    Induces (P' := M) (prod (𝟙_ (EquivClassCat C C)) M) (Composite.leftUnit M.as)
      (𝟙 (𝟙_ (EquivClassCat C C))) (𝟙 M) (λ_ M).hom := by
  obtain ⟨e₁⟩ := rep_id (𝟙_ (EquivClassCat C C))
  obtain ⟨e₂⟩ := rep_id M
  exact IsInducedFunctor.congr (Composite.leftUnit M.as).isBimoduleBalanced e₁.symm e₂.symm
    (isInduced_rep_leftUnitor M)

/-- The right unitor is induced by identities. -/
theorem induces_rightUnitor (M : EquivClassCat C C) :
    Induces (P' := M) (prod M (𝟙_ (EquivClassCat C C))) (Composite.rightUnit M.as)
      (𝟙 M) (𝟙 (𝟙_ (EquivClassCat C C))) (ρ_ M).hom := by
  obtain ⟨e₁⟩ := rep_id (𝟙_ (EquivClassCat C C))
  obtain ⟨e₂⟩ := rep_id M
  exact IsInducedFunctor.congr (Composite.rightUnit M.as).isBimoduleBalanced e₂.symm e₁.symm
    (isInduced_rep_rightUnitor M)

/-- The class of a composite is the composite of the classes. -/
theorem homMk_comp {F : M.as ⟶ M'.as} {G : M'.as ⟶ M''.as} (hF : F.toFunctor.IsEquivalence)
    (hG : G.toFunctor.IsEquivalence) (hFG : (F ≫ G).toFunctor.IsEquivalence) :
    homMk (M := M) (N := M'') (F ≫ G) hFG = homMk F hF ≫ homMk G hG := by
  obtain ⟨e₁⟩ := rep_homMk (M := M) (N := M'') (F ≫ G) hFG
  obtain ⟨e₂⟩ := rep_comp (homMk F hF) (homMk G hG)
  obtain ⟨e₃⟩ := rep_homMk F hF
  obtain ⟨e₄⟩ := rep_homMk G hG
  exact hom_ext ⟨e₁ ≪≫ (Bicategory.whiskerRightIso e₃ _ ≪≫ Bicategory.whiskerLeftIso _ e₄).symm ≪≫
    e₂.symm⟩

section Monoidal

variable {D : Type u₁} [Category.{v₁} D] [s : MonoidalCategoryStruct D]

/-- **A tensor product that presents the relative product of bimodule categories satisfies the
laws of a monoidal category.** -/
theorem exists_monoidalCategory (Φ : D ⥤ EquivClassCat C C) [Φ.Faithful]
    (pres : ∀ X Y : D, Composite (Φ.obj X).as (Φ.obj Y).as (Φ.obj (X ⊗ Y)).as)
    (hT : ∀ {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y'),
      Induces (pres X Y) (pres X' Y') (Φ.map f) (Φ.map g) (Φ.map (f ⊗ₘ g)))
    (hL : ∀ (X : D) {Y Y' : D} (g : Y ⟶ Y'), X ◁ g = 𝟙 X ⊗ₘ g)
    (hR : ∀ {X X' : D} (f : X ⟶ X') (Y : D), f ▷ Y = f ⊗ₘ 𝟙 Y)
    (hA : ∀ X Y Z : D, Composite.IsAssociator (pres X Y) (pres (X ⊗ Y) Z) (pres Y Z)
      (pres X (Y ⊗ Z)) (rep (Φ.map (α_ X Y Z).hom)))
    (U : Φ.obj (𝟙_ D) ≅ 𝟙_ (EquivClassCat C C))
    (hl : ∀ X : D, Induces (pres (𝟙_ D) X) (Composite.leftUnit (Φ.obj X).as)
      (P' := Φ.obj X) U.hom (𝟙 (Φ.obj X)) (Φ.map (λ_ X).hom))
    (hr : ∀ X : D, Induces (pres X (𝟙_ D)) (Composite.rightUnit (Φ.obj X).as)
      (P' := Φ.obj X) (𝟙 (Φ.obj X)) U.hom (Φ.map (ρ_ X).hom)) :
    ∃ m : MonoidalCategory D, m.toMonoidalCategoryStruct = s := by
  have hμ : ∀ X Y : D, ∃ h : Φ.obj X ⊗ Φ.obj Y ⟶ Φ.obj (X ⊗ Y),
      Induces (prod (Φ.obj X) (Φ.obj Y)) (pres X Y) (𝟙 _) (𝟙 _) h := fun X Y =>
    exists_induces _ _ _ _
  choose μ hμ using hμ
  have hT' : ∀ {X X' Y Y' : EquivClassCat C C} (f : X ⟶ X') (g : Y ⟶ Y'),
      Induces (prod X Y) (prod X' Y') f g (f ⊗ₘ g) := fun f g => isInduced_rep_tensorHom f g
  have key : ∀ {X₁ Y₁ X₂ Y₂ : D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      μ X₁ X₂ ≫ Φ.map (f ⊗ₘ g) = (Φ.map f ⊗ₘ Φ.map g) ≫ μ Y₁ Y₂ := fun f g =>
    ((hμ _ _).comp (hT f g)).unique ((hT' (Φ.map f) (Φ.map g)).comp (hμ _ _))
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine ⟨Monoidal.induced Φ
    { μIso := fun X Y => asIso (μ X Y)
      εIso := U.symm
      whiskerLeft_eq := fun X {Y₁ Y₂} f => ?_
      whiskerRight_eq := fun {X₁ X₂} f Y => ?_
      tensorHom_eq := fun f g => (Iso.eq_inv_comp _).2 (key f g)
      associator_eq := fun X Y Z => ?_
      leftUnitor_eq := fun X => ?_
      rightUnitor_eq := fun X => ?_ }, rfl⟩
  · rw [hL, Iso.eq_inv_comp]
    exact (key _ _).trans (by rw [CategoryTheory.Functor.map_id, id_tensorHom]; rfl)
  · rw [hR, Iso.eq_inv_comp]
    exact (key _ _).trans (by rw [CategoryTheory.Functor.map_id, tensorHom_id]; rfl)
  · have hx := (hT' (μ X Y) (𝟙 (Φ.obj Z))).comp (hμ (X ⊗ Y) Z)
    have hy := (hT' (𝟙 (Φ.obj X)) (μ Y Z)).comp (hμ X (Y ⊗ Z))
    rw [Category.comp_id, Category.comp_id] at hx hy
    have h := comp_associator (isAssociator_rep_associator (Φ.obj X) (Φ.obj Y) (Φ.obj Z))
      (hA X Y Z) (hμ X Y) hx (hμ Y Z) hy
    have e : Φ.map (α_ X Y Z).hom = inv (μ (X ⊗ Y) Z) ≫ inv (μ X Y ⊗ₘ 𝟙 (Φ.obj Z)) ≫
        (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ (𝟙 (Φ.obj X) ⊗ₘ μ Y Z) ≫ μ X (Y ⊗ Z) := by
      rw [IsIso.eq_inv_comp, IsIso.eq_inv_comp, ← Category.assoc]
      exact h
    rw [e]
    simp
  · have e : Φ.map (λ_ X).hom =
        inv (μ (𝟙_ D) X) ≫ (U.hom ⊗ₘ 𝟙 (Φ.obj X)) ≫ (λ_ (Φ.obj X)).hom := by
      rw [IsIso.eq_inv_comp]
      exact ((hμ (𝟙_ D) X).comp (hl X)).unique
        ((hT' U.hom (𝟙 (Φ.obj X))).comp (induces_leftUnitor (Φ.obj X)))
        ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
    rw [e]
    simp
  · have e : Φ.map (ρ_ X).hom =
        inv (μ X (𝟙_ D)) ≫ (𝟙 (Φ.obj X) ⊗ₘ U.hom) ≫ (ρ_ (Φ.obj X)).hom := by
      rw [IsIso.eq_inv_comp]
      exact ((hμ X (𝟙_ D)).comp (hr X)).unique
        ((hT' (𝟙 (Φ.obj X)) U.hom).comp (induces_rightUnitor (Φ.obj X))) rfl
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    rw [e]
    simp

/-- The monoidal category of a tensor product whose laws hold. -/
@[instance_reducible]
def monoidalCategoryOfExists (h : ∃ m : MonoidalCategory D, m.toMonoidalCategoryStruct = s) :
    MonoidalCategory D where
  tensorHom_def := by obtain ⟨m, rfl⟩ := h; exact m.tensorHom_def
  id_tensorHom_id := by obtain ⟨m, rfl⟩ := h; exact m.id_tensorHom_id
  tensorHom_comp_tensorHom := by obtain ⟨m, rfl⟩ := h; exact m.tensorHom_comp_tensorHom
  whiskerLeft_id := by obtain ⟨m, rfl⟩ := h; exact m.whiskerLeft_id
  id_whiskerRight := by obtain ⟨m, rfl⟩ := h; exact m.id_whiskerRight
  associator_naturality := by obtain ⟨m, rfl⟩ := h; exact m.associator_naturality
  leftUnitor_naturality := by obtain ⟨m, rfl⟩ := h; exact m.leftUnitor_naturality
  rightUnitor_naturality := by obtain ⟨m, rfl⟩ := h; exact m.rightUnitor_naturality
  pentagon := by obtain ⟨m, rfl⟩ := h; exact m.pentagon
  triangle := by obtain ⟨m, rfl⟩ := h; exact m.triangle

end Monoidal

end FurtherTheory.InducedClass

end
