/-
The dual of a bimodule object is a bimodule object over a double dual.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of bimodule objects

Let `(M, M')` be an exact pairing. A right action of `B` on `M` corresponds, through mates, to a
coaction `M' ⟶ B' ⊗ M'` of a dual `B'` of `B`, and so to a left action of a dual `B''` of `B'`
on `M'`; a left action of `A` on `M` corresponds to a coaction `M' ⟶ M' ⊗ A'`, and so to a
right action of `A` on `M'`. When the multiplication and the unit of `B''` are the mates of the
mates of those of `B` (`FurtherTheory.DualBimodule.IsDoubleDual`) the laws of a bimodule
correspond too, so that duality is a contravariant equivalence of bimodule categories.

## Main results

* `FurtherTheory.DualBimodule.isEquivalence_dual`: `M ↦ M'` is an equivalence
  `(Bimod A B)ᵒᵖ ⥤ Bimod B'' A`.
* `FurtherTheory.DualBimodule.isEquivalence_undual`: so is `M' ↦ M` in the other direction.
-/

universe v u

namespace FurtherTheory.DualBimodule

open CategoryTheory MonoidalCategory ExactPairing Opposite

open scoped MonObj

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For exact pairings, a morphism between the left partners is the same as one between the
right partners, its mate. -/
def mateEquiv (X₁ Y₁ X₂ Y₂ : C) [p₁ : ExactPairing X₁ Y₁] [p₂ : ExactPairing X₂ Y₂] :
    (X₁ ⟶ X₂) ≃ (Y₂ ⟶ Y₁) where
  toFun f := @rightAdjointMate C _ _ X₁ X₂ ⟨Y₁⟩ ⟨Y₂⟩ f
  invFun g := @leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g
  left_inv f := AreMates.ext (@areMates_leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ _)
    (@areMates_rightAdjointMate C _ _ X₁ X₂ ⟨Y₁⟩ ⟨Y₂⟩ f) rfl
  right_inv g := AreMates.ext_right (@areMates_rightAdjointMate C _ _ X₁ X₂ ⟨Y₁⟩ ⟨Y₂⟩ _)
    (@areMates_leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g) rfl

/-- A morphism and its image under `mateEquiv` are mates. -/
theorem areMates_mateEquiv {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    (f : X₁ ⟶ X₂) : AreMates f (mateEquiv X₁ Y₁ X₂ Y₂ f) :=
  @areMates_rightAdjointMate C _ _ X₁ X₂ ⟨Y₁⟩ ⟨Y₂⟩ f

/-- A morphism and its image under the inverse of `mateEquiv` are mates. -/
theorem areMates_mateEquiv_symm {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    (g : Y₂ ⟶ Y₁) : AreMates ((mateEquiv X₁ Y₁ X₂ Y₂).symm g) g :=
  @areMates_leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g

/-- Two equations between mates are equivalent. -/
theorem mates_iff {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] {f f' : X₁ ⟶ X₂}
    {g g' : Y₂ ⟶ Y₁} (h : AreMates f g) (h' : AreMates f' g') : f = f' ↔ g = g' :=
  ⟨h.ext_right h', h.ext h'⟩

/-! ### The two transpositions -/

/-- The transpose `Q' ⊗ N ⟶ Z` of a morphism `N ⟶ Q ⊗ Z`. -/
abbrev lact (Q Q' : C) [ExactPairing Q Q'] {N Z : C} (h : N ⟶ Q ⊗ Z) : Q' ⊗ N ⟶ Z :=
  (tensorLeftHomEquiv N Q Q' Z).symm h

/-- The transpose `N ⊗ P ⟶ Z` of a morphism `N ⟶ Z ⊗ P'`. -/
abbrev ract (P P' : C) [ExactPairing P P'] {N Z : C} (g : N ⟶ Z ⊗ P') : N ⊗ P ⟶ Z :=
  (tensorRightHomEquiv N P P' Z).symm g

/-- The left transpose is the morphism whiskered by the dual, followed by the evaluation. -/
theorem lact_eq (Q Q' : C) [ExactPairing Q Q'] {N Z : C} (h : N ⟶ Q ⊗ Z) :
    lact Q Q' h = Q' ◁ h ≫ (α_ Q' Q Z).inv ≫ ε_ Q Q' ▷ Z ≫ (λ_ Z).hom := rfl

/-- The right transpose is the morphism whiskered by the dual, followed by the evaluation. -/
theorem ract_eq (P P' : C) [ExactPairing P P'] {N Z : C} (g : N ⟶ Z ⊗ P') :
    ract P P' g = g ▷ P ≫ (α_ Z P' P).hom ≫ Z ◁ ε_ P P' ≫ (ρ_ Z).hom := rfl

variable {P P' Q Q' N X Z : C} [ExactPairing P P'] [ExactPairing Q Q']

/-- Morphisms with equal left transposes are equal. -/
theorem lact_inj {h h' : N ⟶ Q ⊗ Z} : lact Q Q' h = lact Q Q' h' ↔ h = h' :=
  Equiv.apply_eq_iff_eq _

/-- Morphisms with equal right transposes are equal. -/
theorem ract_inj {g g' : N ⟶ Z ⊗ P'} : ract P P' g = ract P P' g' ↔ g = g' :=
  Equiv.apply_eq_iff_eq _

/-- Left transposition is natural in the target. -/
theorem lact_comp (h : N ⟶ Q ⊗ Z) (f : Z ⟶ X) :
    lact Q Q' (h ≫ Q ◁ f) = lact Q Q' h ≫ f := by
  simp only [lact_eq]
  calc _ = 𝟙 _ ⊗≫ Q' ◁ h ⊗≫ ((Q' ⊗ Q) ◁ f ≫ ε_ Q Q' ▷ X) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Right transposition is natural in the target. -/
theorem ract_comp (g : N ⟶ Z ⊗ P') (f : Z ⟶ X) :
    ract P P' (g ≫ f ▷ P') = ract P P' g ≫ f := by
  simp only [ract_eq]
  calc _ = 𝟙 _ ⊗≫ g ▷ P ⊗≫ (f ▷ (P' ⊗ P) ≫ X ◁ ε_ P P') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Transposition carries a morphism to its mate, on the left. -/
theorem lact_mate {f : P ⟶ Q} {g : Q' ⟶ P'} (hfg : AreMates f g) (h : N ⟶ P ⊗ Z) :
    lact Q Q' (h ≫ f ▷ Z) = g ▷ N ≫ lact P P' h := by
  simp only [lact_eq]
  calc _ = 𝟙 _ ⊗≫ Q' ◁ h ⊗≫ (Q' ◁ f ≫ ε_ Q Q') ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Q' ◁ h ≫ g ▷ (P ⊗ Z)) ⊗≫ ε_ P P' ▷ Z ⊗≫ 𝟙 _ := by rw [hfg]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Transposition carries a morphism to its mate, on the right. -/
theorem ract_mate {f : P ⟶ Q} {f' : Q' ⟶ P'} (hfg : AreMates f f') (g : N ⟶ Z ⊗ Q') :
    ract P P' (g ≫ Z ◁ f') = N ◁ f ≫ ract Q Q' g := by
  simp only [ract_eq]
  calc _ = 𝟙 _ ⊗≫ g ▷ P ⊗≫ Z ◁ (f' ▷ P ≫ ε_ P P') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (g ▷ P ≫ (Z ⊗ Q') ◁ f) ⊗≫ Z ◁ ε_ Q Q' ⊗≫ 𝟙 _ := by rw [← hfg]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Transposition along a tensor product of pairings is transposition along each, on the left. -/
theorem lact_tensor (h : N ⟶ P ⊗ X) (h' : X ⟶ Q ⊗ Z) :
    lact (P ⊗ Q) (Q' ⊗ P') (h ≫ P ◁ h' ≫ (α_ P Q Z).inv) =
      (α_ Q' P' N).hom ≫ Q' ◁ lact P P' h ≫ lact Q Q' h' := by
  simp only [lact_eq, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ Q' ◁ (P' ◁ h) ⊗≫ Q' ◁ ((P' ⊗ P) ◁ h' ≫ ε_ P P' ▷ (Q ⊗ Z)) ⊗≫
        ε_ Q Q' ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Transposition along a tensor product of pairings is transposition along each, on the
right. -/
theorem ract_tensor (g : N ⟶ X ⊗ P') (g' : X ⟶ Z ⊗ Q') :
    ract (P ⊗ Q) (Q' ⊗ P') (g ≫ g' ▷ P' ≫ (α_ Z Q' P').hom) =
      (α_ N P Q).inv ≫ ract P P' g ▷ Q ≫ ract Q Q' g' := by
  simp only [ract_eq, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ g ▷ P ▷ Q ⊗≫ (g' ▷ (P' ⊗ P) ≫ (Z ⊗ Q') ◁ ε_ P P') ▷ Q ⊗≫
        Z ◁ ε_ Q Q' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Transposition along the unit pairing, on the left. -/
theorem lact_unit : lact (𝟙_ C) (𝟙_ C) (λ_ N).inv = (λ_ N).hom := by
  rw [lact_eq, show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom from rfl]
  monoidal

/-- Transposition along the unit pairing, on the right. -/
theorem ract_unit : ract (𝟙_ C) (𝟙_ C) (ρ_ N).inv = (ρ_ N).hom := by
  rw [ract_eq, show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom from rfl]
  monoidal

/-- The two composites of a left and a right transpose agree exactly when the two composites of
the coactions do. -/
theorem middle_iff (h : N ⟶ Q ⊗ N) (g : N ⟶ N ⊗ P') :
    (lact Q Q' h ▷ P ≫ ract P P' g = (α_ Q' N P).hom ≫ Q' ◁ ract P P' g ≫ lact Q Q' h) ↔
      h ≫ Q ◁ g = g ≫ h ▷ P' ≫ (α_ Q N P').hom := by
  have e₁ : lact Q Q' h ▷ P ≫ ract P P' g = ract P P' (lact Q Q' (h ≫ Q ◁ g)) := by
    rw [lact_comp]
    simp only [ract_eq, comp_whiskerRight, Category.assoc]
  have e₂ : (α_ Q' N P).hom ≫ Q' ◁ ract P P' g ≫ lact Q Q' h =
      ract P P' (lact Q Q' (g ≫ h ▷ P' ≫ (α_ Q N P').hom)) := by
    simp only [ract_eq, lact_eq]
    calc _ = 𝟙 _ ⊗≫ Q' ◁ g ▷ P ⊗≫ Q' ◁ (N ◁ ε_ P P' ≫ h ▷ 𝟙_ C) ⊗≫
          ε_ Q Q' ▷ N ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Q' ◁ g ▷ P ⊗≫ Q' ◁ h ▷ (P' ⊗ P) ⊗≫
          ((Q' ⊗ Q) ◁ (N ◁ ε_ P P') ≫ ε_ Q Q' ▷ (N ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [e₁, e₂, ract_inj, lact_inj]

/-! ### The dual of a bimodule -/

variable {A B B'' : Mon C} {A' B' : C} [ExactPairing A.X A'] [ExactPairing B.X B']
  [ExactPairing B' B''.X]

/-- The monoid `B''` is the double dual of the monoid `B` along the pairings `(B, B')` and
`(B', B'')`: its multiplication and its unit are mates of mates of those of `B`. -/
structure IsDoubleDual (B B'' : Mon C) (B' : C) [ExactPairing B.X B'] [ExactPairing B' B''.X] :
    Prop where
  mul : ∃ Δ : B' ⟶ B' ⊗ B', AreMates μ[B.X] Δ ∧ AreMates Δ μ[B''.X]
  one : ∃ e : B' ⟶ 𝟙_ C, AreMates η[B.X] e ∧ AreMates e η[B''.X]

variable {M M' : C} [ExactPairing M M'] {actR : M ⊗ B.X ⟶ M} {h : M' ⟶ B' ⊗ M'}
  {actL : A.X ⊗ M ⟶ M} {g : M' ⟶ M' ⊗ A'}

/-- A right action is unital exactly when the left action on the dual is. -/
theorem right_one_iff (hB : IsDoubleDual B B'' B') (hr : AreMates actR h) :
    M ◁ η[B.X] ≫ actR = (ρ_ M).hom ↔
      η[B''.X] ▷ M' ≫ lact B' B''.X h = (λ_ M').hom := by
  obtain ⟨e, he, he'⟩ := hB.one
  rw [mates_iff (he.whiskerLeft.comp hr) areMates_rightUnitor, ← lact_mate he', ← lact_unit,
    lact_inj]

/-- A right action is associative exactly when the left action on the dual is. -/
theorem right_assoc_iff (hB : IsDoubleDual B B'' B') (hr : AreMates actR h) :
    M ◁ μ[B.X] ≫ actR = (α_ M B.X B.X).inv ≫ actR ▷ B.X ≫ actR ↔
      μ[B''.X] ▷ M' ≫ lact B' B''.X h =
        (α_ B''.X B''.X M').hom ≫ B''.X ◁ lact B' B''.X h ≫ lact B' B''.X h := by
  obtain ⟨Δ, hΔ, hΔ'⟩ := hB.mul
  rw [mates_iff (hΔ.whiskerLeft.comp hr)
      ((AreMates.inv (f := α_ M B.X B.X) (g := α_ B' B' M') areMates_associator).comp
        (hr.whiskerRight.comp hr)),
    ← lact_mate hΔ', ← lact_tensor, lact_inj]
  simp only [Category.assoc]

/-- A left action is unital exactly when the right action on the dual is. -/
theorem left_one_iff (hl : AreMates actL g) :
    η[A.X] ▷ M ≫ actL = (λ_ M).hom ↔ M' ◁ η[A.X] ≫ ract A.X A' g = (ρ_ M').hom := by
  have he := areMates_mateEquiv (X₁ := 𝟙_ C) (Y₁ := 𝟙_ C) (X₂ := A.X) (Y₂ := A') η[A.X]
  rw [mates_iff (he.whiskerRight.comp hl) areMates_leftUnitor, ← ract_mate he, ← ract_unit,
    ract_inj]

/-- A left action is associative exactly when the right action on the dual is. -/
theorem left_assoc_iff (hl : AreMates actL g) :
    μ[A.X] ▷ M ≫ actL = (α_ A.X A.X M).hom ≫ A.X ◁ actL ≫ actL ↔
      M' ◁ μ[A.X] ≫ ract A.X A' g =
        (α_ M' A.X A.X).inv ≫ ract A.X A' g ▷ A.X ≫ ract A.X A' g := by
  have hm := areMates_mateEquiv (X₁ := A.X ⊗ A.X) (Y₁ := A' ⊗ A') (X₂ := A.X) (Y₂ := A') μ[A.X]
  rw [mates_iff (hm.whiskerRight.comp hl)
      (areMates_associator.comp (hl.whiskerLeft.comp hl)),
    ← ract_mate hm, ← ract_tensor, ract_inj]
  simp only [Category.assoc]

/-- The two actions commute exactly when those on the dual do. -/
theorem middle_assoc_iff (hl : AreMates actL g) (hr : AreMates actR h) :
    actL ▷ B.X ≫ actR = (α_ A.X M B.X).hom ≫ A.X ◁ actR ≫ actL ↔
      lact B' B''.X h ▷ A.X ≫ ract A.X A' g =
        (α_ B''.X M' A.X).hom ≫ B''.X ◁ ract A.X A' g ≫ lact B' B''.X h := by
  rw [mates_iff (hl.whiskerRight.comp hr)
      (areMates_associator.comp (hr.whiskerLeft.comp hl)), middle_iff]
  simp only [Category.assoc]

/-- The left action of `B''` on a dual of `M` that a right action of `B` on `M` gives. -/
abbrev leftOnDual (B'' : Mon C) [ExactPairing B' B''.X] (M' : C) [ExactPairing M M']
    (actR : M ⊗ B.X ⟶ M) : B''.X ⊗ M' ⟶ M' :=
  lact B' B''.X (mateEquiv (M ⊗ B.X) (B' ⊗ M') M M' actR)

/-- The right action of `A` on a dual of `M` that a left action of `A` on `M` gives. -/
abbrev rightOnDual (A' : C) [ExactPairing A.X A'] (M' : C) [ExactPairing M M']
    (actL : A.X ⊗ M ⟶ M) : M' ⊗ A.X ⟶ M' :=
  ract A.X A' (mateEquiv (A.X ⊗ M) (M' ⊗ A') M M' actL)

/-- The left action on the dual of the right action with coaction `h` is the transpose of `h`. -/
theorem leftOnDual_symm (h : M' ⟶ B' ⊗ M') :
    leftOnDual (B' := B') B'' M' ((mateEquiv (M ⊗ B.X) (B' ⊗ M') M M').symm h) =
      lact B' B''.X h := by
  rw [leftOnDual, Equiv.apply_symm_apply]

/-- The right action on the dual of the left action with coaction `g` is the transpose of `g`. -/
theorem rightOnDual_symm (g : M' ⟶ M' ⊗ A') :
    rightOnDual A' M' ((mateEquiv (A.X ⊗ M) (M' ⊗ A') M M').symm g) = ract A.X A' g := by
  rw [rightOnDual, Equiv.apply_symm_apply]

variable (A' B') in
/-- The dual `M'` of an `A`-`B`-bimodule `M` as a `B''`-`A`-bimodule. -/
def dualBimod (hB : IsDoubleDual B B'' B') (M : Bimod A B) (M' : C) [ExactPairing M.X M'] :
    Bimod B'' A where
  X := M'
  actLeft := leftOnDual (B' := B') B'' M' M.actRight
  one_actLeft := (right_one_iff hB (areMates_mateEquiv _)).1 M.actRight_one
  left_assoc := (right_assoc_iff hB (areMates_mateEquiv _)).1 M.right_assoc
  actRight := rightOnDual A' M' M.actLeft
  actRight_one := (left_one_iff (areMates_mateEquiv _)).1 M.one_actLeft
  right_assoc := (left_assoc_iff (areMates_mateEquiv _)).1 M.left_assoc
  middle_assoc := (middle_assoc_iff (areMates_mateEquiv _) (areMates_mateEquiv _)).1 M.middle_assoc

variable (A' B') in
/-- A left partner `M` of a `B''`-`A`-bimodule `N` as an `A`-`B`-bimodule. -/
def undualBimod (hB : IsDoubleDual B B'' B') (N : Bimod B'' A) (M : C) [ExactPairing M N.X] :
    Bimod A B :=
  let h := tensorLeftHomEquiv N.X B' B''.X N.X N.actLeft
  let g := tensorRightHomEquiv N.X A.X A' N.X N.actRight
  have hh : lact B' B''.X h = N.actLeft := Equiv.symm_apply_apply _ _
  have hg : ract A.X A' g = N.actRight := Equiv.symm_apply_apply _ _
  { X := M
    actLeft := (mateEquiv (A.X ⊗ M) (N.X ⊗ A') M N.X).symm g
    one_actLeft := (left_one_iff (areMates_mateEquiv_symm g)).2 (by rw [hg]; exact N.actRight_one)
    left_assoc := (left_assoc_iff (areMates_mateEquiv_symm g)).2 (by rw [hg]; exact N.right_assoc)
    actRight := (mateEquiv (M ⊗ B.X) (B' ⊗ N.X) M N.X).symm h
    actRight_one :=
      (right_one_iff hB (areMates_mateEquiv_symm h)).2 (by rw [hh]; exact N.one_actLeft)
    right_assoc :=
      (right_assoc_iff hB (areMates_mateEquiv_symm h)).2 (by rw [hh]; exact N.left_assoc)
    middle_assoc :=
      (middle_assoc_iff (areMates_mateEquiv_symm g) (areMates_mateEquiv_symm h)).2
        (by rw [hh, hg]; exact N.middle_assoc) }

/-- A morphism of the underlying objects commutes with the right actions exactly when its mate
commutes with the left actions on the duals. -/
theorem hom_right_iff {M₁ M₁' M₂ M₂' : C} [ExactPairing M₁ M₁'] [ExactPairing M₂ M₂']
    {r₁ : M₁ ⊗ B.X ⟶ M₁} {r₂ : M₂ ⊗ B.X ⟶ M₂} {f : M₁ ⟶ M₂} {f' : M₂' ⟶ M₁'}
    (hf : AreMates f f') :
    r₁ ≫ f = f ▷ B.X ≫ r₂ ↔
      leftOnDual (B' := B') B'' M₂' r₂ ≫ f' =
        B''.X ◁ f' ≫ leftOnDual (B' := B') B'' M₁' r₁ := by
  rw [mates_iff ((areMates_mateEquiv (Y₁ := B' ⊗ M₁') (Y₂ := M₁') r₁).comp hf)
      (hf.whiskerRight.comp (areMates_mateEquiv (Y₁ := B' ⊗ M₂') (Y₂ := M₂') r₂)),
    leftOnDual, leftOnDual, ← lact_comp, ← tensorLeftHomEquiv_symm_naturality, lact_inj]
  exact eq_comm

/-- A morphism of the underlying objects commutes with the left actions exactly when its mate
commutes with the right actions on the duals. -/
theorem hom_left_iff {M₁ M₁' M₂ M₂' : C} [ExactPairing M₁ M₁'] [ExactPairing M₂ M₂']
    {l₁ : A.X ⊗ M₁ ⟶ M₁} {l₂ : A.X ⊗ M₂ ⟶ M₂} {f : M₁ ⟶ M₂} {f' : M₂' ⟶ M₁'}
    (hf : AreMates f f') :
    l₁ ≫ f = A.X ◁ f ≫ l₂ ↔
      rightOnDual A' M₂' l₂ ≫ f' = f' ▷ A.X ≫ rightOnDual A' M₁' l₁ := by
  rw [mates_iff ((areMates_mateEquiv (Y₁ := M₁' ⊗ A') (Y₂ := M₁') l₁).comp hf)
      (hf.whiskerLeft.comp (areMates_mateEquiv (Y₁ := M₂' ⊗ A') (Y₂ := M₂') l₂)),
    rightOnDual, rightOnDual, ← ract_comp, ← tensorRightHomEquiv_symm_naturality, ract_inj]
  exact eq_comm

/-- The left action on `M' ⊗ P'` that the right action of `B` on `P ⊗ M` gives is the one on
`M'`, whiskered by `P'`. -/
theorem leftOnDual_whiskerLeft {R R' : C} [ExactPairing R R'] (r : M ⊗ B.X ⟶ M) :
    leftOnDual (B' := B') B'' (M' ⊗ R') ((α_ R M B.X).hom ≫ R ◁ r) =
      (α_ B''.X M' R').inv ≫ leftOnDual (B' := B') B'' M' r ▷ R' := by
  have h : mateEquiv ((R ⊗ M) ⊗ B.X) (B' ⊗ M' ⊗ R') (R ⊗ M) (M' ⊗ R')
      ((α_ R M B.X).hom ≫ R ◁ r) =
        mateEquiv (M ⊗ B.X) (B' ⊗ M') M M' r ▷ R' ≫ (α_ B' M' R').hom :=
    (areMates_mateEquiv _).ext_right (areMates_associator.comp (areMates_mateEquiv r).whiskerLeft)
      rfl
  rw [leftOnDual, leftOnDual, h, lact_eq, lact_eq]
  monoidal

/-! ### Duality as an equivalence -/

section Equivalence

variable [RigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable (A' B') in
/-- The functor `M ↦ Mᘁ` from `A`-`B`-bimodules to `B''`-`A`-bimodules. -/
def dual (hB : IsDoubleDual B B'' B') : (Bimod A B)ᵒᵖ ⥤ Bimod B'' A where
  obj M := dualBimod A' B' hB M.unop (M.unop.Xᘁ : C)
  map f :=
    { hom := (f.unop.hom)ᘁ
      left_act_hom := (hom_right_iff (areMates_rightAdjointMate f.unop.hom)).1 f.unop.right_act_hom
      right_act_hom := (hom_left_iff (areMates_rightAdjointMate f.unop.hom)).1 f.unop.left_act_hom }
  map_id _ := Bimod.hom_ext _ _ rightAdjointMate_id
  map_comp _ _ := Bimod.hom_ext _ _ comp_rightAdjointMate

variable (A' B') in
/-- The functor `N ↦ ᘁN` from `B''`-`A`-bimodules to `A`-`B`-bimodules. -/
def undual (hB : IsDoubleDual B B'' B') : (Bimod B'' A)ᵒᵖ ⥤ Bimod A B where
  obj N := undualBimod A' B' hB N.unop (ᘁN.unop.X : C)
  map f :=
    { hom := (ᘁf.unop.hom)
      left_act_hom := by
        refine (hom_left_iff (A' := A') (areMates_leftAdjointMate f.unop.hom)).2 ?_
        simp [undualBimod, rightOnDual]
      right_act_hom := by
        refine (hom_right_iff (B' := B') (B'' := B'')
          (areMates_leftAdjointMate f.unop.hom)).2 ?_
        simp [undualBimod, leftOnDual] }
  map_id _ := Bimod.hom_ext _ _ leftAdjointMate_id
  map_comp _ _ := Bimod.hom_ext _ _ comp_leftAdjointMate

/-- **The right dual is an equivalence of bimodule categories.** -/
theorem isEquivalence_dual (hB : IsDoubleDual B B'' B') :
    (dual (A := A) A' B' hB).IsEquivalence := by
  have hf : (dual (A := A) A' B' hB).Faithful := ⟨fun {M N} f g e =>
    Quiver.Hom.unop_inj (Bimod.hom_ext _ _
      ((areMates_rightAdjointMate f.unop.hom).ext (areMates_rightAdjointMate g.unop.hom)
        (congrArg Bimod.Hom.hom e)))⟩
  have hF : (dual (A := A) A' B' hB).Full := ⟨fun {M N} φ => by
    let g : (M.unop.Xᘁ : C) ⟶ (N.unop.Xᘁ : C) := φ.hom
    have hm : AreMates ((mateEquiv N.unop.X (N.unop.Xᘁ : C) M.unop.X (M.unop.Xᘁ : C)).symm g) g :=
      areMates_mateEquiv_symm g
    exact ⟨(Quiver.Hom.op (X := N.unop) (Y := M.unop)
      { hom := _
        left_act_hom := (hom_left_iff hm).2 φ.right_act_hom
        right_act_hom := (hom_right_iff hm).2 φ.left_act_hom }),
      Bimod.hom_ext _ _ ((areMates_rightAdjointMate _).ext_right hm rfl)⟩⟩
  have he : (dual (A := A) A' B' hB).EssSurj := ⟨fun N => by
    refine ⟨op (undualBimod A' B' hB N (ᘁN.X : C)), ⟨Bimod.isoOfIso (doubleDualIso N.X) ?_ ?_⟩⟩
    · have e := (hom_right_iff (B' := B') (B'' := B'') (M₁ := (ᘁN.X : C))
        (M₂ := (ᘁN.X : C)) (areMates_doubleDualIso_hom N.X)
        (r₁ := ((undualBimod A' B' hB N (ᘁN.X : C)).actRight : (ᘁN.X : C) ⊗ B.X ⟶ (ᘁN.X : C)))
        (r₂ := ((undualBimod A' B' hB N (ᘁN.X : C)).actRight : (ᘁN.X : C) ⊗ B.X ⟶ (ᘁN.X : C)))).1
        ((Category.comp_id _).trans
          ((congrArg (· ≫ _) (id_whiskerRight (ᘁN.X : C) B.X)).trans (Category.id_comp _)).symm)
      exact e.trans (congrArg (_ ≫ ·) ((leftOnDual_symm _).trans (Equiv.symm_apply_apply _ _)))
    · have e := (hom_left_iff (A' := A') (M₁ := (ᘁN.X : C))
        (M₂ := (ᘁN.X : C)) (areMates_doubleDualIso_hom N.X)
        (l₁ := ((undualBimod A' B' hB N (ᘁN.X : C)).actLeft : A.X ⊗ (ᘁN.X : C) ⟶ (ᘁN.X : C)))
        (l₂ := ((undualBimod A' B' hB N (ᘁN.X : C)).actLeft : A.X ⊗ (ᘁN.X : C) ⟶ (ᘁN.X : C)))).1
        ((Category.comp_id _).trans ((congrArg (· ≫ _)
          (MonoidalCategory.whiskerLeft_id A.X (ᘁN.X : C))).trans (Category.id_comp _)).symm)
      exact e.trans (congrArg (_ ≫ ·) ((rightOnDual_symm _).trans (Equiv.symm_apply_apply _ _)))⟩
  exact { }

/-- **The left dual is an equivalence of bimodule categories.** -/
theorem isEquivalence_undual (hB : IsDoubleDual B B'' B') :
    (undual (A := A) A' B' hB).IsEquivalence := by
  have hf : (undual (A := A) A' B' hB).Faithful := ⟨fun {M N} f g e =>
    Quiver.Hom.unop_inj (Bimod.hom_ext _ _
      ((areMates_leftAdjointMate f.unop.hom).ext_right (areMates_leftAdjointMate g.unop.hom)
        (congrArg Bimod.Hom.hom e)))⟩
  have hF : (undual (A := A) A' B' hB).Full := ⟨fun {M N} φ => by
    let f : (ᘁM.unop.X : C) ⟶ (ᘁN.unop.X : C) := φ.hom
    have hm : AreMates f (mateEquiv (ᘁM.unop.X : C) M.unop.X (ᘁN.unop.X : C) N.unop.X f) :=
      areMates_mateEquiv f
    have h₁ := (hom_left_iff (A' := A') hm).1 φ.left_act_hom
    have h₂ := (hom_right_iff (B' := B') (B'' := B'') hm).1 φ.right_act_hom
    refine ⟨Quiver.Hom.op (X := N.unop) (Y := M.unop)
      { hom := _, left_act_hom := ?_, right_act_hom := ?_ },
      Bimod.hom_ext _ _ ((areMates_leftAdjointMate _).ext hm rfl)⟩
    · simpa [undual, undualBimod, leftOnDual] using h₂
    · simpa [undual, undualBimod, rightOnDual] using h₁⟩
  have he : (undual (A := A) A' B' hB).EssSurj := ⟨fun M => by
    let N := dualBimod A' B' hB M (M.Xᘁ : C)
    let _ : ExactPairing ((undual A' B' hB).obj (op N)).X (M.Xᘁ : C) :=
      HasLeftDual.exact (Y := (M.Xᘁ : C))
    refine ⟨op N, ⟨Bimod.isoOfIso (leftDualIso (HasLeftDual.exact (Y := (M.Xᘁ : C)))
      (HasRightDual.exact (X := M.X))) ?_ ?_⟩⟩
    · refine (hom_left_iff (A' := A') (areMates_leftDualIso_hom _ _)).2 ?_
      refine (Category.comp_id _).trans (Eq.trans ?_ ((congrArg (· ≫ _)
        (id_whiskerRight (M.Xᘁ : C) A.X)).trans (Category.id_comp _)).symm)
      exact ((rightOnDual_symm _).trans (Equiv.symm_apply_apply _ _)).symm
    · refine (hom_right_iff (B' := B') (B'' := B'') (areMates_leftDualIso_hom _ _)).2 ?_
      refine (Category.comp_id _).trans (Eq.trans ?_ ((congrArg (· ≫ _)
        (MonoidalCategory.whiskerLeft_id B''.X (M.Xᘁ : C))).trans (Category.id_comp _)).symm)
      exact ((leftOnDual_symm _).trans (Equiv.symm_apply_apply _ _)).symm⟩
  exact { }

end Equivalence

end

end FurtherTheory.DualBimodule
