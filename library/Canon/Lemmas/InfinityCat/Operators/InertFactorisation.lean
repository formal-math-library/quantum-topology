import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.Operators.Monoidal

/-!
# Factorisations of operations through those at single points

In a category of operators every universal operation is an iterated combination of the ones that
select single points and of the operation to the unit.  So if the composites of a morphism with
the inert universal operations on its end are universal operations followed by maps that become
invertible after tensoring with an object `Z`, so are its composites with all universal operations.

See more: Lurie, *Higher algebra*, Proposition 2.2.1.9 and Proposition 4.8.2.7.

## Main results

* `InfinityCat.Operators.exists_factor_of_inert`.
-/

universe w u v

open CategoryTheory MonoidalCategory

namespace InfinityCat

namespace Operators

/-- Tensoring with `Z` keeps the tensor product of two maps that it inverts invertible. -/
theorem isIso_whiskerLeft_tensorHom {A : Type*} [Category A] [MonoidalCategory A]
    [BraidedCategory A] (Z : A) {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') [IsIso (Z ◁ f)]
    [IsIso (Z ◁ g)] : IsIso (Z ◁ (f ⊗ₘ g)) := by
  have h₁ : IsIso (Z ◁ (f ▷ Y)) := by
    rw [show Z ◁ (f ▷ Y) = (α_ Z X Y).inv ≫ (Z ◁ f) ▷ Y ≫ (α_ Z X' Y).hom by simp]
    infer_instance
  have h₂ : IsIso (Z ◁ (X' ◁ g)) := by
    have h : Z ◁ (g ▷ X') = (α_ Z Y X').inv ≫ (Z ◁ g) ▷ X' ≫ (α_ Z Y' X').hom := by simp
    have : IsIso (Z ◁ (g ▷ X')) := h ▸ inferInstance
    rw [show Z ◁ (X' ◁ g) = Z ◁ (β_ X' Y).hom ≫ Z ◁ (g ▷ X') ≫ Z ◁ (β_ X' Y').inv by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp,
        ← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]]
    infer_instance
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  infer_instance

variable {A : Type u} [Category.{v} A] {P : A ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)

/-- The selection of a set of points. -/
def selectSet {m : FinPtd.{w}} (S : Finset (Fin m.card)) : m ⟶ FinPtd.of.{w} 1 :=
  fun k => if k ∈ S then some (0 : Fin 1) else none

/-- Every selection is that of a set of points. -/
theorem exists_selectSet_eq {m : FinPtd.{w}} (φ : m ⟶ FinPtd.of.{w} 1) :
    ∃ S, selectSet S = φ := by
  classical
  refine ⟨Finset.univ.filter fun k => φ k ≠ none, funext fun k => ?_⟩
  change (if k ∈ _ then some (0 : Fin 1) else none) = φ k
  rcases h : φ k with _ | j
  · simp [h]
  · rw [if_pos (by simp [h])]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- If the composites of a morphism with inert universal operations are universal operations
followed by maps inverted by `Z`, so are its composites with all universal operations. -/
theorem exists_factor_of_inert (Z : Colours hP) {a b : A} (c : a ⟶ b)
    (hc : ∀ (v : Colours hP) (f : b ⟶ v.1), IsUniversalArrow P f → FinPtd.IsInert (P.map f) →
      ∃ (v₀ : Colours hP) (h : a ⟶ v₀.1) (u : v₀ ⟶ v),
        IsUniversalArrow P h ∧ IsIso (Z ◁ u) ∧ c ≫ f = h ≫ u.1)
    (v : Colours hP) (f : b ⟶ v.1) (hf : IsUniversalArrow P f) :
    ∃ (v₀ : Colours hP) (h : a ⟶ v₀.1) (u : v₀ ⟶ v),
      IsUniversalArrow P h ∧ IsIso (Z ◁ u) ∧ c ≫ f = h ≫ u.1 := by
  classical
  obtain ⟨S, hS⟩ := exists_selectSet_eq (selection f)
  induction S using Finset.induction_on generalizing v with
  | empty =>
    have h₀ : selection (unitOp hP b) = selection f := (selection_unitOp hP b).trans hS
    let k : Iso (C := Colours hP) (unitColour hP) v := descIso (isUniversalArrow_unitOp hP b) hf h₀
    refine ⟨unitColour hP, unitOp hP a, k.hom, isUniversalArrow_unitOp hP a,
      (whiskerLeftIso Z k).isIso_hom, ?_⟩
    rw [← comp_unitOp hP c, Category.assoc]
    exact congrArg (c ≫ ·) fac_descIso.symm
  | insert i S hi ih =>
    let f₁ := liftOp hP b (selectSet {i})
    let f₂ := liftOp hP b (selectSet S)
    have s₁ : selection f₁ = selectSet {i} := selection_liftOp hP b _
    have s₂ : selection f₂ = selectSet S := selection_liftOp hP b _
    have H : Disjoint (selection f₁) (selection f₂) := by
      rw [s₁, s₂]
      intro k
      change (if k ∈ ({i} : Finset _) then some (0 : Fin 1) else none) = none ∨
        (if k ∈ S then some (0 : Fin 1) else none) = none
      by_cases hk : k = i
      · exact Or.inr (if_neg (hk ▸ hi))
      · exact Or.inl (if_neg (by simpa using hk))
    have hunion : union (selectSet {i}) (selectSet S) = selection f := by
      rw [← hS]
      funext k
      change (if k ∈ ({i} : Finset _) then some (0 : Fin 1) else none).or
        (if k ∈ S then some (0 : Fin 1) else none) =
          if k ∈ insert i S then some (0 : Fin 1) else none
      by_cases hk : k = i
      · simp [hk]
      · simp [hk]
    have hinert : FinPtd.IsInert (P.map f₁) := by
      have h : P.map f₁ = selectSet {i} ≫ eqToHom (liftColour hP b _).2.symm := by
        refine Eq.trans ?_ (congrArg (· ≫ _) s₁)
        rw [selection, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [h]
      refine FinPtd.IsInert.comp ?_ (FinPtd.IsInert.of_isIso _)
      intro j
      refine ⟨i, (if_pos (Finset.mem_singleton_self i)).trans
        (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), fun k hk => ?_⟩
      by_contra hki
      exact Option.some_ne_none _ (hk.symm.trans (if_neg (by simpa using hki)))
    obtain ⟨v₁, h₁, u₁, hh₁, hu₁, e₁⟩ :=
      hc (liftColour hP b _) f₁ (isUniversalArrow_liftOp hP b _) hinert
    obtain ⟨v₂, h₂, u₂, hh₂, hu₂, e₂⟩ :=
      ih (liftColour hP b _) f₂ (isUniversalArrow_liftOp hP b _) s₂.symm
    have hsel : selection (combine hP f₁ f₂ H) = selection f := by
      rw [selection_combine, s₁, s₂, hunion]
    let w₁ : Colours hP := liftColour hP b (selectSet {i})
    let w₂ : Colours hP := liftColour hP b (selectSet S)
    let k : w₁ ⊗ w₂ ≅ v :=
      descIso (isUniversalArrow_combine hP H (isUniversalArrow_liftOp hP b _)
        (isUniversalArrow_liftOp hP b _)) hf hsel
    have H' : Disjoint (selection h₁) (selection h₂) := by
      rw [← selection_comp_colourHom h₁ u₁, ← selection_comp_colourHom h₂ u₂, ← e₁, ← e₂,
        selection_comp, selection_comp]
      exact H.comp _
    let u₁' : v₁ ⟶ w₁ := u₁
    let u₂' : v₂ ⟶ w₂ := u₂
    refine ⟨v₁ ⊗ v₂, combine hP h₁ h₂ H', (u₁' ⊗ₘ u₂') ≫ k.hom,
      isUniversalArrow_combine hP H' hh₁ hh₂, ?_, ?_⟩
    · have : IsIso (Z ◁ u₁') := hu₁
      have : IsIso (Z ◁ u₂') := hu₂
      have := isIso_whiskerLeft_tensorHom Z u₁' u₂'
      have : IsIso (Z ◁ k.hom) := (whiskerLeftIso Z k).isIso_hom
      rw [MonoidalCategory.whiskerLeft_comp]
      infer_instance
    · calc c ≫ f = c ≫ combine hP f₁ f₂ H ≫ k.hom.1 := congrArg (c ≫ ·) fac_descIso.symm
        _ = combine hP (c ≫ f₁) (c ≫ f₂)
              (by simpa [selection_comp] using H.comp (P.map c)) ≫ k.hom.1 := by
            rw [← Category.assoc, comp_combine]
        _ = combine hP (h₁ ≫ u₁.1) (h₂ ≫ u₂.1)
              (e₁ ▸ e₂ ▸ (by simpa [selection_comp] using H.comp (P.map c))) ≫ k.hom.1 := by
            rw [combine_congr hP e₁ e₂]
        _ = combine hP h₁ h₂ H' ≫ (tensorMap hP u₁ u₂).1 ≫ k.hom.1 := by
            rw [← Category.assoc]
            exact congrArg (· ≫ k.hom.1)
              (combine_tensorMap hP (y := v₂) (y' := w₂) h₁ h₂ H' (x' := w₁) u₁' u₂').symm
        _ = _ := rfl

end Operators

end InfinityCat
