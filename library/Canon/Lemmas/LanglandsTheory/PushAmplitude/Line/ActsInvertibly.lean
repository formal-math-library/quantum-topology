import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Objects on which an endomorphism acts invertibly

For an endomorphism `a` of an object `O` the objects `N` such that precomposition with `a` is
bijective on the morphisms from `O` to every translate of `N` form a triangulated subcategory,
closed under coproducts when `O` is compact.  On the chart of a line this is the condition that
the coordinate is invertible on a sheaf, that is, that it vanishes at the origin.

## Main definitions and results

* `LanglandsTheory.LineStep.actsInvertibly`: the property.
* `LanglandsTheory.LineStep.isClosedUnderColimitsOfShape_actsInvertibly`: coproducts.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated CompactThick
open scoped ZeroObject

variable {E : Type*} [Category* E] [HasShift E ℤ] {O : E} (a : End O)

/-- The objects on whose classes `a` acts invertibly, in every degree. -/
def actsInvertibly : ObjectProperty E := fun N =>
  ∀ n : ℤ, Function.Bijective fun x : O ⟶ N⟦n⟧ => (a : O ⟶ O) ≫ x

omit [HasShift E ℤ] in
/-- Bijectivity of precomposition only depends on the target up to isomorphism. -/
theorem bijective_comp_of_iso {Y Z : E} (e : Y ≅ Z)
    (h : Function.Bijective fun x : O ⟶ Y => (a : O ⟶ O) ≫ x) :
    Function.Bijective fun x : O ⟶ Z => (a : O ⟶ O) ≫ x := by
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · exact (cancel_mono e.inv).1 (h.1 (by simpa using congrArg (· ≫ e.inv) hxy))
  · obtain ⟨x, hx⟩ := h.2 (z ≫ e.inv)
    exact ⟨x ≫ e.hom, ((assoc _ _ _).symm.trans (congrArg (· ≫ e.hom) hx)).trans (by simp)⟩

instance : (actsInvertibly a).IsClosedUnderIsomorphisms where
  of_iso e h n := bijective_comp_of_iso a ((shiftFunctor E n).mapIso e) (h n)

variable [Preadditive E] [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated E]

/-- The five lemma for precomposition with `a`. -/
theorem bijective_comp_obj₂ {T : Triangle E} (hT : T ∈ distTriang E)
    (h₁ : Function.Bijective fun x : O ⟶ T.obj₁ => (a : O ⟶ O) ≫ x)
    (h₁' : Function.Injective fun x : O ⟶ T.obj₁⟦(1 : ℤ)⟧ => (a : O ⟶ O) ≫ x)
    (h₃ : Function.Bijective fun x : O ⟶ T.obj₃ => (a : O ⟶ O) ≫ x)
    (h₃' : Function.Surjective fun x : O ⟶ T.obj₃⟦(-1 : ℤ)⟧ => (a : O ⟶ O) ≫ x) :
    Function.Bijective fun x : O ⟶ T.obj₂ => (a : O ⟶ O) ≫ x := by
  have hT' := inv_rot_of_distTriang _ hT
  let δ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
  have hδ : δ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
  refine ⟨fun x y hxy => sub_eq_zero.1 ?_, fun x => ?_⟩
  · have hd : (a : O ⟶ O) ≫ (x - y) = 0 := by
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.2 hxy
    generalize x - y = d at hd ⊢
    have hd₃ : d ≫ T.mor₂ = 0 := h₃.1 (by simp [reassoc_of% hd])
    obtain ⟨b, rfl⟩ := T.coyoneda_exact₂ hT d hd₃
    obtain ⟨c, hc⟩ := T.invRotate.coyoneda_exact₂ hT' ((a : O ⟶ O) ≫ b)
      ((assoc _ _ _).trans hd)
    obtain ⟨c, rfl⟩ := h₃' c
    have hb : b = c ≫ δ := h₁.1 (hc.trans (assoc _ _ _))
    rw [hb, assoc, hδ, comp_zero]
  · obtain ⟨y, hy⟩ := h₃.2 (x ≫ T.mor₂)
    replace hy : (a : O ⟶ O) ≫ y = x ≫ T.mor₂ := hy
    obtain ⟨y, rfl⟩ := T.coyoneda_exact₃ hT y (h₁' (by
      change (a : O ⟶ O) ≫ y ≫ T.mor₃ = (a : O ⟶ O) ≫ 0
      rw [← assoc, hy, assoc, comp_distTriang_mor_zero₂₃ _ hT, comp_zero, comp_zero]))
    obtain ⟨z, hz⟩ := T.coyoneda_exact₂ hT (x - (a : O ⟶ O) ≫ y) (by
      rw [Preadditive.sub_comp, assoc, hy, sub_self])
    obtain ⟨z, rfl⟩ := h₁.2 z
    refine ⟨y + z ≫ T.mor₁, ?_⟩
    change (a : O ⟶ O) ≫ (y + z ≫ T.mor₁) = x
    rw [Preadditive.comp_add, ← assoc, ← hz, add_sub_cancel]

instance : (actsInvertibly a).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n =>
    have hz : IsZero ((0 : E)⟦n⟧) := (shiftFunctor E n).map_isZero (isZero_zero E)
    ⟨fun _ _ _ => hz.eq_of_tgt _ _, fun _ => ⟨0, hz.eq_of_tgt _ _⟩⟩⟩
  isStableUnderShiftBy m :=
    ⟨fun Y h n => bijective_comp_of_iso a ((shiftFunctorAdd E m n).app Y) (h (m + n))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    bijective_comp_obj₂ a (Triangle.shift_distinguished T hT n) (h₁ n)
      (bijective_comp_of_iso a ((shiftFunctorAdd E n 1).app T.obj₁) (h₁ (n + 1))).1 (h₃ n)
      (bijective_comp_of_iso a ((shiftFunctorAdd E n (-1)).app T.obj₃) (h₃ (n + -1))).2

variable [HasCoproducts.{w} E]

omit [HasShift E ℤ] [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated E] in
/-- For a compact object precomposition stays bijective at coproducts. -/
theorem bijective_comp_sigma (hO : factorsFiniteSums.{w} E O) {J : Type w} (Y : J → E)
    (h : ∀ j, Function.Bijective fun x : O ⟶ Y j => (a : O ⟶ O) ≫ x) :
    Function.Bijective fun x : O ⟶ ∐ Y => (a : O ⟶ O) ≫ x := by
  classical
  refine ⟨fun f g hfg => sub_eq_zero.1 ?_, fun k => ?_⟩
  · obtain ⟨s, hs⟩ := hO Y (f - g)
    rw [← hs, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h₀ : (f - g) ≫ sigmaProj Y j = 0 := (h j).1 (by
      change (a : O ⟶ O) ≫ (f - g) ≫ sigmaProj Y j = (a : O ⟶ O) ≫ 0
      rw [← assoc, Preadditive.comp_sub, show (a : O ⟶ O) ≫ f = (a : O ⟶ O) ≫ g from hfg,
        sub_self, zero_comp, comp_zero])
    rw [← assoc, h₀, zero_comp]
  · obtain ⟨s, hs⟩ := hO Y k
    choose x hx using fun j => (h j).2 (k ≫ sigmaProj Y j)
    refine ⟨∑ j ∈ s, x j ≫ Sigma.ι Y j, ?_⟩
    refine Eq.trans ?_ hs
    change (a : O ⟶ O) ≫ _ = _
    rw [Preadditive.comp_sum, sigmaRestrict, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← assoc, show (a : O ⟶ O) ≫ x j = k ≫ sigmaProj Y j from hx j, assoc]

omit [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] in
/-- For a compact object the property is closed under coproducts. -/
theorem isClosedUnderColimitsOfShape_actsInvertibly (hO : factorsFiniteSums.{w} E O) (J : Type w) :
    (actsInvertibly a).IsClosedUnderColimitsOfShape (Discrete J) :=
  ⟨fun Z ⟨p⟩ n =>
    let K : J → E := fun j => (p.diag.obj ⟨j⟩)⟦n⟧
    let e : ∐ K ≅ Z⟦n⟧ := IsColimit.coconePointsIsoOfNatIso
      (colimit.isColimit (Discrete.functor K))
      (isColimitOfPreserves (shiftFunctor E n) p.isColimit) (Discrete.natIso fun _ => Iso.refl _)
    bijective_comp_of_iso a e
      (bijective_comp_sigma a hO K fun j => p.prop_diag_obj ⟨j⟩ n)⟩

end LanglandsTheory.LineStep
