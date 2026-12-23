import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartSquares

/-!
# A section on a chain and on its restrictions

The value of a section at a point or an edge over parts of a restricted chain is its value at the
same point or edge over the same parts of the chain.

## Main results

* `LanglandsTheory.sectionAt_point_eq`, `LanglandsTheory.sectionAt_edge_eq`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory InfinityCat

namespace LanglandsTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {B E : SSet.{u + 1}} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}}
  (F : nerve O ⟶ correspondenceFamily ω β p) (hF : F ≫ correspondenceFamily.proj ω β p = 𝟙 _)
  {n m : ℕ} {σ : ComposableArrows O n} {τ : ComposableArrows O m}
  {θ : Fin (m + 1) →o Fin (n + 1)}

/-- A part with the levels and the output of a part of the restricted chain is its image. -/
theorem eq_restrict_obj (x : SubOperation π (σ.whiskerLeft θ.monotone.functor))
    (x' : SubOperation π σ) (h₁ : x'.first = θ x.first) (h₂ : x'.level = θ x.level)
    (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root) :
    x' = (SubOperation.restrict σ θ).obj x := by
  obtain ⟨i, l, j, _, _, r⟩ := x'
  cases h₁
  cases h₂
  cases h₃
  cases eq_of_heq hr
  rfl

/-- **The value at a point over a part of a restricted chain.** -/
theorem sectionAt_point_eq (h : σ.whiskerLeft θ.monotone.functor = τ) {x : SubOperation π τ}
    {x' : SubOperation π σ} (h₁ : x'.first = θ x.first) (h₂ : x'.level = θ x.level)
    (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root) (P : PartPoint ω τ x)
    (P' : PartPoint ω σ x') (hv : P'.val = P.val) :
    (sectionAt F hF σ).app _ P'.point = (sectionAt F hF τ).app _ P.point := by
  subst h
  obtain rfl := eq_restrict_obj x x' h₁ h₂ h₃ hr
  refine (congrArg ((sectionAt F hF σ).app (op ⦋0⦌)) ?_).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (sectionAt_restrict F hF σ θ) (op ⦋0⦌)) P.point)
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · refine P'.fst_point.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst _ _ _ : partPoints.restrict ω σ θ ≫ _ = _) (op ⦋0⦌)) P.point).trans ?_).symm
    exact (congrArg ((nerveMap (SubOperation.restrict σ θ)).app (op ⦋0⦌)) P.fst_point).trans
      (ComposableArrows.ext₀ rfl)
  · exact hv.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd _ _ _ : partPoints.restrict ω σ θ ≫ _ = _) (op ⦋0⦌)) P.point).symm

/-- **The value at an edge over parts of a restricted chain.** -/
theorem sectionAt_edge_eq (h : σ.whiskerLeft θ.monotone.functor = τ) {x y : SubOperation π τ}
    {x' y' : SubOperation π σ} (h₁ : x'.first = θ x.first) (h₂ : x'.level = θ x.level)
    (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root) (k₁ : y'.first = θ y.first)
    (k₂ : y'.level = θ y.level) (k₃ : y'.last = θ y.last) (kr : y'.root ≍ y.root)
    {f : x ⟶ y} {f' : x' ⟶ y'} (e : (partPoints ω τ) _⦋1⦌) (e' : (partPoints ω σ) _⦋1⦌)
    (he : (pullback.fst (nerveMap (SubOperation.toOperation τ)) ω).app _ e =
      ComposableArrows.mk₁ f)
    (he' : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e' =
      ComposableArrows.mk₁ f')
    (hv : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e' =
      (pullback.snd (nerveMap (SubOperation.toOperation τ)) ω).app _ e) :
    (sectionAt F hF σ).app _ e' = (sectionAt F hF τ).app _ e := by
  subst h
  obtain rfl := eq_restrict_obj x x' h₁ h₂ h₃ hr
  obtain rfl := eq_restrict_obj y y' k₁ k₂ k₃ kr
  refine (congrArg ((sectionAt F hF σ).app (op ⦋1⦌)) ?_).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (sectionAt_restrict F hF σ θ) (op ⦋1⦌)) e)
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · refine he'.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst _ _ _ : partPoints.restrict ω σ θ ≫ _ = _) (op ⦋1⦌)) e).trans ?_).symm
    exact (congrArg ((nerveMap (SubOperation.restrict σ θ)).app (op ⦋1⦌)) he).trans
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))
  · exact hv.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd _ _ _ : partPoints.restrict ω σ θ ≫ _ = _) (op ⦋1⦌)) e).symm

end LanglandsTheory

end
