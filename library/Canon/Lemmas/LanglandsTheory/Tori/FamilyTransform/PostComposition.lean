import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex

/-!
# Maps of families on correspondences from maps of the values

A map over the base between two families of symmetric monoidal infinity-categories that keeps
coCartesian edges acts on the tuples of sections on correspondences, naturally in the spaces; and
sections with values in two families over one base are sections with values in their product over
the base.  So a pointwise operation on values, such as a tensor product, is a map of families on
correspondences.

## Main definitions

* `LanglandsTheory.FamilyTransform.postcomp`: composition with a map of values.
* `LanglandsTheory.FamilyTransform.pair`: two sections as one with values in a product.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsTheory.FamilyTransform

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E E' P W W' : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {p : E ⟶ B ⊗ NFin.{w}} {p' : E' ⟶ B ⊗ NFin.{w}}

section Postcomp

variable (Φ : E ⟶ E') (hΦ : Φ ≫ p' = p)
  (hc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge p' (Φ.app _ e))

include hΦ hc in
/-- A section followed by such a map is a section. -/
theorem isCorrespondenceSection_comp {n : ℕ} {σ : ComposableArrows O n}
    {s : partPoints ω σ ⟶ E} (h : IsCorrespondenceSection ω β p σ s) :
    IsCorrespondenceSection ω β p' σ (s ≫ Φ) := by
  refine ⟨by rw [Category.assoc, hΦ, h.1], fun e he => ?_⟩
  rw [NatTrans.comp_app_apply]
  exact hc _ (h.2 e he)

/-- **Composition with a map of values**, as a map of families on correspondences. -/
def postcomp : correspondenceFamily ω β p ⟶ correspondenceFamily ω β p' where
  app _ := ↾fun x => ⟨x.1, x.2.1 ≫ Φ, isCorrespondenceSection_comp ω β Φ hΦ hc x.2.2⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact CorrespondenceSimplex.mk_congr (Category.assoc _ _ _) _ _

/-- It lies over the operators. -/
@[reassoc]
theorem postcomp_proj :
    postcomp ω β Φ hΦ hc ≫ correspondenceFamily.proj ω β p' = correspondenceFamily.proj ω β p :=
  rfl

/-- It commutes with pullback along maps of the spaces. -/
theorem pullback_postcomp {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} (g : W' ⟶ W)
    (hω : g ≫ ω = ω') (hβ : g ≫ β = β') :
    correspondenceFamily.pullback p g hω hβ ≫ postcomp ω' β' Φ hΦ hc =
      postcomp ω β Φ hΦ hc ≫ correspondenceFamily.pullback p' g hω hβ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CorrespondenceSimplex.mk_congr (Category.assoc _ _ _) _ _

end Postcomp

section Pair

variable {q : P ⟶ B ⊗ NFin.{w}} {fstMap : P ⟶ E} {sndMap : P ⟶ E'}
  (sq : IsPullback fstMap sndMap p p') (hq : fstMap ≫ p = q)
  (hP : ∀ e, IsCoCartesianEdge p (fstMap.app _ e) → IsCoCartesianEdge p' (sndMap.app _ e) →
    IsCoCartesianEdge q e)

include hq hP in
/-- Two sections over one chain form a section with values in a product over the base. -/
theorem isCorrespondenceSection_lift {n : ℕ} {σ : ComposableArrows O n}
    {s : partPoints ω σ ⟶ E} {s' : partPoints ω σ ⟶ E'}
    (h : IsCorrespondenceSection ω β p σ s) (h' : IsCorrespondenceSection ω β p' σ s') :
    IsCorrespondenceSection ω β q σ (sq.lift s s' (h.1.trans h'.1.symm)) := by
  refine ⟨by rw [← hq, sq.lift_fst_assoc, h.1], fun e he => hP _ ?_ ?_⟩
  · rw [← NatTrans.comp_app_apply, sq.lift_fst]
    exact h.2 e he
  · rw [← NatTrans.comp_app_apply, sq.lift_snd]
    exact h'.2 e he

/-- The second of two simplices over one chain, read over the chain of the first. -/
theorem secondSection {d : SimplexCategoryᵒᵖ} (x : CorrespondenceSimplex ω β p d)
    (y : CorrespondenceSimplex ω β p' d) (e : x.1 = y.1) :
    IsCorrespondenceSection ω β p' x.1 (eqToHom (by rw [e]) ≫ y.2.1) := by
  obtain ⟨σ, s, hs⟩ := y
  obtain rfl : x.1 = σ := e
  rwa [eqToHom_refl, Category.id_comp]

/-- The chains of two simplices with one image among the operators agree. -/
theorem pairChain {d : SimplexCategoryᵒᵖ}
    (z : (Limits.pullback (correspondenceFamily.proj ω β p)
      (correspondenceFamily.proj ω β p')).obj d) :
    ((Limits.pullback.fst (correspondenceFamily.proj ω β p)
        (correspondenceFamily.proj ω β p')).app d z).1 =
      ((Limits.pullback.snd (correspondenceFamily.proj ω β p)
        (correspondenceFamily.proj ω β p')).app d z).1 :=
  by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.pullback.condition
    (f := correspondenceFamily.proj ω β p) (g := correspondenceFamily.proj ω β p')) d) z
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  exact h

/-- Two simplices over one chain as a simplex with values in the product. -/
def pairSimplex {d : SimplexCategoryᵒᵖ} (x : CorrespondenceSimplex ω β p d)
    (y : CorrespondenceSimplex ω β p' d) (e : x.1 = y.1) : CorrespondenceSimplex ω β q d :=
  ⟨x.1, sq.lift x.2.1 (eqToHom (by rw [e]) ≫ y.2.1)
      (x.2.2.1.trans (secondSection ω β x y e).1.symm),
    isCorrespondenceSection_lift ω β sq hq hP x.2.2 (secondSection ω β x y e)⟩

/-- **Two families of sections as one with values in a product over the base.** -/
def pair :
    Limits.pullback (correspondenceFamily.proj ω β p) (correspondenceFamily.proj ω β p') ⟶
      correspondenceFamily ω β q where
  app d := ↾fun z => pairSimplex ω β sq hq hP _ _ (pairChain ω β z)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    have hx := NatTrans.naturality_apply (Limits.pullback.fst (correspondenceFamily.proj ω β p)
      (correspondenceFamily.proj ω β p')) θ z
    have hy := NatTrans.naturality_apply (Limits.pullback.snd (correspondenceFamily.proj ω β p)
      (correspondenceFamily.proj ω β p')) θ z
    have key : ∀ (x : CorrespondenceSimplex ω β p d) (y : CorrespondenceSimplex ω β p' d)
        (e : x.1 = y.1) (x' : CorrespondenceSimplex ω β p d')
        (y' : CorrespondenceSimplex ω β p' d') (e' : x'.1 = y'.1),
        x' = (correspondenceFamily ω β p).map θ x →
        y' = (correspondenceFamily ω β p').map θ y →
        pairSimplex ω β sq hq hP x' y' e' =
          (correspondenceFamily ω β q).map θ (pairSimplex ω β sq hq hP x y e) := by
      rintro ⟨σ, s, hs⟩ ⟨σ', s', hs'⟩ e x' y' e' rfl rfl
      obtain rfl : σ = σ' := e
      refine CorrespondenceSimplex.mk_congr ?_ _ _
      refine sq.hom_ext ?_ ?_
      · refine (sq.lift_fst _ _ _).trans ?_
        exact ((congrArg (_ ≫ ·) (sq.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm)
      · refine (sq.lift_snd _ _ _).trans ((Category.id_comp _).trans ?_)
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        exact congrArg (_ ≫ ·) ((sq.lift_snd _ _ _).trans (Category.id_comp _)).symm
    exact key _ _ (pairChain ω β z) _ _ (pairChain ω β _) hx hy

/-- It lies over the operators. -/
@[reassoc]
theorem pair_proj :
    pair ω β sq hq hP ≫ correspondenceFamily.proj ω β q =
      Limits.pullback.fst (correspondenceFamily.proj ω β p) (correspondenceFamily.proj ω β p') ≫
        correspondenceFamily.proj ω β p :=
  rfl

end Pair

end LanglandsTheory.FamilyTransform

end
