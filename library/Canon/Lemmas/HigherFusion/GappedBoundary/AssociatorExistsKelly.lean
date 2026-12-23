/-
Existence of the associator of relative Deligne–Kelly products of bimodule categories over
finitely cocomplete tensor categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite
import Canon.Lemmas.HigherFusion.GappedBoundary.AssociatorExistsKelly.Bracketing
import Canon.Lemmas.HigherFusion.GappedBoundary.AssociatorExistsKelly.Inverse
import Canon.Lemmas.HigherFusion.GappedBoundary.AssociatorExistsKelly.Lineators

/-!
# Existence of associators in `Alg₁(Cat_k)`

The proof of `TensorCat.exists_isAssociator_isEquivalence`, with finitely cocomplete categories
in place of abelian ones and no generation hypothesis.

* `HigherFusion.exists_isAssociator_isEquivalence_of_kelly`: four relative Deligne–Kelly
  products `(M ⊠ N) ⊠ K` and `M ⊠ (N ⊠ K)` of bimodule categories are related by an associator,
  whose underlying functor is an equivalence of categories.
* `HigherFusion.BimodCatC.Composite.exists_isAssociator_isEquivalence`: any two bracketings of
  composites in `Alg₁(Cat_k)` have an associator, and it is an equivalence of categories.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison)

universe u

section Relation

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y]

variable [BimoduleCategory A B M] [BimoduleCategory B C N]
  [BimoduleCategory C D K] [BimoduleCategory A C P]
  [BimoduleCategory B D Q] [BimoduleCategory A D X]
  [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]

/-- Existence of the associativity equivalence of four relative Deligne–Kelly products of bimodule
categories, with actions right exact linear in the object acted on. -/
theorem exists_isAssociator_isEquivalence_of_kelly
    (hP : IsRelativeDeligneKellyProduct k bP) (hX : IsRelativeDeligneKellyProduct k bX)
    (hQ : IsRelativeDeligneKellyProduct k bQ) (hY : IsRelativeDeligneKellyProduct k bY)
    (hbP : bP.IsBimoduleBalanced A C) (hbX : bX.IsBimoduleBalanced A D)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (hXl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A X).obj a))
    (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d)) :
    ∃ a : BimoduleFunctor k A D X Y, IsAssociator bP bX bQ bY a ∧
      a.toFunctor.IsEquivalence := by
  have := hX.hasFiniteColimits
  have := hY.hasFiniteColimits
  obtain ⟨R, ψ, hψ⟩ := exists_isRightBracketing_of_kelly (bY := bY) hP hPr hbP hbQ
  obtain ⟨R', ψ', hψ'⟩ := exists_isLeftBracketing_of_kelly (bX := bX) hQ hQl hbP hbQ
  obtain ⟨_, _, hbR, hl, hr⟩ :=
    exists_isBimoduleBalanced_of_kelly hψ hP hbP hbQ hbY hPl hPr hYl hYr
  obtain ⟨a, e, he, hal, har⟩ := exists_bimoduleFunctor_isBalancedComparison_of_kelly hX
    (R := R) hbX hbR hXl hXr hYl hYr
  obtain ⟨a', ha', e', he'⟩ := exists_functor_of_kelly hY R'
  obtain ⟨⟨η⟩, ⟨ε⟩⟩ := nonempty_iso_comp_of_kelly hψ hψ' hP hX hQ hY hPr hQl
    a.isRightExactLinear he ha' he'
  refine ⟨a, ⟨hbP, hbX, hbQ, hbY, fun m n x => e ((bP.functor.obj m).obj n) x ≪≫ ψ m n x,
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m m' n n' x x' f g h
    have h1 := he.1 ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g) x
    have h2 := he.2.1 ((bP.functor.obj m').obj n') h
    have h3 := hψ.1 f n x
    have h4 := hψ.2.1 m' g x
    have h5 := hψ.2.2.1 m' n' h
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc, NatTrans.comp_app] at h1 ⊢
    rw [reassoc_of% h2, reassoc_of% h1, h5, reassoc_of% h4, reassoc_of% h3]
  · intro m β n x
    have h1 := he.1 (bP.balancing m β n).hom x
    have h2 := hψ.2.2.2.1 m β n x
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h1, h2]
  · intro m n γ x
    have h1 := he.1 (δᵣ (bP.functor.obj m) n γ) x
    have h2 := he.2.2 ((bP.functor.obj m).obj n) γ x
    have h3 := hψ.2.2.2.2 m n γ x
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
    rw [reassoc_of% h2, reassoc_of% h1, h3]
  · intro α m n x
    have h1 : a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x) ≫
        (e (α ⊙ₗ (bP.functor.obj m).obj n) x).hom =
        (e ((bP.functor.obj (α ⊙ₗ m)).obj n) x).hom ≫
          (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x :=
      he.1 (δₗ (bP.functor.flip.obj n) α m) x
    have h2 := hal α ((bP.functor.obj m).obj n) x
    have h3 := hl α m n x
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% h2, reassoc_of% h1, h3]
  · intro m n x d
    have h2 := har ((bP.functor.obj m).obj n) x d
    have h3 := hr m n x d
    simp only [Iso.trans_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% h2, h3]
  · exact (CategoryTheory.Equivalence.mk a.toFunctor a' η.symm ε).isEquivalence_functor

end Relation

/-- Composites of 1-morphisms of `Alg₁(Cat_k)` are associative: for all presentations of
`(L ⊠ N) ⊠ M` and `L ⊠ (N ⊠ M)` there is an associator, and its underlying functor is an
equivalence of categories. -/
theorem BimodCatC.Composite.exists_isAssociator_isEquivalence {k : Type u} [Field k]
    {A B C D : TensorCatC k} {M : BimodCatC k A B} {N : BimodCatC k B C} {L : BimodCatC k C D}
    {R : BimodCatC k B D} {Q : BimodCatC k A C} {X Y : BimodCatC k A D} (cR : Composite N L R)
    (cX : Composite M R X) (cQ : Composite M N Q) (cY : Composite Q L Y) :
    ∃ a : X ⟶ Y, Composite.IsAssociator cR cX cQ cY a ∧ a.toFunctor.IsEquivalence :=
  exists_isAssociator_isEquivalence_of_kelly cR.isRelativeDeligneKellyProduct
    cX.isRelativeDeligneKellyProduct cQ.isRelativeDeligneKellyProduct
    cY.isRelativeDeligneKellyProduct cR.isBimoduleBalanced cX.isBimoduleBalanced
    cQ.isBimoduleBalanced cY.isBimoduleBalanced
    (fun d => R.leftAction_bilinear.1 d) (fun b => R.rightAction_bilinear.1 b)
    (fun c => Q.leftAction_bilinear.1 c) (fun d => X.leftAction_bilinear.1 d)
    (fun a => X.rightAction_bilinear.1 a) (fun d => Y.leftAction_bilinear.1 d)
    (fun a => Y.rightAction_bilinear.1 a)

end HigherFusion
