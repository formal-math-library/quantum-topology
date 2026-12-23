import Canon.Lemmas.HigherCat.EquivariantPairing

/-!
# Pairings that agree on the images of maps

The restriction of a symmetric monoidal functor along a pairing at a simplex depends only on the
pairing at the images of that simplex under the simplicial operators.

## Main results

* `HigherCat.symmMonoidalFun.pair_app_eq`: two pairings that agree after two maps into their
  parameter spaces restrict functors equally along these maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace HigherCat

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {S S' R : SSet.{u}}

/-- Two pairings that agree after maps into their parameter spaces restrict every simplex of
symmetric monoidal functors equally along these maps. -/
theorem symmMonoidalFun.pair_app_eq
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (j' : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S' ⟶ (A'.obj m).obj K)
    (hmap' : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S' ≫ j' m K' = j' m K ≫ (A'.obj m).map g)
    (happ' : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S' ≫ j' m' K = j' m K ≫ (A'.map f).app K)
    (q : R ⟶ S) (p : R ⟶ S')
    (h : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (x : ((A.obj m).obj K).obj c) (r : R.obj c),
      (j m K).app c (x, q.app c r) = (j' m K).app c (x, p.app c r))
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {c : SimplexCategoryᵒᵖ}
    (w : (symmMonoidalFun A' B).core.obj c) (r : R.obj c) :
    (symmMonoidalFun.pair j hmap happ B).app c (w, q.app c r) =
      (symmMonoidalFun.pair j' hmap' happ' B).app c (w, p.app c r) := by
  refine Subtype.ext (funext fun l => funext fun σ => congrArg (· ≫ w.1 l σ) ?_)
  refine NatTrans.ext (funext fun d => ?_)
  ext x
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  have e : (SSet.yonedaEquiv.symm (q.app c r) : _ ⟶ S) = SSet.yonedaEquiv.symm r ≫ q :=
    (SSet.yonedaEquiv_symm_comp r q).symm
  have e' : (SSet.yonedaEquiv.symm (p.app c r) : _ ⟶ S') = SSet.yonedaEquiv.symm r ≫ p :=
    (SSet.yonedaEquiv_symm_comp r p).symm
  exact (congrArg (fun β : _ ⟶ S => (j _ _).app d (x.1.1, β.app d x.2.2)) e).trans
    ((h _ _ d x.1.1 ((SSet.yonedaEquiv.symm r).app d x.2.2)).trans
      (congrArg (fun β : _ ⟶ S' => (j' _ _).app d (x.1.1, β.app d x.2.2)) e').symm)

end HigherCat
