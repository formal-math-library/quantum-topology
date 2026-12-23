import Canon.Lemmas.InfinityCat.PathFibreProduct.UnitFibreSplit
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst

/-!
# Strict inverses over the target of a fibration

A map `α : A ⟶ G` over `W` that is an equivalence over the base, from a left fibration over `W`,
has an inverse over the base which is strictly over `W`, though `G ⟶ W` need not be a fibration:
`G` is replaced by its fibre product by paths with the identity of `W`.

## Main results

* `InfinityCat.pathFibreProduct.exists_strict_inverse`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {S : SSet.{u}} [Quasicategory S] {A G W : Over S}

/-- **Strict inverses.** An equivalence over the base to `G` of a left fibration over `W`,
strictly over `W`, has an inverse strictly over `W`. -/
theorem exists_strict_inverse (hA : leftFibrations A.hom) (hG : leftFibrations G.hom)
    (hW : leftFibrations W.hom) (pA : A ⟶ W) (hpA : leftFibrations pA.left) (α : A ⟶ G)
    (hα : IsEquivalenceOver A.hom G.hom α.left) (pG : G ⟶ W) (w : α ≫ pG = pA) :
    ∃ e : G ⟶ A, e ≫ pA = pG ∧ IsEquivalenceOver G.hom A.hom e.left := by
  let P := pathFibreProduct (𝟙 W) pG
  have hP : leftFibrations P.hom := leftFibrations_hom _ _ hW hG hW
  have hq : leftFibrations (fst (𝟙 W) pG).left := leftFibrations_fst_id pG hG hW
  have wc : pG ≫ 𝟙 W = 𝟙 G ≫ pG := by simp
  let c : G ⟶ P := lift pG (𝟙 G) wc
  have hc₁ : c.left ≫ (fst (𝟙 W) pG).left = pG.left := (lift_projections pG (𝟙 G) wc).1
  have hc₂ : c.left ≫ (snd (𝟙 W) pG).left = 𝟙 G.left := (lift_projections pG (𝟙 G) wc).2.1
  obtain ⟨H, hH, hH₀, hH₁, -⟩ :=
    LeftStraighten.exists_contraction_of_section (trivialFibrations_snd_id pG hW) hc₂
  have hc : IsEquivalenceOver G.hom P.hom c.left := by
    have := hG.innerFibration
    refine ⟨Over.w c, (snd (𝟙 W) pG).left, Over.w _, ?_, ?_⟩
    · rw [hc₂]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
    · refine CatTransfer.areNaturallyEquivalentOver_symm
        (leftFibrations.isCoCartesianFibration hP) ?_
      refine areNaturallyEquivalentOver_of_overHomotopy (T := P) hP H hH₀ hH₁ ?_
      exact (congrArg (H ≫ ·) (Over.w (snd (𝟙 W) pG)).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.hom) hH).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (snd (𝟙 W) pG))))))
  let A' : Over W.left := Over.mk pA.left
  let P' : Over W.left := Over.mk (fst (𝟙 W) pG).left
  let h : A' ⟶ P' := Over.homMk (α ≫ c).left (by
    change (α.left ≫ c.left) ≫ (fst (𝟙 W) pG).left = pA.left
    rw [Category.assoc, hc₁, ← w]
    rfl)
  have he : IsEquivalenceOver (A'.hom ≫ W.hom) (P'.hom ≫ W.hom) h.left := by
    change IsEquivalenceOver (pA.left ≫ W.hom) ((fst (𝟙 W) pG).left ≫ W.hom) (α.left ≫ c.left)
    rw [Over.w, Over.w]
    exact hα.trans hA hP hc
  obtain ⟨g, hg⟩ :=
    (isEquivalenceOver_changeBase hW hpA hq h he).exists_overHom_inverse (X := A') (Y := P') hpA hq
  have hgS : IsEquivalenceOver P.hom A.hom g.left := by
    have hg' := hg.compBase (w := W.hom)
      (show leftFibrations ((fst (𝟙 W) pG).left ≫ W.hom) by rw [Over.w]; exact hP)
      (show leftFibrations (pA.left ≫ W.hom) by rw [Over.w]; exact hA)
    rwa [Over.w, Over.w] at hg'
  refine ⟨c ≫ Over.homMk g.left hgS.1, ?_, hc.trans hG hA hgS⟩
  ext1
  change (c.left ≫ g.left) ≫ pA.left = pG.left
  rw [Category.assoc, show g.left ≫ pA.left = (fst (𝟙 W) pG).left from Over.w g, hc₁]

end InfinityCat.pathFibreProduct
