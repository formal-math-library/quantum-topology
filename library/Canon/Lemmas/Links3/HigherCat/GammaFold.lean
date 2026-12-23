import Canon.Published3.HigherCat.GammaAssociator

/-!
# The associator of a special Γ-category and decompositions

The associator of a special Γ-category is described by the isomorphisms of the tensor products with
the values of fold maps. They are the isomorphisms that belong to the decompositions of maps to
`⟨1⟩`.

## Main results

* `Published3.GammaCategory.tensorFold_hom`: the isomorphism of a decomposition.
* `Published3.GammaCategory.isAssociator_iff_fold`: the associator in terms of decompositions.
-/

universe v u

namespace Published3.GammaCategory

open CategoryTheory HigherCat SegalDiagram
open scoped CategoryTheory.Prod

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : IsSpecial P)

/-- The isomorphism of a tensor product with the value of a fold map belongs to the decomposition
given by the same map to `⟨2⟩`. -/
theorem tensorFold_hom {m : ℕ} {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit a b c)
    (g : @Quiver.Hom SegalGamma _ m (2 : ℕ)) (W : gammaLevel P m)
    (ha : g ≫ SegalGamma.segalMorphism 2 0 = a) (hb : g ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : g ≫ gammaFold = c) :
    (tensorFold hP g W ha hb hc).hom = fold hP s (𝟙 _) (𝟙 _) := by
  obtain ⟨f, h₁, h₂, h₃⟩ := s
  obtain rfl : g = f := GammaSplit.map_eq ⟨g, ha, hb, hc⟩ ⟨f, h₁, h₂, h₃⟩
  have hP' : SegalDiagram P := hP
  have h := fold_eq hP' ⟨g, h₁, h₂, h₃⟩ (𝟙 ((gammaPr P a).obj W)) (𝟙 ((gammaPr P b).obj W))
  rw [show 𝟙 ((gammaPr P a).obj W) ×ₘ 𝟙 ((gammaPr P b).obj W) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp] at h
  refine Eq.trans ?_ h.symm
  change (tensorFunctor hP').map (((cmp g _ ha).app W).hom ×ₘ ((cmp g _ hb).app W).hom) ≫
    (pairIso hP').hom.app _ ≫ ((cmp g _ hc).app W).inv = _
  simp [SegalDiagram.cmp, eqToHom_app]

/-- The associator of a special Γ-category in terms of decompositions. -/
theorem isAssociator_iff_fold (α : (tensor hP).prod (𝟭 (gammaLevel P 1)) ⋙ tensor hP ≅
      prod.associator _ _ _ ⋙ (𝟭 (gammaLevel P 1)).prod (tensor hP) ⋙ tensor hP) :
    IsAssociator hP α ↔ ∀ W : gammaLevel P 3,
      α.hom.app (((segalFunctor P 3).obj W 0, (segalFunctor P 3).obj W 1),
            (segalFunctor P 3).obj W 2) ≫
          fold hP split₁₂₃' (𝟙 _) (fold hP split₂₃ (𝟙 _) (𝟙 _)) =
        fold hP split₁₂₃ (fold hP split₁₂ (𝟙 _) (𝟙 _)) (𝟙 _) := by
  refine forall_congr' fun W => ?_
  rw [tensorFold_hom hP split₂₃, tensorFold_hom hP split₁₂₃', tensorFold_hom hP split₁₂,
    tensorFold_hom hP split₁₂₃]
  have l := map_comp_fold hP split₁₂₃' (W := W) (𝟙 _) (fold hP split₂₃ (𝟙 _) (𝟙 _)) (𝟙 _) (𝟙 _)
  have r := map_comp_fold hP split₁₂₃ (W := W) (fold hP split₁₂ (𝟙 _) (𝟙 _)) (𝟙 _) (𝟙 _) (𝟙 _)
  simp only [Category.comp_id] at l r
  exact Eq.congr (congrArg (_ ≫ ·) l) r

end Published3.GammaCategory
