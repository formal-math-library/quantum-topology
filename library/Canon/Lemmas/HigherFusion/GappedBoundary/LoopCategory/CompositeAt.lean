/-
The comparison at a triangle that is the chain itself.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory

/-!
# Composites at the chain itself

At the identity of the chains of two the transported comparison of the composite with the tensor
product is the given comparison.

## Main results

* `HigherFusion.compositeIsoAt_id`: the comparison at the identity triangle.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} (Y : NUpleSimplicialSpace.{u} (n + 2)) (y : Y.Obj)
variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- At the chain of two itself the comparison is the given one. -/
theorem compositeIsoAt_id (G : hoCat (Y.homSpace y y) ⥤ B)
    (τ : (edgeFunctor Y y G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y y G (SimplexCategory.δ (1 : Fin 3)))
    (T : hoCat (endChainSpace Y y ⦋2⦌)) :
    (compositeIsoAt Y y G τ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
        T).hom =
      τ.hom.app T := by
  have h : (hoCat.map (endChainsMap y (𝟙 ⦋2⦌))).obj T = T := by
    rw [show endChainsMap y (𝟙 ⦋2⦌) = 𝟙 _ from (endChains Y y).map_id (op ⦋2⦌), hoCat.map_id]
    rfl
  have e : ∀ {U : hoCat (endChainSpace Y y ⦋2⦌)} (hU : U = T), τ.hom.app U =
      eqToHom (by rw [hU]) ≫ τ.hom.app T ≫ eqToHom (by rw [hU]) := by
    rintro U rfl; simp
  have k : ∀ {a a' b b' : B} (ha : a = a') (hb : b = b'),
      eqToHom ha ⊗ₘ eqToHom hb = eqToHom (by rw [ha, hb]) := by
    rintro a _ b _ rfl rfl; simp
  simp [compositeIsoAt, edgeCompIso, e h, k]

end HigherFusion

end
