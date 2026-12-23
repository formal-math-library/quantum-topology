import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.RowsAmbient

/-!
# Composite algebras in the row at `(0, …, 0)`

In the row at `(0, …, 0)` the composite algebras with their maps in the row are the composite
algebras of that row.

## Main results

* `HigherCat.rowAlg_zeroIndex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

open InfinityCat

variable {m : ℕ}

/-- If the degeneracy from the row at `(0, …, 0)` to the row `π l` is an identity, the
composite algebras of the row at `(0, …, 0)` with their maps in the row `π l` are the
composite algebras of the row `π l`. -/
theorem rowAlg_eq_compositeAlg {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) (hl : l = zeroIndex m)
    (h : 𝒱.map (toZero l).op = eqToHom (by rw [hl])) :
    rowAlg π n k I l = compositeAlg (deltaPower.proj (π.app (op l)) n k) I := by
  subst hl
  have h' : (deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
      (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero (zeroIndex m)).op) ▷ NDelta.{u} n =
        (deltaPower (π.app (op (zeroIndex m))) n k).ι := by
    rw [h, eqToHom_refl, CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id]
  have : Mono ((ihom (NDelta.over.{u} I)).map
      (deltaPower (π.app (op (zeroIndex m))) n k).ι) := mono_ihom_map _ _
  unfold rowAlg
  rw [h']
  exact inf_fullSubcomplex_preimage_image _ _ _

/-- In the row at `(0, …, 0)`, the composite algebras with their maps in the row are the
composite algebras of the row. -/
theorem rowAlg_zeroIndex {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) :
    rowAlg π n k I (zeroIndex m) =
      compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I := by
  refine rowAlg_eq_compositeAlg π n k I (zeroIndex m) rfl ?_
  have h : toZero (zeroIndex m) = 𝟙 (zeroIndex m) := hom_zeroIndex_ext _ _
  rw [h, op_id, CategoryTheory.Functor.map_id]
  rfl

end HigherCat
