import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap
import Canon.Lemmas.HigherCat.Proofs.DiscreteHomNerve

/-!
# The 1-categories are the ordinary categories

A 1-category, in the model of complete Segal spaces, is levelwise weakly equivalent to the
classification diagram of a category, its homotopy category.

## Main results

* `HigherCat.isNCategory_one_iff_exists_isoNerve`
-/

universe u

open CategoryTheory Opposite HigherFusion.Condensation

namespace HigherCat

open NUpleSimplicialSpace

/-- **The 1-categories are the ordinary categories**: an `(∞, 1)`-category is a 1-category exactly
when it is levelwise weakly equivalent to the classification diagram of a category. -/
theorem isNCategory_one_iff_exists_isoNerve {X : NUpleSimplicialSpace.{u} 1}
    (hX : IsInftyNCategory X) :
    IsNCategory X ↔ ∃ (C : Type u) (_ : SmallCategory C) (φ : X ⟶ ofSimplicial.obj (isoNerve C)),
      ∀ K, IsWeakEquivalence (φ.app K) := by
  constructor
  · intro h
    obtain ⟨φ, hφ, -⟩ := exists_isWeakEquivalence_isoNerve_hoCat hX fun x y => (h.2 x y).2
    exact ⟨hoCat X, inferInstance, φ, hφ⟩
  · rintro ⟨C, _, φ, hφ⟩
    have hC : IsCompleteNFoldSegal (ofSimplicial.obj (isoNerve C)) :=
      (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_isoNerve C)
    have h : IsNCategory (ofSimplicial.obj (isoNerve C)) :=
      ⟨hC, fun x y => ⟨isCompleteNFoldSegal_homSpace hC x y,
        isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve C x y⟩⟩
    exact (isTruncatedMap_id_iff_isNCategory hX).1 (isTruncatedMap_id_of_levelwise φ
      (fun _ => hX.2.1 _) (fun _ => hC.2.1 _) hφ ((isTruncatedMap_id_iff_isNCategory hC).2 h))

end HigherCat
