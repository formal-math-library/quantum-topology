import Canon.HigherFusion.Ribbon.TruncatedCategory
import Canon.Lemmas.HigherCat.HoCatNFoldSegal

/-!
# The morphisms of the truncation

The truncation of an `(∞, 1)`-category has its objects, and as morphisms the components of its
spaces of morphisms.

## Main results

* `HigherFusion.exists_truncation_hom_equiv`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherFusion

open HigherCat NUpleSimplicialSpace

/-- **The truncation of a twice delooped `(∞, 1)`-category has the components of the spaces of
morphisms as morphisms**: for a triple Segal space `Y` the arrows of the levels `(1, 1, •)` from
`x` to `y` give every morphism from `x` to `y`, and two arrows give the same one exactly when they
lie in one component. -/
theorem exists_truncation_hom_equiv {Y : NUpleSimplicialSpace.{u} (2 + 1)} (hY : IsNFoldSegal Y)
    (x y : ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).Obj) :
    ∃ e : SSet.π₀ ((((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).homSpace x y).obj
          (op (zeroIndex 0))) ≃ ((hoCat.mk x : BraidedTruncation Y) ⟶ hoCat.mk y),
      ∀ a, e (SSet.π₀.mk a) = hoCat.homMk a := by
  have h : IsNFoldSegal ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)) := (hY.curry_obj ⦋1⦌).curry_obj ⦋1⦌
  have key : ∀ a b : (((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).homSpace x y).Obj,
      hoCat.homMk a = hoCat.homMk b ↔ SSet.π₀.mk a = SSet.π₀.mk b := hoCat.homMk_eq_homMk_iff h
  have hs := Function.surjInv_eq (SSet.π₀.mk_surjective
    (X := (((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).homSpace x y).obj (op (zeroIndex 0))))
  refine ⟨Equiv.ofBijective (fun c => hoCat.homMk (Function.surjInv SSet.π₀.mk_surjective c))
    ⟨fun c d hcd => ?_, fun f => ?_⟩, fun a => (key _ a).2 (hs _)⟩
  · exact (hs c).symm.trans (((key _ _).1 hcd).trans (hs d))
  · obtain ⟨⟨a⟩, ha⟩ := (hoCat.bijective_homMk h x y).2 f
    exact ⟨SSet.π₀.mk a, ((key _ a).2 (hs _)).trans ha⟩

end HigherFusion
