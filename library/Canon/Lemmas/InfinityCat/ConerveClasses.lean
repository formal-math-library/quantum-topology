import Canon.Lemmas.InfinityCat.CechConerveUnique
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Čech conerves of one morphism have isomorphic classes

Any two augmented Čech conerves of one morphism of a quasicategory give isomorphic functors on
the augmented simplex category after any map to the nerve of a category.

## Main results

* `InfinityCat.IsAugmentedCechConerve.nonempty_iso`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

/-- Two augmented Čech conerves of one morphism have isomorphic classes in every category to whose
nerve the quasicategory maps. -/
theorem IsAugmentedCechConerve.nonempty_iso {D : SSet.{u}} [Quasicategory D] {a b : D _⦋0⦌}
    {f : Edge a b} {X X' : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ D}
    (hX : IsAugmentedCechConerve f X) (hX' : IsAugmentedCechConerve f X') {E : Type u}
    [Category.{u} E] (ν : D ⟶ nerve E) :
    Nonempty (functorOfNerveMap (X ≫ ν) ≅ functorOfNerveMap (X' ≫ ν)) := by
  obtain ⟨θ⟩ := hX.nonempty_iso_hoFunctor hX'
  refine ⟨NatIso.ofComponents
    (fun x => (indexFunctor ν).mapIso (θ.app (hoObj (nerveEquiv.symm x)))) fun {x y} g => ?_⟩
  have h := (indexFunctor ν).congr_map
    (θ.hom.naturality (homMk (nerve.edgeMk g).toTruncated))
  exact (congrArg (· ≫ _) (indexFunctor_map ν ((nerve.edgeMk g).map X)).symm).trans
    (((indexFunctor ν).map_comp _ _).symm.trans (h.trans (((indexFunctor ν).map_comp _ _).trans
      (congrArg (_ ≫ ·) (indexFunctor_map ν ((nerve.edgeMk g).map X'))))))

end InfinityCat
