/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.PartlyMarked.Basic

/-!
# The family of a pair of modules

Let `N` and `M` be modules over a symmetric monoidal infinity-category `V`.  Over the finite sets
with some of two marked points there is a family with `V` over the sets without marks, `N` and `M`
over those with one mark, and the pairs of objects of the two modules over those with both.  A pair
goes to its first member if the second mark is lost.

## Main definitions

* `InfinityCat.PartlyMarked.keepOnly a`: all marks but `a` are lost.
* `InfinityCat.PairFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- All marks but `a` are lost. -/
def PartlyMarked.keepOnly {ι : Type} [DecidableEq ι] (a : ι) : ofMarked.{u} (ι := ι) ⟶
    MarkedFin.relabel (fun b => if b = a then some () else none) ⋙ ofMark a where
  app x := ⟨MarkedPos.elem, Set.subset_univ _, fun _ _ h => by cases h⟩
  naturality x y f := Hom.ext (funext fun i => by
    change ((f i).lose {a}).bind MarkedPos.elem = ((f i).relabel _).relabel fun _ => some a
    rcases f i with _ | b | j
    · rfl
    · change _ = MarkedPos.relabel _ ((if b = a then some () else none : Option Unit).map Sum.inl)
      by_cases hb : b = a
      · subst hb
        rw [MarkedPos.lose_marked (Set.mem_singleton b), if_pos rfl]
        rfl
      · rw [MarkedPos.lose_marked_of_notMem (A := {a}) hb, if_neg hb]
        rfl
    · rfl)

variable {V N M : SSet.{u}} (q : V ⟶ NFin.{u}) (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
  (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V)

/-- A family over the finite sets with some of two marked points that joins the pairs of objects of
two modules to their members and to the algebra. -/
structure PairFamily where
  /-- The objects of the family. -/
  total : SSet.{u}
  /-- The map to the sets with marks. -/
  proj : total ⟶ nerve (PartlyMarked.{u} (Fin 2))
  isCoCartesianFibration : IsCoCartesianFibration proj
  /-- The map to the algebra. -/
  toAlgebra : total ⟶ V
  toAlgebra_comp : toAlgebra ≫ q = proj ≫ nerveMap PartlyMarked.collapse
  isCoCartesianEdge_toAlgebra : ∀ e, IsCoCartesianEdge proj e →
    IsCoCartesianEdge q (toAlgebra.app _ e)
  /-- The objects without marks. -/
  ofAlgebra : V ⟶ total
  isPullback_ofAlgebra : IsPullback ofAlgebra q proj (nerveMap PartlyMarked.ofPointed)
  ofAlgebra_toAlgebra : ofAlgebra ≫ toAlgebra = 𝟙 V
  /-- The objects with the first mark. -/
  ofFst : N ⟶ total
  isPullback_ofFst : IsPullback ofFst sN proj (nerveMap (PartlyMarked.ofMark 0))
  ofFst_toAlgebra : ofFst ≫ toAlgebra = rN
  /-- The objects with the second mark. -/
  ofSnd : M ⟶ total
  isPullback_ofSnd : IsPullback ofSnd sM proj (nerveMap (PartlyMarked.ofMark 1))
  ofSnd_toAlgebra : ofSnd ≫ toAlgebra = rM
  /-- The objects with both marks. -/
  ofPair : modulePairs sN rN sM rM ⟶ total
  isPullback_ofPair : IsPullback ofPair (bilinearDomain.toBase sN rN sM rM) proj
    (nerveMap PartlyMarked.ofMarked)
  ofPair_toAlgebra : ofPair ≫ toAlgebra = bilinearDomain.toAlgebra sN rN sM rM
  /-- The map from a pair to its first member. -/
  keepFst : modulePairs sN rN sM rM ⊗ Δ[1] ⟶ total
  ι₀_keepFst : ι₀ ≫ keepFst = ofPair
  ι₁_keepFst : ι₁ ≫ keepFst = bilinearDomain.fstVar sN rN sM rM ≫ ofFst
  keepFst_proj : keepFst ≫ proj =
    bilinearDomain.toBase sN rN sM rM ▷ Δ[1] ≫ nerveHomotopy (PartlyMarked.keepOnly 0)
  isCoCartesianEdge_keepFst : ∀ x : (modulePairs sN rN sM rM) _⦋0⦌,
    IsCoCartesianEdge proj (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ keepFst))
  /-- The map from a pair to its second member. -/
  keepSnd : modulePairs sN rN sM rM ⊗ Δ[1] ⟶ total
  ι₀_keepSnd : ι₀ ≫ keepSnd = ofPair
  ι₁_keepSnd : ι₁ ≫ keepSnd = bilinearDomain.sndVar sN rN sM rM ≫ ofSnd
  keepSnd_proj : keepSnd ≫ proj =
    bilinearDomain.toBase sN rN sM rM ▷ Δ[1] ≫ nerveHomotopy (PartlyMarked.keepOnly 1)
  isCoCartesianEdge_keepSnd : ∀ x : (modulePairs sN rN sM rM) _⦋0⦌,
    IsCoCartesianEdge proj (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ keepSnd))

end InfinityCat
