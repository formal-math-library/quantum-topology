import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.CoherentStrictFamily
import Canon.Lemmas.HigherCat.FibreTower
import Canon.Lemmas.HigherCat.WalkingCellBoundary

/-!
# Strictly globular n-uple simplicial spaces

In a strictly globular n-uple simplicial space two morphisms of multi-indices that agree up to a
direction in which they are constant act in the same way.  So every simplex of a level is strictly
the value of a family on the walking cell of the multi-index, naturally in the multi-index.

## Main definitions and results

* `HigherCat.NUpleSimplicialSpace.IsStrictlyGlobular X`.
* `HigherCat.NUpleSimplicialSpace.IsStrictlyGlobular.toCells hX K`: the map from the level `K` to
  the homotopy coherent natural transformations out of the walking cell.
* `HigherCat.NUpleSimplicialSpace.IsStrictlyGlobular.isEssentiallyConstant`: the globularity
  condition on n-fold Segal spaces.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n}

/-- Morphisms of multi-indices that are identified in the walking cells act in the same way. -/
def IsStrictlyGlobular (X : NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ ⦃l k : Fin n → SimplexCategory⦄ ⦃f g : l ⟶ k⦄, CellRel f g → X.map f.op = X.map g.op

namespace IsStrictlyGlobular

variable (hX : X.IsStrictlyGlobular)

/-- The images of the simplices of a level under the morphisms of multi-indices, as a family on the
walking cell. -/
def cellFamily (K : Fin n → SimplexCategory) :
    NaturalFamily ((cellSet n).obj K ⋙ uliftFunctor.{u, 0}) (X.obj (op K)) X where
  map p := Quot.lift (fun f => X.map f.op) (fun _ _ h => hX h) p.down
  map_map a p := by
    obtain ⟨⟨f⟩⟩ := p
    exact X.map_comp f.op a

/-- The map from a level to the transformations out of the walking cell. -/
def toCells (K : Fin n → SimplexCategory) : X.obj (op K) ⟶
    coherentNat (((cellSet n).obj K ⋙ uliftFunctor.{u, 0}) ⋙ discrete) X :=
  (hX.cellFamily K).toCoherentNat

/-- The map is natural in the multi-index. -/
theorem map_toCells {K K' : Fin n → SimplexCategory} (v : K ⟶ K') :
    X.map v.op ≫ hX.toCells K =
      hX.toCells K' ≫ coherentNat.res (Functor.whiskerRight ((cellSet n).map v) _) X := by
  rw [toCells, toCells, NaturalFamily.comp_toCoherentNat, NaturalFamily.toCoherentNat_res]
  refine congrArg NaturalFamily.toCoherentNat (NaturalFamily.ext fun p => ?_)
  obtain ⟨⟨f⟩⟩ := p
  exact (X.map_comp v.op f.op).symm

include hX in
/-- A strictly globular n-uple simplicial space is essentially constant in the directions after one
with index `0`. -/
theorem isEssentiallyConstant (i : Fin n) (k : Fin n → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ X) := by
  intro a
  have hf (g : a ⟶ a) (j : Fin n) (hj : j ≤ i) : (freezeFunctor i k).map g j = 𝟙 _ := by
    have h (G : (Fin n → SimplexCategory) ⥤ SimplexCategory) (c : SimplexCategory)
        (hG : G = (Functor.const _).obj c) : G.map g = 𝟙 _ := by
      subst hG
      rfl
    rcases hj.lt_or_eq with hj | hj
    · exact h _ (k j) (if_pos hj)
    · exact h _ ⦋0⦌ ((if_neg hj.not_lt).trans (if_pos hj))
  have h0 (x : SimplexCategory) (hx : x = ⦋0⦌) : ∃ c, 𝟙 x = x.const x c := by
    subst hx
    exact ⟨0, Subsingleton.elim _ _⟩
  let z : zeroIndex n ⟶ a := fun j => SimplexCategory.const ⦋0⦌ (a j) 0
  have hz : z ≫ toZero a = 𝟙 _ := funext fun j => Subsingleton.elim _ _
  have h : ((freezeFunctor i k).op ⋙ X).map (toZero a ≫ z).op = 𝟙 _ := by
    refine (hX (g := 𝟙 _) ⟨i, fun j hj => hf _ j hj, ?_⟩).trans (X.map_id _)
    rw [hf _ i le_rfl]
    exact h0 _ (by simp [freezeFunctor])
  have : IsIso (((freezeFunctor i k).op ⋙ X).map (toZero a).op) :=
    ⟨((freezeFunctor i k).op ⋙ X).map z.op, by rw [← Functor.map_comp, ← op_comp, hz, op_id,
      CategoryTheory.Functor.map_id], by rw [← Functor.map_comp, ← op_comp, h]⟩
  exact isWeakEquivalence_of_isIso _

end IsStrictlyGlobular

end HigherCat.NUpleSimplicialSpace
