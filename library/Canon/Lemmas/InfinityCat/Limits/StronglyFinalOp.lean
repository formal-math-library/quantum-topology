import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Strongly final vertices and terminal vertices

Reversing simplices exchanges strongly final and strongly initial vertices.  So in a quasicategory
a vertex is strongly final exactly when its mapping spaces from all vertices are contractible,
dually to Lurie, *Higher topos theory*, Corollary 1.2.12.5.

## Main results

* `InfinityCat.isStronglyFinal_iff_isStronglyInitial_op`
* `InfinityCat.isStronglyFinal_iff_isHomTerminal`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {Y : SSet.{u}}

/-- A map out of the boundary of a simplex, read with all simplices reversed. -/
noncomputable def boundaryReverse {n : ℕ} (f : (∂Δ[n] : SSet.{u}) ⟶ Y) :
    (∂Δ[n] : SSet.{u}) ⟶ Y.op where
  app m := ↾fun x => opObjEquiv.symm (f.app m
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.rev.map (stdSimplex.objEquiv x.1)),
      fun h => x.2 fun i => by
        obtain ⟨j, hj⟩ := h i.rev
        exact ⟨j.rev, Fin.rev_injective hj⟩⟩)
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg opObjEquiv.symm ?_
    refine Eq.trans (congrArg (f.app m') (Subtype.ext ?_))
      (NatTrans.naturality_apply f (SimplexCategory.rev.map φ.unop).op _)
    exact congrArg stdSimplex.objEquiv.symm
      (SimplexCategory.rev.map_comp φ.unop (stdSimplex.objEquiv x.1))

/-- A map out of a simplex, read with all simplices reversed. -/
noncomputable def simplexReverse {n : ℕ} (f : Δ[n] ⟶ Y) : (Δ[n] : SSet.{u}) ⟶ Y.op :=
  (stdSimplexOpIso n).inv ≫ opFunctor.map f

/-- Reversal commutes with restriction to the boundary. -/
theorem boundary_ι_comp_simplexReverse {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ Y) :
    ∂Δ[n].ι ≫ simplexReverse f = boundaryReverse (∂Δ[n].ι ≫ f) :=
  rfl

/-- Reversing the boundary twice gives the map back. -/
theorem boundaryReverse_boundaryReverse {n : ℕ} (f : (∂Δ[n] : SSet.{u}) ⟶ Y) :
    boundaryReverse (boundaryReverse f) ≫ (opFunctorCompOpFunctorIso.hom.app Y) = f := by
  ext m x
  refine congrArg (f.app m) (Subtype.ext ?_)
  exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
    (stdSimplex.objEquiv.symm_apply_apply _)

/-- Reversal exchanges the first and the last vertices. -/
theorem boundaryReverse_app_vertex {n : ℕ} (f : (∂Δ[n + 1] : SSet.{u}) ⟶ Y) (i : Fin (n + 2)) :
    (boundaryReverse f).app _ (boundaryVertex n i) =
      opObjEquiv.symm (f.app _ (boundaryVertex n i.rev)) := by
  refine congrArg (fun z => opObjEquiv.symm (f.app (op ⦋0⦌) z)) (Subtype.ext ?_)
  exact stdSimplex.ext _ _ fun _ => rfl

/-- **A vertex is strongly final exactly when it is strongly initial in the opposite.** -/
theorem isStronglyFinal_iff_isStronglyInitial_op (x : Y _⦋0⦌) :
    IsStronglyFinal x ↔ IsStronglyInitial (X := Y.op) (opObjEquiv.symm x) := by
  constructor
  · intro h n σ hσ
    obtain ⟨τ, hτ⟩ := h n (boundaryReverse σ ≫ opFunctorCompOpFunctorIso.hom.app Y) (by
      change opObjEquiv (opObjEquiv ((boundaryReverse σ).app _ (boundaryVertex n _))) = x
      rw [boundaryReverse_app_vertex, Fin.rev_last, hσ]
      rfl)
    refine ⟨simplexReverse τ, ?_⟩
    rw [boundary_ι_comp_simplexReverse, hτ]
    ext m z
    refine congrArg (σ.app m) (Subtype.ext ?_)
    exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
      (stdSimplex.objEquiv.symm_apply_apply _)
  · intro h n σ hσ
    obtain ⟨τ, hτ⟩ := h n (boundaryReverse σ) (by
      rw [boundaryReverse_app_vertex, Fin.rev_zero, hσ])
    refine ⟨simplexReverse τ ≫ opFunctorCompOpFunctorIso.hom.app Y, ?_⟩
    rw [← Category.assoc, boundary_ι_comp_simplexReverse, hτ, boundaryReverse_boundaryReverse]

/-- **In a quasicategory the strongly final vertices are those with contractible mapping spaces
from all vertices.** -/
theorem isStronglyFinal_iff_isHomTerminal [Quasicategory Y] (x : Y _⦋0⦌) :
    IsStronglyFinal x ↔ IsHomTerminal Y x := by
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  rw [isStronglyFinal_iff_isStronglyInitial_op, isHomTerminal_iff_isHomInitial_op]
  exact ⟨IsStronglyInitial.isHomInitial, isStronglyInitial_of_isHomInitial⟩

end InfinityCat
