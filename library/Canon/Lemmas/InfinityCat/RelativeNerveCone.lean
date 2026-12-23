import Canon.Export.Higher.RelativeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The map of a cone into a relative nerve

A cone `α` from a simplicial set `C` on a diagram `G` over a category `I` gives a map over the
nerve of `I` from the constant family `C × N(I)` to the nerve of `I` relative to `G`.

## Main definitions

* `InfinityCat.relativeNerveCone α`: this map, with `InfinityCat.relativeNerveCone_proj`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

open Export (RelativeNerveSimplex relativeNerve)

variable {I : Type u} [SmallCategory I] {G : I ⥤ SSet.{u}} {C : SSet.{u}}

/-- The map from the constant family at `C` to the relative nerve of `G` given by a cone. -/
def relativeNerveCone (α : (Functor.const I).obj C ⟶ G) : C ⊗ nerve I ⟶ relativeNerve G where
  app n := ↾fun p =>
    ({ chain := p.2
       family := fun k θ => (α.app _).app (op k) (C.map θ.op p.1)
       compat := fun k l ψ θ => by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app
          (α.naturality (p.2.map (homOfLE (θ.toOrderHom.monotone
            (Fin.le_last (ψ.toOrderHom (Fin.last l.len))))))) (op l)) (C.map (ψ ≫ θ).op p.1)
        refine h.symm.trans ?_
        change (α.app _).app (op l) (C.map (ψ ≫ θ).op p.1) =
          (G.obj _).map ψ.op ((α.app _).app (op k) (C.map θ.op p.1))
        rw [op_comp, Functor.map_comp_apply]
        exact NatTrans.naturality_apply (α.app _) ψ.op _ } : RelativeNerveSimplex G n.unop)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => RelativeNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k => funext fun θ => ?_)
      change (α.app _).app (op k) (C.map θ.op (C.map φ p.1)) =
        (α.app _).app (op k) (C.map (θ ≫ φ.unop).op p.1)
      rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]

/-- The map of a cone lies over the nerve. -/
theorem relativeNerveCone_proj (α : (Functor.const I).obj C ⟶ G) :
    relativeNerveCone α ≫ relativeNerve.proj G = snd C (nerve I) :=
  rfl

end InfinityCat
