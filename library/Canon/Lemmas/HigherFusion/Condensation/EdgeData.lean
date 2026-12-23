import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.Suspension

/-!
# Arrows given by their values at the edges

For a simplicial set `N`, a 2-uple simplicial space whose level `(a, b)` is the set of functions
from the edges of the simplex `a` to the `b`-simplices of `N`. A map into it is a map of the
spaces of arrows into `N`, so it tests which arrows of a presentation condense onto which.

## Main definitions

* `HigherFusion.edgeData N`: the space.
* `HigherFusion.toEdgeData r`: the map into it given by a map `r` on the level `1`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

/-- The functions from the edges of the first entry to the simplices of `N` at the second. -/
def edgeDataPresheaf (N : SSet.{u}) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj K := (⦋1⦌ ⟶ K.unop 0) → N.obj (op (K.unop 1))
  map {K K'} f := ↾fun F g => N.map (f.unop 1).op (F (g ≫ f.unop 0))
  map_id K := by
    ext F g
    change N.map (𝟙 (K.unop 1)).op (F (g ≫ 𝟙 (K.unop 0))) = F g
    rw [Category.comp_id, op_id, N.map_id]
    rfl
  map_comp {K K' K''} f f' := by
    ext F g
    change N.map (f'.unop 1 ≫ f.unop 1).op (F (g ≫ f'.unop 0 ≫ f.unop 0)) =
      N.map (f'.unop 1).op (N.map (f.unop 1).op (F ((g ≫ f'.unop 0) ≫ f.unop 0)))
    rw [op_comp, N.map_comp, Category.assoc]
    rfl

/-- The 2-uple simplicial space of functions on edges, with discrete levels. -/
def edgeData (N : SSet.{u}) : NUpleSimplicialSpace.{u} 2 :=
  edgeDataPresheaf N ⋙ HigherCat.discrete

/-- The multi-index map given by an edge of the first entry and the identity of the second. -/
def edgeHom {K : Fin 2 → SimplexCategory} (g : ⦋1⦌ ⟶ K 0) :
    (consFunctor 1).obj (⦋1⦌, restIndex K) ⟶ K :=
  fun l => Fin.cases (motive := fun l => (consFunctor 1).obj (⦋1⦌, restIndex K) l ⟶ K l) g
    (fun j => 𝟙 (K j.succ)) l

/-- The morphism of the remaining entries given by one of multi-indices. -/
abbrev restEdgeHom {K K' : Fin 2 → SimplexCategory} (f : K' ⟶ K) :
    (consFunctor 1).obj (⦋1⦌, restIndex K') ⟶ (consFunctor 1).obj (⦋1⦌, restIndex K) :=
  (consFunctor 1).map ((𝟙 ⦋1⦌, restHom f) : (⦋1⦌, restIndex K') ⟶ (⦋1⦌, restIndex K))

/-- The edge maps commute with morphisms of multi-indices. -/
theorem restEdgeHom_edgeHom {K K' : Fin 2 → SimplexCategory} (f : K' ⟶ K) (g : ⦋1⦌ ⟶ K' 0) :
    restEdgeHom f ≫ edgeHom (g ≫ f 0) = edgeHom g ≫ f := by
  funext l
  induction l using Fin.cases with
  | zero => exact Category.id_comp (g ≫ f 0)
  | succ j => exact (Category.comp_id (f j.succ)).trans (Category.id_comp (f j.succ)).symm

/-- The map into the functions on edges given by a map on the spaces of arrows. -/
def toEdgeData {N : SSet.{u}} {X : NUpleSimplicialSpace.{u} 2}
    (r : X.curry _⦋1⦌ ⟶ discreteSpace.obj N) : X ⟶ edgeData N where
  app K :=
    { app := fun L => ↾fun x g =>
        (r.app (op (restIndex K.unop))).app L ((X.map (edgeHom g).op).app L x)
      naturality := fun L L' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => funext fun g => ?_
        change (r.app (op (restIndex K.unop))).app L'
            ((X.map (edgeHom g).op).app L' ((X.obj K).map θ x)) =
          (r.app (op (restIndex K.unop))).app L ((X.map (edgeHom g).op).app L x)
        rw [NatTrans.naturality_apply (X.map (edgeHom g).op) θ x]
        exact NatTrans.naturality_apply (r.app _) θ _ }
  naturality K K' f := by
    ext L x
    funext g
    change (r.app (op (restIndex K'.unop))).app L
        ((X.map (edgeHom g).op).app L ((X.map f).app L x)) =
      N.map (f.unop 1).op ((r.app (op (restIndex K.unop))).app L
        ((X.map (edgeHom (g ≫ f.unop 0)).op).app L x))
    have h₁ : (X.map (edgeHom g).op).app L ((X.map f).app L x) =
        (X.map (restEdgeHom f.unop).op).app L
          ((X.map (edgeHom (g ≫ f.unop 0)).op).app L x) := by
      change ((X.map f ≫ X.map (edgeHom g).op).app L) x =
        ((X.map (edgeHom (g ≫ f.unop 0)).op ≫ X.map (restEdgeHom f.unop).op).app L) x
      rw [← X.map_comp, ← X.map_comp, ← op_comp, restEdgeHom_edgeHom]
      rfl
    rw [h₁]
    have h := congrArg (fun t => t.app L ((X.map (edgeHom (g ≫ f.unop 0)).op).app L x))
      (r.naturality (restHom f.unop).op)
    exact h

end HigherFusion
