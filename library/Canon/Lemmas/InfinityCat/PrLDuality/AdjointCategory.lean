import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.PrLDuality.AdjointComposition
import Canon.Lemmas.InfinityCat.PrLDuality.AdjointSpace
import Canon.Lemmas.InfinityCat.PrLDuality.FamilySimplices
import Mathlib.CategoryTheory.Enriched.Opposite

/-!
# The simplicial category of presentable infinity-categories and adjoint pairs

Presentable infinity-categories with the simplicial sets of adjoint pairs form a simplicial
category, with projections to the simplicial category of cocontinuous functors and to the
opposite of that of accessible functors preserving small limits.

## Main definitions

* `InfinityCat.AdjointObj` with its simplicial category structure.
* `InfinityCat.AdjointObj.toLeft`, `InfinityCat.AdjointObj.toRight`: the projections.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

namespace InfinityCat

/-- The presentable infinity-categories, as the objects of the simplicial category of adjoint
pairs. -/
def AdjointObj : Type (u + 1) :=
  PresentableObj.{w, u}

namespace AdjointObj

variable (X Y Z : AdjointObj.{w, u})

/-- The composition of simplices of adjoint pairs. -/
noncomputable def mappingComp :
    adjointSpace.{w, u} X Y ⊗ adjointSpace.{w, u} Y Z ⟶ adjointSpace.{w, u} X Z where
  app d := ↾fun p => AdjointFamily.comp p.1 p.2
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact (AdjointFamily.comp_restrict p.1 p.2 (SSet.stdSimplex.map φ.unop)).symm

/-- The identity vertex of adjoint pairs. -/
noncomputable def mappingId : 𝟙_ SSet.{u} ⟶ adjointSpace.{w, u} X X where
  app d := ↾fun _ => AdjointFamily.id X (SSet.stdSimplex.obj d.unop)
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    exact (AdjointFamily.id_restrict X (SSet.stdSimplex.map φ.unop)).symm

/-- Adjoint pairs between presentable infinity-categories. -/
noncomputable instance : Category.{u} AdjointObj.{w, u} where
  Hom X Y := (adjointSpace.{w, u} X Y) _⦋0⦌
  id X := AdjointFamily.id X _
  comp f g := AdjointFamily.comp f g
  id_comp f := AdjointFamily.id_comp f
  comp_id f := AdjointFamily.comp_id f
  assoc f g h := AdjointFamily.assoc f g h

/-- The simplicial category of adjoint pairs. -/
noncomputable instance : SimplicialCategory AdjointObj.{w, u} where
  Hom X Y := adjointSpace.{w, u} X Y
  id := mappingId
  comp := mappingComp
  id_comp X Y := by
    ext d a
    exact AdjointFamily.id_comp a
  comp_id X Y := by
    ext d a
    exact AdjointFamily.comp_id a
  assoc W X Y Z := by
    ext d ⟨a, b, c⟩
    exact AdjointFamily.assoc a b c
  homEquiv {X Y} := (SSet.unitHomEquiv (adjointSpace.{w, u} X Y)).symm
  homEquiv_id X := by
    refine (SSet.unitHomEquiv _).injective ?_
    rw [Equiv.apply_symm_apply]
    rfl
  homEquiv_comp {X Y Z} f g := by
    refine (SSet.unitHomEquiv _).injective ?_
    rw [Equiv.apply_symm_apply]
    refine congrArg₂ AdjointFamily.comp ?_ ?_
    · exact (ConcreteCategory.congr_hom ((adjointSpace.{w, u} X Y).map_id (op ⦋0⦌)) f).symm.trans
        (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (adjointSpace.{w, u} X Y).map φ.op f)
          (Subsingleton.elim _ _))
    · exact (ConcreteCategory.congr_hom ((adjointSpace.{w, u} Y Z).map_id (op ⦋0⦌)) g).symm.trans
        (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (adjointSpace.{w, u} Y Z).map φ.op g)
          (Subsingleton.elim _ _))

open TwoCells (funSimplex)

variable {X Y : PresentableObj.{w, u}}

/-- The simplex of left adjoints of a simplex of adjoint pairs. -/
noncomputable def leftSimplex {n : ℕ} (a : AdjointFamily.{w, u} X Y Δ[n]) :
    (PresentableObj.mappingSpace.{w, u} X Y : SSet.{u}) _⦋n⦌ :=
  ⟨funSimplex a.left, (funSimplex_mem_inf_iff _ a.left).2
    ⟨a.left_invertible, a.left_cocontinuous⟩⟩

/-- The simplex of right adjoints of a simplex of adjoint pairs. -/
noncomputable def rightSimplex {n : ℕ} (a : AdjointFamily.{w, u} X Y Δ[n]) :
    (PresentableObjR.mappingSpace.{w, u} Y X : SSet.{u}) _⦋n⦌ :=
  ⟨funSimplex a.right, (funSimplex_mem_inf_iff _ a.right).2
    ⟨a.right_invertible, a.right_isRightMap⟩⟩

variable (X Y)

/-- The map of mapping objects taking adjoint pairs to their left adjoints. -/
noncomputable def leftMap :
    adjointSpace.{w, u} X Y ⟶ (PresentableObj.mappingSpace.{w, u} X Y : SSet.{u}) where
  app d := ↾fun a => leftSimplex (n := d.unop.len) a
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
    exact (map_funSimplex φ.unop a.left).symm

/-- The map of mapping objects taking adjoint pairs to their right adjoints. -/
noncomputable def rightMap :
    adjointSpace.{w, u} X Y ⟶ (PresentableObjR.mappingSpace.{w, u} Y X : SSet.{u}) where
  app d := ↾fun a => rightSimplex (n := d.unop.len) a
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
    exact (map_funSimplex φ.unop a.right).symm

/-- The projection to the simplicial category of cocontinuous functors. -/
noncomputable def toLeft :
    EnrichedFunctor SSet.{u} AdjointObj.{w, u} PresentableObj.{w, u} where
  obj X := X
  map := leftMap
  map_id X := by
    ext d ⟨⟩
    refine Subtype.ext ?_
    apply Functor.functorHom_ext
    intro e f
    rfl
  map_comp X Y Z := by
    ext d ⟨a, b⟩
    refine Subtype.ext ?_
    apply Functor.functorHom_ext
    intro e f
    rfl

/-- The projection to the opposite of the simplicial category of accessible functors preserving
small limits. -/
noncomputable def toRight :
    EnrichedFunctor SSet.{u} AdjointObj.{w, u} (PresentableObjR.{w, u})ᵒᵖ where
  obj X := op X
  map := rightMap
  map_id X := by
    ext d ⟨⟩
    refine Subtype.ext ?_
    apply Functor.functorHom_ext
    intro e f
    rfl
  map_comp X Y Z := by
    ext d ⟨a, b⟩
    refine Subtype.ext ?_
    apply Functor.functorHom_ext
    intro e f
    rfl

end AdjointObj

end InfinityCat
