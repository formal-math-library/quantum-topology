import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CompStructTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The two ends of a cylinder

The simplices of `K ⊗ Δ[1]` that lie at one of the two ends form a simplicial subset, and maps
out of its product with a simplicial set `T` are pairs of maps out of `K ⊗ T`.

## Main definitions and results

* `SSet.cylinderEnds`, `SSet.cylinderEnds.incl`.
* `SSet.cylinderEnds.desc`: the map with two given restrictions.
* `SSet.cylinderEnds.glue`: the map out of the ends alone.
* `SSet.cylinderEnds.hom_ext`, `SSet.cylinderEnds.hom_ext₀`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

/-- The two ends of the cylinder on `K`. -/
def cylinderEnds (K : SSet.{u}) : (K ⊗ Δ[1]).Subcomplex where
  obj _ := {z | ∀ i, stdSimplex.asOrderHom z.2 i = stdSimplex.asOrderHom z.2 0}
  map f _ hz i := (hz (f.unop.toOrderHom i)).trans (hz (f.unop.toOrderHom 0)).symm

namespace cylinderEnds

variable {K T X : SSet.{u}}

/-- The inclusion of the end at `j`. -/
noncomputable def incl (K : SSet.{u}) (j : Fin 2) : K ⟶ (cylinderEnds K : SSet.{u}) :=
  Subcomplex.lift (lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm j))) (by
    rintro d _ ⟨x, rfl⟩ i
    rfl)

/-- The end at `j` in the cylinder. -/
@[reassoc (attr := simp)]
theorem incl_ι (K : SSet.{u}) (j : Fin 2) :
    incl K j ≫ (cylinderEnds K).ι = lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm j)) :=
  Subcomplex.lift_ι _ _

/-- Every simplex of the ends lies in one of them. -/
theorem eq_incl {d : SimplexCategoryᵒᵖ} (z : (cylinderEnds K : SSet.{u}).obj d) :
    z = (incl K (stdSimplex.asOrderHom z.1.2 0)).app d z.1.1 :=
  Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun i => z.2 i))

/-- Two maps out of the ends times `T` are equal if they are equal on both. -/
theorem hom_ext {g g' : (cylinderEnds K : SSet.{u}) ⊗ T ⟶ X}
    (h : ∀ j, incl K j ▷ T ≫ g = incl K j ▷ T ≫ g') : g = g' := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  have e : z = ((incl K (stdSimplex.asOrderHom z.1.1.2 0)).app d z.1.1.1, z.2) :=
    Prod.ext (eq_incl z.1) rfl
  rw [e]
  exact congrArg (fun φ => φ.app d (z.1.1.1, z.2)) (h _)

/-- The map out of the ends times `T` with given restrictions. -/
def desc (f : Fin 2 → (K ⊗ T ⟶ X)) : (cylinderEnds K : SSet.{u}) ⊗ T ⟶ X where
  app d := ↾fun z => (f (stdSimplex.asOrderHom z.1.1.2 0)).app d (z.1.1.1, z.2)
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    have h := NatTrans.naturality_apply (f (stdSimplex.asOrderHom z.1.1.2 0)) φ
      ((z.1.1.1, z.2) : (K ⊗ T : SSet.{u}).obj d)
    refine Eq.trans ?_ h
    exact congrArg (fun j => (f j).app d' ((K ⊗ T : SSet.{u}).map φ (z.1.1.1, z.2)))
      (z.1.2 (φ.unop.toOrderHom 0))

/-- The restriction of the map to the end at `j`. -/
@[reassoc (attr := simp)]
theorem incl_desc (f : Fin 2 → (K ⊗ T ⟶ X)) (j : Fin 2) : incl K j ▷ T ≫ desc f = f j :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The map out of the ends with given restrictions. -/
def glue (f : Fin 2 → (K ⟶ X)) : (cylinderEnds K : SSet.{u}) ⟶ X where
  app d := ↾fun z => (f (stdSimplex.asOrderHom z.1.2 0)).app d z.1.1
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    have h := NatTrans.naturality_apply (f (stdSimplex.asOrderHom z.1.2 0)) φ z.1.1
    refine Eq.trans ?_ h
    exact congrArg (fun j => (f j).app d' (K.map φ z.1.1)) (z.2 (φ.unop.toOrderHom 0))

/-- The restriction of the map to the end at `j`. -/
@[reassoc (attr := simp)]
theorem incl_glue (f : Fin 2 → (K ⟶ X)) (j : Fin 2) : incl K j ≫ glue f = f j :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Two maps out of the ends are equal if they are equal on both. -/
theorem hom_ext₀ {g g' : (cylinderEnds K : SSet.{u}) ⟶ X}
    (h : ∀ j, incl K j ≫ g = incl K j ≫ g') : g = g' := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  rw [eq_incl z]
  exact congrArg (fun φ : K ⟶ X => φ.app d z.1.1) (h _)

end cylinderEnds

end SSet
