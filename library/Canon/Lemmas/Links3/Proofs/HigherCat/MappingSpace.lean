import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Lemmas.Links3.SegalSpace.MappingSpace

/-!
# Mapping spaces of multi-simplicial spaces: two versions that agree

A proof of the library defines the mapping spaces of a multi-simplicial space by the source and the
target of arrows, `Canon.MultiSimplicialSpace.Hom`. They are the official mapping spaces
`Published3.SegalSpace.mappingSpace`, with the same inclusion in the space of all arrows, the same
induced maps and the same identities.

## Main definitions

* `Published3.Links.MappingSpace.homIso`: the isomorphism of the mapping spaces.

## Main results

* `Published3.Links.MappingSpace.mem_homSubcomplex_iff`: the levels agree.
* `Published3.Links.MappingSpace.homIso_hom_comp_ι`: so do the inclusions.
* `Published3.Links.MappingSpace.objMap_homIso_identity`: so do the identities.
* `Published3.Links.MappingSpace.mapHom_comp_homIso`: so do the induced maps.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace Published3.Links.MappingSpace

open Canon.MultiSimplicialSpace (Hom homSubcomplex homι mapHom identity objectSimplex)
open SegalSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The image of an object in the levels of objects of the two slices. -/
theorem sliceIso_objectSimplex (x : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((sliceIso X).hom.app (op ⦋0⦌)).app k).app (op ⦋0⦌) (objectSimplex (X := X) x k.unop) =
      objectImage X x k := by
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) x = (X.map _).app (op ⦋0⦌) x
  rw [← X.map_comp]
  congr 3

/-- **The levels.** An arrow of a level runs from `x` to `y` exactly when it is a chain through `x`
and `y`. -/
theorem mem_homSubcomplex_iff (x y : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ)
    {m : SimplexCategoryᵒᵖ} (σ : (((Canon.MultiSimplicialSpace.slice X).obj (op ⦋1⦌)).obj k).obj m) :
    σ ∈ (homSubcomplex (X := X) x y k.unop).obj m ↔
      (((sliceIso X).hom.app (op ⦋1⦌)).app k).app m σ ∈ (chainSpace.level X ![x, y] k).obj m := by
  have h : ∀ (i j : Fin 2) (z : X.Obj), SimplexCategory.δ i = SimplexCategory.const ⦋0⦌ ⦋1⦌ j →
      ((((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.δ i).op).app k).app m σ ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex (X := X) z k.unop)).obj m ↔
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app k).app m
          ((((sliceIso X).hom.app (op ⦋1⦌)).app k).app m σ) =
        ((X.curry _⦋0⦌).obj k).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
          (objectImage X z k)) := by
    intro i j z hij
    let Φ := ((sliceIso X).hom.app (op ⦋0⦌)).app k
    have hΦ : Function.Injective (Φ.app m) := ((isIso_iff_bijective (Φ.app m)).1 inferInstance).1
    have h1 : Φ.app m ((((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.δ i).op).app
        k).app m σ) = ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app k).app m
          ((((sliceIso X).hom.app (op ⦋1⦌)).app k).app m σ) := by
      rw [← hij]
      exact congrArg (fun α => (α.app k).app m σ)
        ((sliceIso X).hom.naturality (SimplexCategory.δ i).op)
    rw [mem_ofSimplex_point_iff, ← h1, ← hΦ.eq_iff, NatTrans.naturality_apply,
      ← sliceIso_objectSimplex]
  rw [mem_level_iff, Fin.forall_fin_two]
  exact and_congr (h 1 0 x (by decide)) (h 0 1 y (by decide))

/-- The two comparisons of the slices are inverse to each other on simplices. -/
theorem sliceIso_inv_hom_apply (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    {m : SimplexCategoryᵒᵖ} (σ : ((X.curry.obj a).obj k).obj m) :
    (((sliceIso X).hom.app a).app k).app m ((((sliceIso X).inv.app a).app k).app m σ) = σ :=
  congrArg (fun α => ((α.app a).app k).app m σ) (sliceIso X).inv_hom_id

/-- The two comparisons of the slices are inverse to each other on simplices. -/
theorem sliceIso_hom_inv_apply (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    {m : SimplexCategoryᵒᵖ}
    (σ : (((Canon.MultiSimplicialSpace.slice X).obj a).obj k).obj m) :
    (((sliceIso X).inv.app a).app k).app m ((((sliceIso X).hom.app a).app k).app m σ) = σ :=
  congrArg (fun α => ((α.app a).app k).app m σ) (sliceIso X).hom_inv_id

/-- **The mapping spaces.** The mapping space of a proof of the library is the official one. -/
def homIso (x y : X.Obj) : Hom (X := X) x y ≅ mappingSpace X x y :=
  NatIso.ofComponents
    (fun k =>
      { hom := SSet.Subcomplex.lift ((homSubcomplex (X := X) x y k.unop).ι ≫
          ((sliceIso X).hom.app (op ⦋1⦌)).app k) (by
            rintro m _ ⟨⟨σ, hσ⟩, rfl⟩
            exact (mem_homSubcomplex_iff x y k σ).1 hσ)
        inv := SSet.Subcomplex.lift ((chainSpace.level X ![x, y] k).ι ≫
          ((sliceIso X).inv.app (op ⦋1⦌)).app k) (by
            rintro m _ ⟨⟨σ, hσ⟩, rfl⟩
            refine (mem_homSubcomplex_iff x y k _).2 ?_
            have h := sliceIso_inv_hom_apply (op ⦋1⦌) k σ
            exact h.symm ▸ hσ)
        hom_inv_id := by
          ext m σ
          exact Subtype.ext (sliceIso_hom_inv_apply (op ⦋1⦌) k σ.1)
        inv_hom_id := by
          ext m σ
          exact Subtype.ext (sliceIso_inv_hom_apply (op ⦋1⦌) k σ.1) })
    fun {k k'} f => by
      ext m σ
      exact Subtype.ext (congrArg (fun α => α.app m σ.1)
        (((sliceIso X).hom.app (op ⦋1⦌)).naturality f))

/-- **The inclusions.** The mapping spaces are included in the same way in the space of all
arrows. -/
theorem homIso_hom_comp_ι (x y : X.Obj) :
    (homIso x y).hom ≫ chainSpace.ι ![x, y] =
      homι (X := X) x y ≫ (sliceIso X).hom.app (op ⦋1⦌) :=
  rfl

/-- **The identities.** The identity arrows of an object correspond. -/
theorem objMap_homIso_identity (x : X.Obj) :
    objMap (homIso x x).hom (identity (X := X) x) = mappingSpace.id X x := by
  refine Subtype.ext ?_
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) x = (X.map _ ≫ X.map _).app (op ⦋0⦌) x
  rw [← X.map_comp, ← X.map_comp]
  congr 3

/-- **The induced maps.** A map of spaces induces the same map of the mapping spaces. -/
theorem mapHom_comp_homIso {Y : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y) (x y : X.Obj) :
    mapHom (X := X) (Y := Y) F x y ≫ (homIso (objMap F x) (objMap F y)).hom =
      (homIso x y).hom ≫ chainSpace.map F (fun i => by fin_cases i <;> rfl) := by
  ext k m σ
  exact Subtype.ext (congrArg (fun α => (α.app k).app m σ.1) (sliceMap_comp_sliceIso F (op ⦋1⦌)))

end Published3.Links.MappingSpace
