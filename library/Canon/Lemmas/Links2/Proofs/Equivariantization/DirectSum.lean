import Canon.Lemmas.Links2.Equivariantization.DirectSum
import Canon.Lemmas.TensorCat.EquivariantFusion.Split

/-!
# Direct sums of equivariant objects

The proofs glue the direct sum of finitely many equivariant objects from its summands. It is the
official direct sum, with the same inclusions and projections.

## Main results

* `Published2.Links.EquivariantDirectSum.biproductObj_eq`: the equality of the objects.
* `Published2.Links.EquivariantDirectSum.eqToHom_comp_π`,
  `Published2.Links.EquivariantDirectSum.ι_comp_eqToHom`: it respects projections and inclusions.
-/

universe w v u

open CategoryTheory Limits TensorCat

namespace Published2.Links.EquivariantDirectSum

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {T : GroupAction G C} [∀ g, (T.F g).Additive] {J : Type} [Fintype J] (X : J → Equivariant T)
  [HasBiproduct fun j => (X j).obj]

/-- For every finite family `X` of equivariant objects whose underlying objects have a direct sum,
`TensorCat.Equivariant.biproductObj X` is `Published2.Equivariantization.directSum X`. -/
theorem biproductObj_eq : Equivariant.biproductObj X = Equivariantization.directSum X := by
  have h : (Equivariant.biproductObj X).u = (Equivariantization.directSum X).u := by
    refine funext fun g => Iso.ext (biproduct.hom_ext _ _ fun j => ?_)
    exact (Equivariant.isHom_ofSplit_π X _ _ _ _ j g).symm.trans (Equivariantization.isHom_π X j g)
  unfold Equivariant.biproductObj Equivariant.ofSplit Equivariantization.directSum at h ⊢
  congr

theorem eqToHom_biproductObj_eq_val :
    (eqToHom (biproductObj_eq X)).1 = 𝟙 (⨁ fun j => (X j).obj) :=
  eqToHom_map (Equivariant.forget T) (biproductObj_eq X)

/-- The equality of the direct sums respects the projections. -/
theorem eqToHom_comp_π (j : J) : eqToHom (biproductObj_eq X) ≫
    (Equivariantization.directSumBicone X).π j = (Equivariant.biproductBicone X).π j :=
  Equivariant.hom_ext ((congrArg (· ≫ biproduct.π (fun j => (X j).obj) j)
    (eqToHom_biproductObj_eq_val X)).trans (Category.id_comp _))

/-- The equality of the direct sums respects the inclusions. -/
theorem ι_comp_eqToHom (j : J) : (Equivariant.biproductBicone X).ι j ≫
    eqToHom (biproductObj_eq X) = (Equivariantization.directSumBicone X).ι j :=
  Equivariant.hom_ext ((congrArg (biproduct.ι (fun j => (X j).obj) j ≫ ·)
    (eqToHom_biproductObj_eq_val X)).trans (Category.comp_id _))

end Published2.Links.EquivariantDirectSum
