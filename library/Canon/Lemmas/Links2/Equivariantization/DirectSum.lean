import Canon.Published2.Equivariantization.DirectSum

/-!
# The direct sum of equivariant objects is their biproduct

* `Published2.Equivariantization.directSumBicone X`: the inclusions and projections of the direct
  sum of a finite family of equivariant objects.
* `Published2.Equivariantization.isBilimitDirectSumBicone X`: they make it the biproduct of the
  family in the equivariantization.
-/

noncomputable section

namespace Published2.Equivariantization

open CategoryTheory Limits TensorCat

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {T : GroupAction G C} [∀ g, (T.F g).Additive] {J : Type*} [Finite J] (X : J → Equivariant T)
  [HasBiproduct fun j => (X j).obj]

/-- The projections of the direct sum commute with the structure isomorphisms. -/
theorem isHom_π (j : J) :
    Equivariant.IsHom (directSum X) (X j) (biproduct.π (fun j => (X j).obj) j) := fun g =>
  (biproduct.lift_π (fun j => (T.F g).map (biproduct.π (fun j => (X j).obj) j) ≫ ((X j).u g).hom)
    j).symm

omit [Finite J] in
private theorem map_ι_comp_lift (g : G) (j : J) :
    (T.F g).map (biproduct.ι (fun j => (X j).obj) j) ≫ (biproduct.lift fun i =>
      (T.F g).map (biproduct.π (fun j => (X j).obj) i) ≫ ((X i).u g).hom) =
        ((X j).u g).hom ≫ biproduct.ι (fun j => (X j).obj) j := by
  refine biproduct.hom_ext _ _ fun i => ?_
  simp only [Category.assoc, biproduct.lift_π, ← Functor.map_comp_assoc]
  by_cases h : j = i
  · subst h
    simp
  · simp [biproduct.ι_π_ne _ h]

/-- The inclusions into the direct sum commute with the structure isomorphisms. -/
theorem isHom_ι (j : J) :
    Equivariant.IsHom (X j) (directSum X) (biproduct.ι (fun j => (X j).obj) j) := fun g =>
  map_ι_comp_lift X g j

/-- The direct sum of a finite family of equivariant objects with its inclusions and projections. -/
def directSumBicone : Bicone X where
  pt := directSum X
  π j := ⟨biproduct.π (fun j => (X j).obj) j, isHom_π X j⟩
  ι j := ⟨biproduct.ι (fun j => (X j).obj) j, isHom_ι X j⟩
  ι_π i j := by
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl]
      exact Equivariant.hom_ext (biproduct.ι_π_self _ i)
    · rw [dif_neg h]
      exact Equivariant.hom_ext (biproduct.ι_π_ne _ h)

/-- The direct sum of a finite family of equivariant objects is their biproduct in the
equivariantization. -/
def isBilimitDirectSumBicone : (directSumBicone X).IsBilimit :=
  have := Fintype.ofFinite J
  isBilimitOfTotal _ (Equivariant.hom_ext
    ((map_sum (Equivariant.homAddSubgroup (directSum X) (directSum X)).subtype _ _).trans
      (IsBilimit.total (biproduct.isBilimit fun j => (X j).obj))))

end Published2.Equivariantization
