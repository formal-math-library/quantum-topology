import Canon.Lemmas.Links3.SimplicialSet.MappingPathSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.HomotopyFiber
import Canon.Other.Proofs.Lemmas.HigherCategory.PathSpace

/-!
# The mapping path space as a homotopy fibre product

In the proofs the mapping path space of a map `f : X ⟶ Z` to a Kan complex is the homotopy fibre
product of `f` and the identity of `Z`. It is the official one, with the same projection to `X`.

## Main results

* `Published3.Links.existsUnique_iso_mappingPathSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Canon

namespace Published3.Links

open MappingPathSpace

/-- **The mapping path space of the proofs is the official one.** There is exactly one isomorphism
that keeps the starts and the paths. -/
theorem existsUnique_iso_mappingPathSpace {X Z : SSet.{u}} [SSet.KanComplex Z] (f : X ⟶ Z) :
    ∃! e : homotopyFiberProduct f (𝟙 Z) ≅ comma f (𝟙 Z),
      e.hom ≫ start f = pathSource f ∧ commaCylinder e.hom = hofibEval f (𝟙 Z) := by
  have h₀ : ι₀ ≫ hofibEval f (𝟙 Z) = pathSource f ≫ f := ι₀_hofibEval f (𝟙 Z)
  let u : homotopyFiberProduct f (𝟙 Z) ⟶ comma f (𝟙 Z) :=
    ofCylinder (pathSource f) (hofibEval f (𝟙 Z)) h₀
  have hu : u ≫ start f = pathSource f := ofCylinder_start _ _ h₀
  have hu' : commaCylinder u = hofibEval f (𝟙 Z) := commaCylinder_ofCylinder _ _ h₀
  let v : comma f (𝟙 Z) ⟶ homotopyFiberProduct f (𝟙 Z) :=
    toFiberProduct (start f) (finish f) (commaCylinder (𝟙 _))
      ((ι₀_cylinder _).trans (Category.id_comp _))
      ((ι₁_cylinder _).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hv : v ▷ Δ[1] ≫ hofibEval f (𝟙 Z) = commaCylinder (𝟙 _) :=
    toFiberProduct_whiskerRight_hofibEval _ _ _ _ _
  let e : homotopyFiberProduct f (𝟙 Z) ≅ comma f (𝟙 Z) :=
    { hom := u
      inv := v
      hom_inv_id := by
        refine hofib_hom_ext ?_ ?_ ?_
        · exact hu
        · exact (ofCylinder_finish _ _ h₀).trans
            ((ι₁_hofibEval f (𝟙 Z)).trans (Category.comp_id _))
        · rw [comp_whiskerRight_assoc, hv, ← commaCylinder_eq, hu', id_whiskerRight,
            Category.id_comp]
      inv_hom_id := by
        refine MappingPathSpace.hom_ext ?_ ?_
        · rw [Category.assoc, hu, Category.id_comp]
          rfl
        · rw [commaCylinder_comp, hu', hv] }
  exact ⟨e, ⟨hu, hu'⟩, fun e' he => Iso.ext (MappingPathSpace.hom_ext (he.1.trans hu.symm)
    (he.2.trans hu'.symm))⟩

end Published3.Links
