/-
The maps of cobordisms of the vector form of a functorial theory are those of the functor.
-/
import Canon.Lemmas.Bordism.UnitaryTQFT3.BordismMaps
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.OfFunctor

/-!
# The vector form gives the functor back

The linear maps that the vectors of the vector form of a unitary functor give to the cobordisms
are the values of the functor.

## Main result

* `FurtherTheory.FunctorForm.bordismMap_ofFunctor`.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.FunctorForm

variable {Z : TQFT 2 (ModuleCat.{0} ℂ)}
  {h : ∀ S : ClosedOrientedManifold 2, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
  (hZ : Z.IsHilbertUnitary h) {A B : ClosedOrientedManifold 2}

/-- A class with the source bent is the bent cylinder followed by the class beside an identity. -/
theorem bendSource_eq (s : A ⟶ B) :
    Hom.bendSource s =
      CategoryStruct.comp (η_ A A.reverse) (MonoidalCategoryStruct.whiskerRight s A.reverse) := by
  change (ρ_ _).inv ≫ _ ◁ η_ A A.reverse ≫ (α_ _ _ _).inv ≫ ((λ_ A).hom ≫ s) ▷ A.reverse = _
  rw [comp_whiskerRight, ← Category.assoc (α_ _ _ _).inv, ← leftUnitor_tensor_hom,
    ← Category.assoc (_ ◁ η_ A A.reverse), leftUnitor_naturality, Category.assoc, unitors_equal,
    Iso.inv_hom_id_assoc]

/-- **Round trip.**  The maps that the vectors give to cobordisms are the values of the
functor. -/
theorem bordismMap_ofFunctor (s : A ⟶ B) (x : Z.obj A) :
    (ofFunctor hZ).bordismMap s x = (Z.map s).hom x := by
  refine (hZ.bijective B).injective.eq_iff.1 (LinearMap.ext fun y => ?_)
  refine (hZ.symm B y _).trans (Eq.trans (congrArg star ?_) (hZ.symm B y _).symm)
  obtain ⟨S, hS, hx, -⟩ := exists_copairing_eq_sum Z A
  have hv : vector Z (Hom.bendSource s) =
      ∑ i ∈ S, tensor Z B A.reverse ((Z.map s).hom i.1 ⊗ₜ[ℂ] i.2) := by
    rw [bendSource_eq, vector, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    refine (congrArg (Z.map (MonoidalCategoryStruct.whiskerRight s A.reverse)).hom hS).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun φ : Z.obj A ⊗ Z.obj A.reverse ⟶ Z.obj (B ⊗ A.reverse) =>
        φ.hom (i.1 ⊗ₜ[ℂ] i.2)) (Functor.LaxMonoidal.μ_natural_left Z.toFunctor s A.reverse).symm
  have hm : h B y ((ofFunctor hZ).bordismMap s x) =
      h (B.sum A.reverse) (tensor Z B A.reverse (y ⊗ₜ[ℂ] conjEquiv hZ A x))
        (vector Z (Hom.bendSource s)) := by
    refine ((ofFunctor hZ).inner_tensorToLinearMap
      (((ofFunctor hZ).tensor B A.reverse).symm ((ofFunctor hZ).vec (Hom.bendSource s)))
        x y).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [hm, hv, map_sum]
  conv_rhs => rw [← hx x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [form_tensor hZ, form_conjEquiv_eq_pairing hZ, map_smul, map_smul, smul_eq_mul, mul_comm]

end FurtherTheory.FunctorForm

end
