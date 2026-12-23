import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.UniqueLiftsLocality
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Spaces of maps into discrete left fibrations

The space of maps over a base into a map with unique lifts from the first vertex is discrete: a
simplex is determined by its first vertex.  So it is the coproduct of the points of any family
that enumerates its vertices.

## Main results

* `InfinityCat.IsDiscreteLeftFibration.map_const_mapOver`: simplices are constant.
* `InfinityCat.IsDiscreteLeftFibration.isIso_sigmaDesc_mapOver`: the coproduct of points.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace InfinityCat.IsDiscreteLeftFibration

variable {X S K : SSet.{u}} {p : X ⟶ S} {b : K ⟶ S}

/-- The first vertex of a simplex of maps over the base. -/
abbrev firstMap {n : SimplexCategory} (σ : (mapOver b p).obj (op n)) : (mapOver b p) _⦋0⦌ :=
  (mapOver b p).map (SimplexCategory.const ⦋0⦌ n 0).op σ

/-- A simplicial operator between vertices fixes them. -/
theorem map_endo_eq_self (F : SSet.{u}) (θ : op (⦋0⦌ : SimplexCategory) ⟶ op ⦋0⦌) (x : F _⦋0⦌) :
    F.map θ x = x := by
  rw [show θ = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

/-- A vertex is unchanged by any operators that lead from vertices back to them. -/
theorem map_map_map_eq_self (F : SSet.{u}) {n m : SimplexCategoryᵒᵖ} (θ : op ⦋0⦌ ⟶ n) (φ : n ⟶ m)
    (ψ : m ⟶ op ⦋0⦌) (x : F _⦋0⦌) : F.map ψ (F.map φ (F.map θ x)) = x := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact map_endo_eq_self F _ x

/-- A simplex of maps into a discrete left fibration is constant at its first vertex. -/
theorem map_const_mapOver (hp : IsDiscreteLeftFibration p) {n : SimplexCategory}
    (σ : (mapOver b p).obj (op n)) :
    (mapOver b p).map (SimplexCategory.const n ⦋0⦌ 0).op (firstMap σ) = σ := by
  refine Subtype.ext (hp.hom_ext (((mapOver b p).map _ (firstMap σ)).2.trans σ.2.symm)
    fun ⟨x, q⟩ => ?_)
  refine Eq.trans ?_ (app_eq_app_vertex_zero hp σ.2 x q).symm
  change σ.1.app _ (x, _) = _
  refine congrArg (fun t => σ.1.app (op ⦋0⦌) (x, t)) (stdSimplex.obj₀Equiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The space of maps into a discrete left fibration is the coproduct of the points of a family
that enumerates its vertices. -/
theorem isIso_sigmaDesc_mapOver (hp : IsDiscreteLeftFibration p) {I : Type u}
    (v : I → (mapOver b p) _⦋0⦌) (hv : Function.Bijective v) :
    IsIso (Sigma.desc fun i => (SSet.unitHomEquiv (mapOver b p)).symm (v i)) := by
  let e := Equiv.ofBijective v hv
  let P : I → SSet.{u} := fun _ => 𝟙_ SSet.{u}
  have hfirst : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (σ : (mapOver b p).obj n),
      firstMap ((mapOver b p).map φ σ) = firstMap σ := fun {n m} φ σ =>
    (congrArg (fun τ => firstMap ((mapOver b p).map φ τ)) (hp.map_const_mapOver σ).symm).trans
      (map_map_map_eq_self (mapOver b p) _ φ _ _)
  let g : mapOver b p ⟶ ∐ P :=
    { app := fun n => ↾fun σ => (Sigma.ι P (e.symm (firstMap σ))).app n PUnit.unit
      naturality := fun n m φ => by
        refine ConcreteCategory.hom_ext _ _ fun σ => ?_
        change (Sigma.ι P (e.symm (firstMap ((mapOver b p).map φ σ)))).app m PUnit.unit =
          (∐ P).map φ ((Sigma.ι P (e.symm (firstMap σ))).app n PUnit.unit)
        rw [hfirst, ← NatTrans.naturality_apply]
        rfl }
  have hconst : ∀ (x : (mapOver b p) _⦋0⦌) (n : SimplexCategoryᵒᵖ),
      ((SSet.unitHomEquiv (mapOver b p)).symm x).app n PUnit.unit =
        (mapOver b p).map (SimplexCategory.const n.unop ⦋0⦌ 0).op x := fun _ _ => rfl
  have hdesc : ∀ i, Sigma.ι P i ≫
      (Sigma.desc fun i => (SSet.unitHomEquiv (mapOver b p)).symm (v i)) =
        (SSet.unitHomEquiv (mapOver b p)).symm (v i) := fun i => Sigma.ι_desc _ _
  refine ⟨g, Sigma.hom_ext _ _ fun i => ?_, ?_⟩
  · rw [reassoc_of% hdesc i, Category.comp_id]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟩ => ?_)
    change (Sigma.ι P (e.symm (firstMap (((SSet.unitHomEquiv _).symm (v i)).app n PUnit.unit)))).app
      n PUnit.unit = _
    rw [hconst, hfirst, show firstMap (v i) = v i from map_endo_eq_self (mapOver b p) _ _,
      show e.symm (v i) = i from e.symm_apply_apply i]
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hdesc (e.symm (firstMap σ))) n)
      PUnit.unit).trans ?_
    rw [hconst, show v (e.symm (firstMap σ)) = firstMap σ from e.apply_symm_apply _]
    exact hp.map_const_mapOver σ

end InfinityCat.IsDiscreteLeftFibration
