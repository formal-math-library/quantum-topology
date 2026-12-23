import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Small fillers in the opposite

The opposite of a simplex is the simplex, its boundary the boundary, and the opposite of a
cylinder is a cylinder with the ends exchanged.  So the opposite of a quasicategory with small
fillers up to homotopy has small fillers up to homotopy.

## Main results

* `InfinityCat.HasSmallFillers.op`: small fillers of the opposite.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.JoyalHorn.quasicategory_op

/-- The opposite of a quasicategory with small fillers has small fillers. -/
theorem HasSmallFillers.op {X : SSet.{u}} [Quasicategory X] (hX : HasSmallFillers.{w} X) :
    HasSmallFillers.{w} X.op := by
  intro n σ
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  obtain ⟨i, hmem⟩ : ∃ i : (Δ[n + 1] : SSet.{u}).op ≅ Δ[n + 1],
      ∀ d (z : (Δ[n + 1] : SSet.{u}).obj d), z ∈ D.obj d ↔ i.inv.app d z ∈ D.op.obj d :=
    ⟨stdSimplex.opIso ⦋n + 1⦌, fun d z => (Set.ext_iff.1 (congrArg
      (fun S : (Δ[n + 1] : SSet.{u}).Subcomplex => S.obj d) (op_boundary (n + 1))) z).symm⟩
  let tr : (Δ[n + 1] ⟶ X) → (Δ[n + 1] ⟶ X.op) := fun f => i.inv ≫ opFunctor.map f
  have htr : Function.Surjective tr := fun f' => ⟨opFunctor.preimage (i.hom ≫ f'), by
    simp only [tr, Functor.map_preimage, Iso.inv_hom_id_assoc]⟩
  -- fillers with the same boundary correspond
  have hres : ∀ f g : Δ[n + 1] ⟶ X, D.ι ≫ tr f = D.ι ≫ tr g → D.ι ≫ f = D.ι ≫ g := by
    intro f g h
    ext d ⟨z, hz⟩
    let z' : (Δ[n + 1] : SSet.{u}).op.obj d := opObjEquiv.symm z
    have hi : i.inv.app d (i.hom.app d z') = z' :=
      ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id d) z'
    have hz' : i.hom.app d z' ∈ D.obj d := (hmem d _).2 (hi.symm ▸ hz)
    have := congrArg (fun ψ : (D : SSet.{u}) ⟶ X.op => ψ.app d ⟨_, hz'⟩) h
    exact opObjEquiv.symm.injective ((congrArg ((opFunctor.map f).app d) hi).symm.trans
      ((this :).trans (congrArg ((opFunctor.map g).app d) hi)))
  by_cases hσ : ∃ f, D.ι ≫ f = σ
  · obtain ⟨f₀', hf₀⟩ := hσ
    obtain ⟨f₀, rfl⟩ := htr f₀'
    obtain ⟨R, hR, hRσ, hRcov⟩ := hX n (D.ι ≫ f₀)
    have hback : ∀ f g : Δ[n + 1] ⟶ X, D.ι ≫ f = D.ι ≫ g → D.ι ≫ tr f = D.ι ≫ tr g := by
      intro f g h
      ext d ⟨z, hz⟩
      exact congrArg opObjEquiv.symm (congrArg (fun ψ : (D : SSet.{u}) ⟶ X =>
        ψ.app d ⟨opObjEquiv (i.inv.app d z), (hmem d z).1 hz⟩) h :)
    refine ⟨tr '' R, small_image _ _, ?_, fun f' hf' => ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact (hback r f₀ (hRσ r hr)).trans hf₀
    · obtain ⟨f, rfl⟩ := htr f'
      obtain ⟨r, hr, H, H₀, H₁, HA⟩ := hRcov f (hres f f₀ (hf'.trans hf₀.symm))
      refine ⟨_, ⟨r, hr, rfl⟩, RelHomotopic.symm (fun v => by simp [boundary_obj_eq_univ])
        ⟨(i.inv ▷ Δ[1]) ≫ opCylinder Δ[n + 1] ≫ opFunctor.map H, ?_, ?_, ?_⟩⟩
      · rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_opCylinder, ← Functor.map_comp, H₁]
      · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_opCylinder, ← Functor.map_comp, H₀]
      · ext d ⟨⟨z, hz⟩, t⟩
        have e := hback r f (by rw [hRσ r hr]; exact (hres f f₀ (hf'.trans hf₀.symm)).symm)
        refine Eq.trans ?_ (congrArg (fun ψ : (D : SSet.{u}) ⟶ X.op => ψ.app d ⟨z, hz⟩) e).symm
        exact congrArg opObjEquiv.symm (congrArg (fun ψ : (D : SSet.{u}) ⊗ Δ[1] ⟶ X =>
          ψ.app d (⟨opObjEquiv (i.inv.app d z), (hmem d z).1 hz⟩,
            opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d t))) HA :)
  · exact ⟨∅, inferInstance, fun r hr => hr.elim, fun f hf => (hσ ⟨f, hf⟩).elim⟩

end InfinityCat
