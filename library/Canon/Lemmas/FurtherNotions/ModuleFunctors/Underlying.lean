import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.CommutativeModules.TransformationsConservative
import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.InfinityCat.SectionFibreRestriction
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Restriction
import Canon.Lemmas.FurtherNotions.ModuleFunctors.SectionTransformations

/-!
# The functors underlying functors of modules

A colimit-preserving functor between modules over a symmetric monoidal infinity-category has an
underlying functor, between the fibres over the empty set.  This is a functor from the
infinity-category of functors of modules; its values preserve small colimits and it is
conservative (Lurie, *Higher algebra*, Remark 4.6.2.8).

## Main definitions and results

* `FurtherNotions.moduleFunctorsForget`: the forgetful functor.
* `FurtherNotions.homVertexEquiv_symm_moduleFunctorsForget`: its values.
* `FurtherNotions.isConservative_moduleFunctorsForget`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FurtherNotions

variable {V N T : SSet.{u}} {q : V ⟶ NFin.{u}} (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
  (sT : T ⟶ NMarked.{u} Unit) (rT : T ⟶ V)

/-- **The forgetful functor** from the colimit-preserving functors of modules to the functors of
underlying infinity-categories, the fibres over the empty set. -/
def moduleFunctorsForget : (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}) ⟶
    (ihom (fibre sN (NMarked.pt 0) : SSet.{u})).obj (fibre sT (NMarked.pt 0) : SSet.{u}) :=
  restrictToFibre _ uncurry_cocontinuousModuleFunctors_base _

variable {sN rN sT rT}

/-- The value of the forgetful functor is the map of the fibres over the empty set. -/
theorem homVertexEquiv_symm_moduleFunctorsForget
    (F : (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}) _⦋0⦌)
    (hF : (homVertexEquiv N T).symm F.1 ≫ sT = sN) :
    (homVertexEquiv _ _).symm ((moduleFunctorsForget sN rN sT rT).app _ F) =
      fibreMap ((homVertexEquiv N T).symm F.1) hF (NMarked.pt 0) := by
  rw [← cancel_mono (fibre sT _).ι, fibreMap, Subcomplex.lift_ι]
  exact homOfVertex_restrictToFibre (hZ := uncurry_cocontinuousModuleFunctors_base) F

/-- The functors underlying functors of modules preserve small colimits. -/
theorem preservesSmallColimits_moduleFunctorsForget
    (F : (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{w}
      ((homVertexEquiv _ _).symm ((moduleFunctorsForget sN rN sT rT).app _ F)) := by
  obtain ⟨-, hF, -, h⟩ := (vertex_mem_fullSubcomplex_iff _).1 F.2.2
  rwa [homVertexEquiv_symm_moduleFunctorsForget F hF]

/-- **The forgetful functor is conservative**: a transformation between functors of modules is
invertible if it is one between the underlying functors. -/
theorem isConservative_moduleFunctorsForget (hN : IsCommutativeModule q sN rN)
    (hT : IsCommutativeModule q sT rT) :
    IsConservative (moduleFunctorsForget.{w} sN rN sT rT) := by
  intro x y e he
  have := hT.isIsofibration.1
  let Z := cocontinuousModuleFunctors.{w} sN rN sT rT
  let g : Δ[1] ⟶ (Z : SSet.{u}) := yonedaEquiv.symm e.edge
  let h : N ⊗ Δ[1] ⟶ T := MonoidalClosed.uncurry (g ≫ Z.ι)
  have hle : Z ≤ sections (lift sT rT) (lift sN rN) := inf_le_left
  have hh : h ≫ lift sT rT = fst N Δ[1] ≫ lift sN rN :=
    uncurry_sections_comp (g ≫ Subcomplex.homOfLE hle)
  have hend : ∀ i : Fin 2, IsCocontinuousModuleFunctor.{w} sN rN sT rT
      (lift (𝟙 N) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h) := fun i => by
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ (stdSimplex.obj₀Equiv.symm i)).2.2
  have := hT.innerFibration_lift
  refine isInvertibleEdge_sectionsWith (π := lift sT rT) (m := lift sN rN)
    (P := IsCocontinuousModuleFunctor.{w} sN rN sT rT) e
    (hT.isInvertibleTransformation_of_underlying some hN.isCoCartesianFibration rN h ?_ ?_
      (hend 0).2.2.1 (hend 1).2.2.1 fun m => ?_)
  · have hrel : NMarked.relabel.{u} (some : Unit → Option Unit) = 𝟙 _ := by
      rw [NMarked.relabel, MarkedFin.relabel_some some fun _ => rfl]
      rfl
    rw [hrel, Category.comp_id]
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hh
  · simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hh
  · refine isInvertibleEdge_of_edge_eq ?_ (he.map (SSet.evalAt _ m ≫ (fibre sT _).ι))
    have hm := restrictToFibre_evalAt (hZ := uncurry_cocontinuousModuleFunctors_base.{w}
      (sN := sN) (rN := rN) (sT := sT) (rT := rT)) (v := NMarked.pt 0) m
    refine (congrArg (fun φ : (Z : SSet.{u}) ⟶ T => φ.app _ e.edge) hm).trans ?_
    rw [← Equiv.apply_symm_apply yonedaEquiv e.edge, ← SSet.yonedaEquiv_comp]
    refine congrArg yonedaEquiv ?_
    have hg : h = N ◁ g ≫ MonoidalClosed.uncurry Z.ι := MonoidalClosed.uncurry_natural_left _ _
    rw [hg, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.comp_id,
      Category.id_comp]

end FurtherNotions
