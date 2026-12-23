/-
The system of pairs of coloured triangulated bordisms.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.Lemmas.CGP.UnderlyingBordism
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.System
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Factor
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PairFields
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.ReplacedPairs

/-!
# The system of pairs of coloured triangulated bordisms

The pairs of maps of the coloured triangulated bordisms between triangulated surfaces with colours
form a system of pairs.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.bordismPairSystem`: the system of pairs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_collar`: the pairs of the cylinders have a unit.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open Supplements (surfaceWithPunctures)
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (hD : D.IsSimple) (hθ' : TensorCat.IsModular k (orbifoldTwist D))
  (hr' : r' ^ 2 = TensorCat.premodularDim k (orbifoldTwist D)) (Z : RTTheory k θ r)
  (Z' : RTTheory k (orbifoldTwist D) r')

include hθ' hr' in
/-- The cylinder has a pair with an invertible second map: that of vertical strands. -/
theorem exists_isIso_mem {M : BordismB.ClosedOrientedManifold 2}
    (a : ColouredSurface D.CrossingObject M) :
    ∃ p ∈ bordismPairs Z Z' (𝟙 M) a a, IsIso p.2 := by
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  let S := surfaceWithPunctures a.surface a.triangulation a.colour
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_of_image_marks (S := S) (T := S)
    (Diffeomorph.refl _ _ _) S.surface.orientation.preserves_diffeomorph_refl
    ((Set.image_congr fun p _ => MarkedPoint.map_refl p).trans (Set.image_id _))
  obtain ⟨t, ht⟩ := exists_bordismTriangulation I.toBordismB a.triangulation a.triangulation
  obtain ⟨e, e', h⟩ := exists_systemMap (S := a.surface) (S' := a.surface) hθ' hr' Z' t a.colour
    a.colour I.weight
  obtain ⟨M, c, h₀, h₁, hc⟩ := h I.graph
  obtain ⟨w, hw⟩ := exists_isCentreWeighting (orbifoldSystem t)
  obtain ⟨y, hy⟩ := exists_mem_strandPairs (S := a.marked) (S' := a.marked) (V := I.toBordismB) Z Z'
    (isOriented_orbifoldSystem t) hw
    (hasSmoothEnds_facesData (S := a.surface) (S' := a.surface) t h₀ h₁ c) hc
  have hI' : Z'.map I = 𝟙 _ := Z'.isGraphTQFT.1.map_id _ I hI
  obtain ⟨ψ, hψ, -, -⟩ := hI
  refine ⟨_, ⟨I.toBordismB, t, I.weight, ?_, ht, hy⟩, ?_⟩
  · exact (hψ.mk_eq_ofDiffeo _).trans (BordismB.Hom.ofDiffeo_refl _)
  · change IsIso (e.hom ≫ Z'.map I ≫ e'.inv)
    rw [hI']
    infer_instance

include hθ hr hD hθ' hr' in
/-- **The pairs of the cylinders have a unit.** -/
theorem exists_collar {M : BordismB.ClosedOrientedManifold 2}
    (a : ColouredSurface D.CrossingObject M) :
    ∃ c : Z.obj (strandSurface D a.marked) ⟶ Z.obj (strandSurface D a.marked),
      (c, 𝟙 (Z'.obj a.marked)) ∈ Submodule.span k (bordismPairs Z Z' (𝟙 M) a a) ∧
      ∀ {N : BordismB.ClosedOrientedManifold 2} {f : M ⟶ N}
        {b : ColouredSurface D.CrossingObject N},
        ∀ p ∈ bordismPairs Z Z' f a b, c ≫ p.1 = p.1 := by
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := RT.finite_obj_of_isModular hθ hr Z (strandSurface D a.marked)
  have := RT.finite_obj_of_isModular hθ' hr' Z' a.marked
  have : Module.Finite k (Z.obj (strandSurface D a.marked) ⟶ Z.obj (strandSurface D a.marked)) :=
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k)).symm
  have : Module.Finite k (Z'.obj a.marked ⟶ Z'.obj a.marked) :=
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k)).symm
  obtain ⟨p, hp, _⟩ := exists_isIso_mem hθ' hr' Z Z' a
  obtain ⟨e, he, h⟩ := exists_firstFactor hθ hr hD hθ' hr' Z Z' a
  obtain ⟨f, hf⟩ := exists_id_mem (k := k) (fun p hp q hq => comp_mem_span (fun p hp q hq => by
    simpa only [Category.comp_id] using comp_mem_bordismPairs hp hq) hp hq)
    (Submodule.subset_span hp)
  obtain ⟨c, hc, hce⟩ := exists_unit_of_factor k hf (Submodule.subset_span he) fun p hp =>
    (Submodule.span_le.2 fun p hp => (h _ _ p hp).imp fun _ => And.imp_left fun hq =>
      Submodule.subset_span hq : _ ≤ Submodule.map ((Linear.leftComp k _ e.1).prodMap
        (Linear.leftComp k _ e.2)) _) hp
  refine ⟨c, hc, fun p hp => ?_⟩
  obtain ⟨q, -, rfl⟩ := h _ _ p hp
  exact (reassoc_of% hce) _

/-- **The system of pairs of coloured triangulated bordisms.** -/
def bordismPairSystem : PairSystem.{1, v, 1, max u v} k (BordismB.ClosedOrientedManifold 2) where
  Tri := LagrangianTriangulation
  Ob := ColouredSurface D.CrossingObject
  tri a := a.toLagrangianTriangulation
  fst a := Z.obj (strandSurface D a.marked)
  snd a := Z'.obj a.marked
  pairs f a b := bordismPairs Z Z' f a b
  comp_mem _ hp _ hq := comp_mem_bordismPairs hp hq
  exists_cut τ _ hp := exists_cut_bordismPairs hθ hr hD hθ' hr' Z Z' τ hp
  collar a := (exists_collar hθ hr hD hθ' hr' Z Z' a).choose
  collar_mem a := (exists_collar hθ hr hD hθ' hr' Z Z' a).choose_spec.1
  collar_comp := fun {_ _ _ a _} p hp => (exists_collar hθ hr hD hθ' hr' Z Z' a).choose_spec.2 p hp
  exists_replace w h w' _ _ τ τ' := exists_replace_bordismPairs hθ hr hD hθ' hr' Z Z' w h w' τ τ'

end FurtherTheorems.GeneralisedOrbifolds

end
