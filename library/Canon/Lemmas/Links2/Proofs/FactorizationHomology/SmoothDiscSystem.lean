/-
Smoothly embedded planes as right modules over the little discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.PostMap
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscSystem
import Canon.Lemmas.Manifold.Orientation.LocalSignPush

/-!
# Smoothly embedded planes as right modules

The proofs use the smooth embeddings of disjoint planes in an oriented surface as a system of discs
(`FactorizationHomology.Bridge.DiscSystem.smooth`), and a map of such systems for every morphism of
surfaces (`DiscSystem.smoothPostMap`).  The discs of the planes make this system a part of the
official right module of the discs embedded in the surface, and the map is the restriction of the
official map of right modules.

## Main definitions

* `Published2.Links.RightModule.discs`: the discs of the planes, as a map of right modules.

## Main results

* `Published2.Links.RightModule.injective_discs`: the planes are determined by their discs.
* `Published2.Links.RightModule.toRightModule_map_smoothPostMap`: the maps of morphisms of surfaces
  agree.
-/

universe u

open CategoryTheory Opposite FactorizationHomology FactorizationHomology.Bridge Topology Set
open Published2.LittleDiscs
open Published2.Links.DiscSpace (Agree coords)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RightModule

variable {U M : Surface.{u} false}

/-- The charts with which the proofs orient a surface agree with its orientation. -/
theorem agree_surfaceOrientation (M : Surface.{u} false) [BoundarylessManifold M.corners M] :
    Agree (surfaceOrientation M) M.orientation := by
  rintro _ ⟨f, rfl⟩ z -
  let P : EuclideanSpace ℝ (Fin 2) → Surface.plane.{u} false := ModelDisk.ofPlane
  have h0 : (Surface.plane.{u} false).orientation.HasLocalSign P (coords z) 1 :=
    ⟨.refl ℝ _, Or.inl ⟨rfl, DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin 2)) _) _⟩, (isOrientationPreservingAt_id _).congr
        (.of_forall fun w => (ModelDisk.toPlane_ofPlane.{u} w).symm)⟩
  have hP : Continuous P := ModelDisk.continuous_ofPlane
  have hP' : P.Injective := fun a b hab => (ModelDisk.toPlane_ofPlane a).symm.trans
    ((congrArg ModelDisk.toPlane hab).trans (ModelDisk.toPlane_ofPlane b))
  exact (h0.comp_preservesAt isOpen_univ hP.continuousOn hP'.injOn (mem_univ _)
    ((Surface.Hom.isEmbedding f).2 _)
    ((Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) f).2 _)).congr
      (.of_forall fun w => congrArg (Surface.Hom.toContinuousMap f ∘ P)
        (coords.apply_symm_apply w).symm)

/-- A morphism of oriented surfaces preserves orientation. -/
theorem isOrientedEmbedding_hom [BoundarylessManifold U.corners U] (a : U ⟶ M) :
    IsOrientedEmbedding U.orientation M.orientation
      fun p : Unit × U => Surface.Hom.toContinuousMap a p.2 := by
  let e : C(U, M) := Surface.Hom.toContinuousMap a
  have ha := Surface.Hom.isEmbedding a
  refine ⟨(Surface.Hom.isOpenEmbedding a).comp (Homeomorph.punitProd U).isOpenEmbedding,
    fun _ f y hf hs => ?_⟩
  have hx := BoundarylessManifold.isInteriorPoint (I := U.corners) (x := f y)
  refine hs.comp_differentiable hf hx (ha.mdifferentiableAt _) ?_
    ((Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) a).2 (f y))
  have hT : (extChartAt U.corners (f y)).target ∈ 𝓝 (extChartAt U.corners (f y) (f y)) := by
    rw [← nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)]
    exact extChartAt_target_mem_nhdsWithin _
  have hc : ∀ᶠ w in 𝓝 (extChartAt U.corners (f y) (f y)),
      ContinuousAt (e ∘ (extChartAt U.corners (f y)).symm) w := by
    filter_upwards [eventually_mem_nhds_iff.2 hT] with w hw
    exact e.continuous.continuousAt.comp ((continuousOn_extChartAt_symm (f y)).continuousAt hw)
  have hS : ∀ᶠ w in 𝓝 (extChartAt U.corners (f y) (f y)),
      (e ∘ (extChartAt U.corners (f y)).symm) w ∈ (extChartAt M.corners (e (f y))).source :=
    hc.self_of_nhds.preimage_mem_nhds (by
      simpa using extChartAt_source_mem_nhds (I := M.corners) (e (f y)))
  filter_upwards [hc, hS] with w hw hw'
  exact ((continuousOn_extChartAt _).continuousAt
    ((isOpen_extChartAt_source _).mem_nhds hw')).comp hw

/-- A morphism of oriented surfaces, as an official embedding. -/
def embedding [BoundarylessManifold U.corners U] (a : U ⟶ M) :
    EmbeddingSpace Unit U.orientation M.orientation :=
  ⟨(Surface.Hom.toContinuousMap a).comp .snd, isOrientedEmbedding_hom a⟩

/-- The map of right modules that sends a family of smoothly embedded planes in the surface `M` to
the family of discs that it gives when the plane is shrunk to the unit disc. -/
def discs (M : Surface.{u} false) [BoundarylessManifold M.corners M] :
    toRightModule.obj (DiscSystem.smooth M) ⟶
      RightModule.embeddings continuous_rotations det_rotations_pos M.orientation :=
  toRightModule.map (DiscSystem.smoothMap M) ≫ (discIso (agree_surfaceOrientation M)).hom

/-- A family of smoothly embedded planes is determined by its discs. -/
theorem injective_discs [BoundarylessManifold M.corners M] (k : (Discs rotations)ᵒᵖ) :
    Function.Injective ((discs M).hom.app k) := fun g g' h => by
  have key (f f' : Surface.plane false ⟶ M) (h : ∀ z, embeddedPlane f z = embeddedPlane f' z) :
      f = f' := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    have e := h (planePoint.symm (ModelDisk.toPlane x))
    rw [embeddedPlane, embeddedPlane, LinearIsometryEquiv.apply_symm_apply] at e
    exact e
  refine TamePlanes.ext (Subtype.ext (funext fun i => key _ _ fun z => ?_))
  have e := ContinuousMap.congr_fun (congrArg Subtype.val h)
    (i, DiscSpace.discHomeomorph.symm (spreadDisc.symm z))
  have hz : spreadDisc (DiscSpace.discHomeomorph
      (DiscSpace.discHomeomorph.symm (spreadDisc.symm z))) = z := by simp
  exact (congrArg (embeddedPlane _) hz.symm).trans (e.trans (congrArg (embeddedPlane _) hz))

/-- **Morphisms of surfaces.**  Let `a` be a morphism of oriented surfaces without boundary.  The
map that it induces in the proofs from the system of the planes in its source to that of the planes
in its target is, on the discs of these planes, the official map of right modules that composes
discs with `a`. -/
theorem toRightModule_map_smoothPostMap [BoundarylessManifold U.corners U]
    [BoundarylessManifold M.corners M] (a : U ⟶ M) :
    toRightModule.map (DiscSystem.smoothPostMap a) ≫ discs M =
      discs U ≫ RightModule.pushforward continuous_rotations det_rotations_pos (embedding a) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => TopCat.ext fun _ =>
    Subtype.ext (ContinuousMap.ext fun _ => embeddedPlane_comp _ a _)))

end Published2.Links.RightModule

end
