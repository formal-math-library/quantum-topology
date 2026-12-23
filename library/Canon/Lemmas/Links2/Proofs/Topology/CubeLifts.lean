/-
Lifts of cubes and acyclic fibrations.
-/
import Canon.Lemmas.CobordismProgram.BaseChange.CubeExtension
import Canon.Lemmas.Topology.CubeGauge
import Canon.Published2.AcyclicFibrations

/-!
# Lifts of cubes

The maps such that every cube in the target lifts, extending any lift given over its boundary, are
the official acyclic fibrations, which are defined with discs.

## Main results

* `Published2.Links.CubeLifts.hasCubeLifts_iff`: the comparison.
-/

universe u

open CategoryTheory Metric
open scoped unitInterval

namespace Published2.Links.CubeLifts

/-- The inclusion of the boundary of a cube, in the category of spaces. -/
def inclusion (n : ℕ) :
    TopCat.of (ULift.{u} (Cube.boundary (Fin n))) ⟶ TopCat.of (ULift.{u} (Fin n → I)) :=
  TopCat.ofHom ⟨fun x => ⟨x.down⟩, by fun_prop⟩

/-- The inclusion of the boundary of a cube is isomorphic to that of the boundary of a disc. -/
theorem nonempty_iso (n : ℕ) :
    Nonempty (Arrow.mk (TopCat.diskBoundaryInclusion.{u} n) ≅ Arrow.mk (inclusion.{u} n)) := by
  obtain ⟨e, he⟩ := Cube.exists_homeomorph_closedBall (N := Fin n)
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  let b : Cube.boundary (Fin n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    { toFun := fun x => ⟨e x, mem_sphere_zero_iff_norm.2 ((he x).1 x.2)⟩
      invFun := fun x => ⟨e.symm ⟨x, sphere_subset_closedBall x.2⟩, (he _).2 <| by
        rw [e.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.1 x.2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(Arrow.isoMk (TopCat.isoOfHomeo (Homeomorph.ulift.trans (b.trans Homeomorph.ulift.symm)))
    (TopCat.isoOfHomeo (Homeomorph.ulift.trans (e.trans Homeomorph.ulift.symm))) rfl).symm⟩

/-- **Lifts of cubes.**  Every cube in the target of a map lifts, extending any lift given over its
boundary, exactly when the map is an acyclic fibration. -/
theorem hasCubeLifts_iff {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (p : C(A, B)) :
    CobordismProgram.BaseChange.HasCubeLifts p ↔ acyclicFibrations (TopCat.ofHom p) := by
  have key : acyclicFibrations (TopCat.ofHom p) ↔
      ∀ n, HasLiftingProperty (inclusion.{u} n) (TopCat.ofHom p) := by
    refine ⟨fun h n => ?_, fun h => ?_⟩
    · exact (HasLiftingProperty.iff_of_arrow_iso_left (nonempty_iso n).some _).1 (h _ (.mk n))
    · rintro _ _ _ ⟨n⟩
      exact (HasLiftingProperty.iff_of_arrow_iso_left (nonempty_iso n).some _).2 (h n)
  rw [key]
  refine forall_congr' fun n => ⟨fun h => ⟨fun {f g} sq => ?_⟩, fun h g f hfg => ?_⟩
  · obtain ⟨c, hc, hp⟩ := h (g.hom.comp ⟨ULift.up, continuous_uliftUp⟩)
      (f.hom.comp ⟨ULift.up, continuous_uliftUp⟩) fun z => ConcreteCategory.congr_hom sq.w ⟨z⟩
    exact ⟨⟨⟨TopCat.ofHom (c.comp ⟨ULift.down, continuous_uliftDown⟩),
      TopCat.ext fun z => hc z.down, TopCat.ext fun z => hp z.down⟩⟩⟩
  · have sq : CommSq (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) (inclusion.{u} n)
        (TopCat.ofHom p) (TopCat.ofHom (g.comp ⟨ULift.down, continuous_uliftDown⟩)) :=
      ⟨TopCat.ext fun z => hfg z.down⟩
    exact ⟨sq.lift.hom.comp ⟨ULift.up, continuous_uliftUp⟩,
      fun z => ConcreteCategory.congr_hom sq.fac_left ⟨z⟩,
      fun z => ConcreteCategory.congr_hom sq.fac_right ⟨z⟩⟩

end Published2.Links.CubeLifts
