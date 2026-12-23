import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.FurtherProofs.GraphManifold.Legs
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.DiscCone

/-!
# The boundary of a solid torus is compressible

The meridian of a solid torus bounds a disc in it, but not in its boundary torus.

* `FurtherProofs.GraphManifold.Code.RealisesOn.not_isPi1Injective`: the boundary torus of a solid
  torus in a space is not injective on fundamental groups.
-/

open Topology Manifold3 Set

universe u

namespace FurtherProofs.GraphManifold

/-- The boundary torus of a solid torus is not injective on fundamental groups. -/
theorem Code.RealisesOn.not_isPi1Injective {Y : Type u} [TopologicalSpace Y] {K : Set Y}
    {f : Circle × Circle → Y} (h : Code.solid.RealisesOn K f) : ¬ IsPi1Injective (range f) := by
  obtain ⟨g, ⟨e, he⟩, hf⟩ := h
  -- `f` is the inclusion of the boundary torus
  have hi : ∀ z w : Circle, f (z, w) = e (Circle.toClosedBall z, w) := fun z w => by
    rw [← hf, he]
    rfl
  have hemb : IsEmbedding f := by
    have : f = Subtype.val ∘ e ∘ Prod.map Circle.toClosedBall id := funext fun x => hi x.1 x.2
    rw [this]
    have hc : Function.Injective Circle.toClosedBall := fun z w hzw =>
      Circle.ext (congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ)) hzw)
    exact IsEmbedding.subtypeVal.comp (e.isEmbedding.comp
      ((Circle.toClosedBall.continuous.isClosedEmbedding hc).isEmbedding.prodMap .id))
  intro hinj
  -- a meridian disc moves into the torus
  obtain ⟨d, hd, hdf, hdb⟩ := hinj.exists_extension (fun z => (e (z, 1) : Y)) (by fun_prop)
    fun z hz => ⟨(Circle.ofNormOne z hz, 1), hi _ _⟩
  -- its first coordinate there retracts the disc onto the circle
  let r : C(Metric.closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => (hemb.toHomeomorph.symm ⟨d z, hdf ⟨z, rfl⟩⟩).1, by fun_prop⟩
  have hr : ∀ u : Circle, r (Circle.toClosedBall u) = ContinuousMap.id Circle u := fun u => by
    have : (⟨d (Circle.toClosedBall u), hdf ⟨_, rfl⟩⟩ : range f) = hemb.toHomeomorph (u, 1) :=
      Subtype.ext ((hdb _ (Circle.norm_coe u)).trans (hi u 1).symm)
    exact congrArg Prod.fst ((congrArg hemb.toHomeomorph.symm this).trans
      (hemb.toHomeomorph.symm_apply_apply _))
  have := Circle.degree_eq_zero_iff_nullhomotopic.2
    ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨r, hr⟩)
  rw [Circle.degree_id] at this
  exact one_ne_zero this

end FurtherProofs.GraphManifold
