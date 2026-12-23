/-
Cores, twists and disjoint families of solid tori: the versions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Tube.Halved
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Published2.SolidTori.Meridian
import Canon.Published2.SolidTorusTwist

/-!
# Cores, twists and disjoint families of solid tori

The core of a solid torus and the twists of the solid torus are the official ones.  A family of
disjoint tubes in the sense of the proofs is a disjoint family of solid tori in the official sense,
each of which has a collar, that is, is an embedded solid torus at half its thickness.  In a
3-manifold every official disjoint family becomes one of the proofs at half the thickness, with the
same cores.

## Main results

* `Published2.Links.Tube.tubeCore_eq_core`, `Published2.Links.Tube.solidTorusTwist_eq_twist`
* `Published2.Links.Tube.isTubeFamily_iff`, `Published2.Links.Tube.isTubeFamily_halved`
-/

open Set Metric Topology

namespace Published2.Links.Tube

/-- The core of a tube in the sense of the proofs is the official core, for all maps of the solid
torus. -/
theorem tubeCore_eq_core {X : Type*} (τ : Canon.SolidTorus → X) :
    Canon.tubeCore τ = SolidTori.core τ :=
  rfl

/-- The twist of the solid torus in the sense of the proofs is the official one, for all numbers of
turns. -/
theorem solidTorusTwist_eq_twist (n : ℤ) : Canon.solidTorusTwist n = SolidTorusTwist.twist n :=
  rfl

variable {X ι : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {τ : ι → Canon.SolidTorus → X}

/-- In a 3-manifold a family of disjoint tubes in the sense of the proofs is an official disjoint
family of solid tori each of which is an embedded solid torus at half its thickness. -/
theorem isTubeFamily_iff :
    Canon.IsTubeFamily τ ↔ SolidTori.IsDisjointFamily τ ∧
      ∀ i, ∃ ν : Canon.SolidTorus → X, IsEmbedding ν ∧ τ i = ν ∘ Manifold3.solidTorusShrink := by
  constructor
  · intro h
    refine ⟨⟨fun i => (h.isTube i).isEmbedding, h.disjoint⟩, fun i => ?_⟩
    obtain ⟨ν, hν, e⟩ := isTube_iff_exists_halved_of_chartedSpace.1 (h.isTube i)
    exact ⟨ν, hν.1, e⟩
  · rintro ⟨h, hν⟩
    refine ⟨fun i => ?_, h.disjoint⟩
    obtain ⟨ν, hν, e⟩ := hν i
    rw [e]
    exact Knot.isTubeBridge_comp_solidTorusShrink hν
      (Knot.isOpen_image_openSolidTorus_of_chartedSpace hν.continuous hν.injective)

/-- In a 3-manifold an official disjoint family of solid tori is, at half the thickness, a family of
disjoint tubes in the sense of the proofs, with the same cores. -/
theorem isTubeFamily_halved (h : SolidTori.IsDisjointFamily τ) :
    Canon.IsTubeFamily (fun i => τ i ∘ Manifold3.solidTorusShrink) ∧
      ∀ i, SolidTori.core (τ i ∘ Manifold3.solidTorusShrink) = SolidTori.core (τ i) := by
  refine ⟨isTubeFamily_iff.2 ⟨⟨fun i => (h.isEmbedding i).comp
    Manifold3.isEmbedding_solidTorusShrink, fun i j hij => (h.disjoint hij).mono
      (range_comp_subset_range _ _) (range_comp_subset_range _ _)⟩,
    fun i => ⟨τ i, h.isEmbedding i, rfl⟩⟩, fun i => ?_⟩
  exact (Knot.tubeCore_comp_solidTorusShrink rfl).trans (Knot.tubeCore_eq_image (τ i)).symm

end Published2.Links.Tube
