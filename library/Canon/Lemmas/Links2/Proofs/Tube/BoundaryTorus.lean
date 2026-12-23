/-
The boundary tori of tubes that the proofs use are the official ones.
-/
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Other.Proofs.Knot.PeripheralSystem.TopologicalTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeValues
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface

/-!
# Boundary tori of tubes

The official boundary torus `Knot.IsTube.boundaryTorus` of a tube of a knot is a map of `S¹ × S¹`
into the complement of the knot.  The proofs have two versions of their own.  For an
orientation-preserving embedding of the solid torus in the 3-sphere their torus is the official one.
For a family of disjoint open solid tori it is a map of `ℝ² / ℤ²` into the complement of all the
cores; read on `S¹ × S¹` and in the complement of the core of its own solid torus, it is the
official one, with the two circle coordinates exchanged.

## Main results

* `Published2.Links.Tube.torusToCompl_eq_boundaryTorus`
* `Published2.Links.Tube.inclusion_torus`
-/

open Set Metric Topology

namespace Published2.Links.Tube

section Sphere

variable {τ : Canon.SolidTorus → Canon.SphereThree}

/-- A topological tube of the proofs is an official tube of its core. -/
theorem isTube_of_isTopologicalTube (hτ : Canon.IsTopologicalTube τ) :
    Knot.IsTube (Canon.tubeCore τ) τ :=
  Knot.IsTube.of_isEmbedding hτ.isEmbedding (Knot.tubeCore_eq_image τ).symm

/-- The boundary torus of a topological tube in the sense of the proofs is the official boundary
torus of the tube, for all topological tubes. -/
theorem torusToCompl_eq_boundaryTorus (hτ : Canon.IsTopologicalTube τ) :
    hτ.torusToCompl = (isTube_of_isTopologicalTube hτ).boundaryTorus :=
  rfl

end Sphere

section Family

variable {ι : Type*} {Z : Type} [TopologicalSpace Z] {τ : ι → Circle × ℂ → Z}

/-- The closed solid torus inside a member of a family of open solid tori is an official tube of the
core. -/
theorem isTube_closed (hτ : Canon.IsEmbeddedTubeFamily τ) (i : ι) :
    Knot.IsTube (Canon.coreCircle (τ i)) fun p : Canon.SolidTorus => τ i (p.1, (p.2 : ℂ)) :=
  Knot.isTube_of_isTube ⟨τ i, hτ.isOpenEmbedding i, fun _ => rfl⟩

/-- The torus about a core of a family of open solid tori in the sense of the proofs is the official
boundary torus of the closed solid torus inside: the identification of `ℝ² / ℤ²` with `S¹ × S¹`
takes the first coordinate to the meridian, the second circle factor, and the complement of all the
cores is included in the complement of the core in question. -/
theorem inclusion_torus (hτ : Canon.IsEmbeddedTubeFamily τ) (i : ι) :
    (ContinuousMap.inclusion (compl_subset_compl.2
        (subset_iUnion (fun j => Canon.coreCircle (τ j)) i))).comp (hτ.torus i) =
      (isTube_closed hτ i).boundaryTorus.comp
        ((Canon.circleProdHomeomorph.trans (Homeomorph.prodComm Circle Circle) :
          Canon.FlatTorus.Space 2 ≃ₜ Circle × Circle) : C(_, _)) := by
  refine ContinuousMap.ext fun p => Subtype.ext (congrArg (τ i) ?_)
  have h (j : Fin 2) : AddCircle.homeomorphCircle one_ne_zero (p j) = AddCircle.toCircle (p j) :=
    AddCircle.homeomorphCircle_apply one_ne_zero _
  exact Prod.ext (h 1).symm (congrArg Subtype.val (h 0).symm)

end Family

end Published2.Links.Tube
