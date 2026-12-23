/-
Closed oriented smooth three-manifolds as oriented topological manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Orientation
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.ClosedManifold

/-!
# Smooth and topological closed oriented three-manifolds

A closed oriented smooth three-manifold is an oriented topological manifold, which determines its
class.

## Main definitions and results

* `UniversalPairing.toTopological X`: the oriented topological manifold of `X`.
* `UniversalPairing.preservesOn_toTopological`: smooth maps which preserve orientation.
* `UniversalPairing.mk_eq_mk_of_homeomorphic`: the smooth structure is unique.
-/

open Set Metric Filter Function Topology TopManifold BordismB KneserMilnor
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A closed smooth manifold is a topological manifold. -/
theorem isTopologicalManifold_closed (X : ClosedOrientedManifold 3) :
    IsTopologicalManifold 3 X.carrier :=
  have : SecondCountableTopology X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E3 X.carrier
  .of_chartedSpace_euclideanSpace

/-- Each point of a closed smooth manifold lies in an open copy of space. -/
theorem exists_isOpenEmbedding_mem_range (X : ClosedOrientedManifold 3) (x : X.carrier) :
    ∃ κ : E3 → X.carrier, IsOpenEmbedding κ ∧ x ∈ range κ := by
  obtain ⟨κ, h1, h2, h3⟩ := Manifold.exists_ballChart (E := E3) x
  exact ⟨κ, .of_continuous_injective_isOpenMap h1.contMDiff.continuous h2 h1.isOpenMap, 0, h3⟩

/-- **The oriented topological manifold** of a closed oriented smooth three-manifold. -/
def toTopological (X : ClosedOrientedManifold 3) : OrientedManifold.{0} 3 where
  carrier := X.carrier
  isTopologicalManifold := isTopologicalManifold_closed X
  orientation :=
    (exists_isTopologicalOrientation (isTopologicalManifold_closed X) X.orientation).choose

/-- The topological orientation is that of the smooth one. -/
theorem isTopologicalOrientation_toTopological (X : ClosedOrientedManifold 3) :
    IsTopologicalOrientation X.orientation (toTopological X).orientation :=
  (exists_isTopologicalOrientation (isTopologicalManifold_closed X) X.orientation).choose_spec

variable {X X' : ClosedOrientedManifold 3}

/-- An open embedding of an open set which is smooth and preserves orientation at a dense set of
points preserves the topological orientations. -/
theorem preservesOn_toTopological {U : Set X.carrier} (hU : IsOpen U) {f : X.carrier → X'.carrier}
    (hf : IsOpenEmbedding (U.domRestrict f))
    (hd : U ⊆ closure {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧
      X.orientation.PreservesAt X'.orientation f x}) :
    (toTopological X).orientation.PreservesOn (toTopological X').orientation f U :=
  (isTopologicalOrientation_toTopological X).preservesOn_of_dense
    (isTopologicalOrientation_toTopological X') (isTopologicalManifold_closed X)
    (isTopologicalManifold_closed X') hU hf hd

/-- **Homeomorphic closed oriented three-manifolds are diffeomorphic**, with their orientations. -/
theorem mk_eq_mk_of_homeomorphic (h : (toTopological X).Homeomorphic (toTopological X')) :
    DiffeoClass.mk X = DiffeoClass.mk X' :=
  h.elim fun f hf => mk_eq_of_homeomorph_of_preservesOn (isTopologicalOrientation_toTopological X)
    (isTopologicalOrientation_toTopological X') f hf

end UniversalPairing
