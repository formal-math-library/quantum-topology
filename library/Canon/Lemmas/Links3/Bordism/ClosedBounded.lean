/-
Closed manifolds as manifolds bounded by the empty manifold.
-/
import Canon.Bordism.DiffeoClass
import Canon.Bordism.Empty
import Canon.Bordism.Reverse
import Canon.Bordism.SigmaManifold
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange

/-!
# Closed manifolds as manifolds bounded by the empty manifold

Examples for the notions around the universal pairing of manifolds: a closed oriented manifold is
bounded by the empty manifold, and its union with the empty manifold is the manifold itself.  The
complex projective plane is one that differs from its reverse.

## Main results

* `Published3.Bordism.isUnion_ofClosed_empty`: the union with the empty manifold.
* `Published3.Bordism.mk_projectivePlane_ne_reverse`: the projective plane and its reverse have
  different classes.
-/

noncomputable section

namespace Published3.Bordism

open BordismB Manifold Set
open scoped ContDiff
open ClosedOrientedManifold (empty)

variable {m : ℕ}

/-- A closed oriented manifold as a manifold bounded by the empty manifold. -/
def ofClosed (M : ClosedOrientedManifold (m + 1)) : SigmaManifold (empty m) :=
  have : T2Space (OverHalfSpace (m + 1) M.carrier) := M.t2Space
  have : CompactSpace (OverHalfSpace (m + 1) M.carrier) := M.compactSpace
  { carrier := OverHalfSpace (m + 1) M.carrier
    orientation := OverHalfSpace.orientation (m + 1) M.orientation
    boundaryMap := fun x => isEmptyElim x
    contMDiff_boundaryMap := fun x => isEmptyElim x
    isBoundary_boundaryMap :=
      ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
        by rw [ModelWithCorners.Boundaryless.boundary_eq_empty, range_eq_empty],
        fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩ }

/-- The union of a closed manifold and the empty manifold is the closed manifold. -/
theorem isUnion_ofClosed_empty (M : ClosedOrientedManifold (m + 1)) :
    (ofClosed M).IsUnion (ofClosed (empty (m + 1))) M := by
  have : IsEmpty (ofClosed (empty (m + 1))).carrier :=
    inferInstanceAs (IsEmpty (empty (m + 1)).carrier)
  let φ : M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ (ofClosed M).carrier :=
    OverHalfSpace.diffeomorph (m + 1) M.carrier ∞
  have hφ : M.orientation.Preserves (ofClosed M).orientation φ :=
    ModelChange.preserves_equiv (contMDiffOn_expChart (m + 1) 1)
      (contMDiffOn_expChart_symm (m + 1) 1) M.orientation
  refine ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, φ.symm, fun y => isEmptyElim y,
    ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, fun p => isEmptyElim p⟩,
    ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, fun p => isEmptyElim p⟩,
    φ.symm.contMDiff, fun y => isEmptyElim y, φ.symm.injective, fun y => isEmptyElim y, ?_,
    fun _ y => isEmptyElim y, hφ.diffeomorph_symm, fun y => isEmptyElim y, fun p => isEmptyElim p⟩
  exact eq_univ_of_forall fun x => Or.inl ⟨φ x, φ.symm_apply_apply x⟩

/-- The complex projective plane, a closed oriented 4-manifold. -/
def projectivePlane : ClosedOrientedManifold 4 :=
  ⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩

/-- The projective plane is not diffeomorphic to its reverse. -/
theorem mk_projectivePlane_ne_reverse :
    DiffeoClass.mk projectivePlane ≠ DiffeoClass.mk projectivePlane.reverse := fun h =>
  one_ne_zero (IsSignature.eq_zero_of_diffeomorphic_neg (M := Kirby.ProjectivePlane)
    (o := Kirby.ProjectivePlane.orientation) (by simp) (DiffeoClass.mk_eq_mk.1 h)
    Kirby.ProjectivePlane.isSignature_orientation)

end Published3.Bordism
