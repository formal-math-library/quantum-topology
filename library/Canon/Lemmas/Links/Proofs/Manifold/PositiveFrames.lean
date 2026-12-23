/-
Closed manifolds oriented by positive frames, and the reversal of their orientation.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Notions.Manifold.Oriented

/-!
# Closed manifolds oriented by positive frames

`Port.ClosedOrientedManifold` orients the tangent spaces of a closed manifold so that nearby
orientations agree on positive frames.  `BordismB.ClosedOrientedManifold` asks instead for a linear
equivalence of nearby tangent spaces that carries one ray of top forms to the other.  The two types
are in bijection.  The bijection keeps the points, the topology, the atlas, the orientation of every
tangent space and hence the orientation preserving maps.  It carries reversal of orientation,
disjoint union and the empty manifold of one type to those of the other.

## Main results

* `Published.Links.PositiveFrames.orientationEquiv`: the two kinds of orientation of a manifold.
* `Published.Links.PositiveFrames.manifoldEquiv`: the two types of closed oriented manifolds.
* `Published.Links.PositiveFrames.preserves_iff`: the orientation preserving maps are the same.
* `Published.Links.PositiveFrames.reverse_eq`: the reversed manifolds correspond.
* `Published.Links.PositiveFrames.sum_eq`, `empty_eq`: so do the disjoint unions and the empty
  manifolds.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.PositiveFrames

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The two kinds of orientation of a smooth manifold are in bijection: each orients every tangent
space, and the orientations of the tangent spaces are the same. -/
def orientationEquiv : Manifold.Orientation I M ≃ Port.ManifoldOrientation I M where
  toFun := Manifold.Orientation.toPort
  invFun o :=
    { toFun := o.orient
      locally_const := fun x => (o.eventually_preserves x).mono fun _ hy =>
        (Port.preservesOrientation_self_iff_exists_linearEquiv (E := E) _ _ _).1 hy }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding orientations orient each tangent space alike. -/
@[simp] theorem orientationEquiv_orient (o : Manifold.Orientation I M) (x : M) :
    (orientationEquiv o).orient x = o.toFun x := rfl

/-- The bijection between the two kinds of orientation commutes with reversal. -/
@[simp] theorem orientationEquiv_neg (o : Manifold.Orientation I M) :
    orientationEquiv (-o) = -orientationEquiv o := rfl

end Orientation

variable {m : ℕ}

/-- The two types of closed oriented smooth manifolds are in bijection.  Corresponding manifolds
have the same points, topology, atlas and orientation of every tangent space. -/
def manifoldEquiv (m : ℕ) :
    BordismB.ClosedOrientedManifold m ≃ Port.ClosedOrientedManifold m where
  toFun M := { carrier := M.carrier, orientation := orientationEquiv M.orientation }
  invFun M := { carrier := M.carrier, orientation := orientationEquiv.symm M.orientation }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding closed oriented manifolds have corresponding orientations. -/
theorem manifoldEquiv_orientation (M : BordismB.ClosedOrientedManifold m) :
    (manifoldEquiv m M).orientation = orientationEquiv M.orientation := rfl

/-- A map between closed oriented manifolds preserves orientation in one description exactly when
it does in the other. -/
theorem preserves_iff (M N : BordismB.ClosedOrientedManifold m) (f : M.carrier → N.carrier) :
    Port.IsOrientationPreserving (manifoldEquiv m M).orientation (manifoldEquiv m N).orientation f ↔
      M.orientation.Preserves N.orientation f :=
  M.orientation.preserves_toPort_iff N.orientation f

/-- `Port.ClosedOrientedManifold.reverse` agrees with `BordismB.ClosedOrientedManifold.reverse`:
the bijection between the two types of closed oriented manifolds carries the manifold with the
opposite orientation to the manifold with the opposite orientation. -/
theorem reverse_eq (M : BordismB.ClosedOrientedManifold m) :
    manifoldEquiv m M.reverse = (manifoldEquiv m M).reverse := rfl

/-- `Port.ClosedOrientedManifold.disjointUnion` agrees with `BordismB.ClosedOrientedManifold.sum`:
the bijection carries the disjoint union of two manifolds to the disjoint union. -/
theorem sum_eq (M N : BordismB.ClosedOrientedManifold m) :
    manifoldEquiv m (M.sum N) = (manifoldEquiv m M).disjointUnion (manifoldEquiv m N) := by
  have h : orientationEquiv (M.orientation.sum N.orientation) =
      (orientationEquiv M.orientation).sum (orientationEquiv N.orientation) := by
    ext1
    funext x
    cases x <;> rfl
  exact congrArg (fun o => (⟨M.carrier ⊕ N.carrier, o⟩ : Port.ClosedOrientedManifold m)) h

/-- `Port.ClosedOrientedManifold.empty` agrees with `BordismB.ClosedOrientedManifold.empty`: the
bijection carries the empty manifold of each dimension to the empty manifold. -/
theorem empty_eq (m : ℕ) :
    manifoldEquiv m (BordismB.ClosedOrientedManifold.empty m) =
      Port.ClosedOrientedManifold.empty m := rfl

end Published.Links.PositiveFrames
