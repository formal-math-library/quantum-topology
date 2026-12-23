/-
The leaf space of the universal cover of a foliated manifold, by paths.
-/
import Canon.Topology.Pseudogroup.Taut
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The leaf space of the universal cover

Let `F` be a foliation of codimension one of a space `Y`.  The points of the universal cover of `Y`
are the homotopy classes of paths from a base point `x`.  Two of them lie in the same leaf of the
lifted foliation if they differ by a path in a leaf of `F`.  The leaves of the universal cover form
a space on which the fundamental group acts, and they are ordered by the paths that cross the leaves
upwards.

## Main definitions

* `IsCoorientation F S`: the charts of `S` fix a transverse direction of `F`.
* `IsLeafMap F f`: the map `f` runs in leaves of `F`.
* `IsLeafHomotopic F p q`: the paths `p` and `q` in a leaf are homotopic in the leaf.
* `IsUpPath S t`: the path `t` crosses the leaves upwards in the charts of `S`.
* `LeafSpace F x`: the leaves of the universal cover, with the action of the fundamental group.
* `LeafSpace.IsBelow S l m`: an upward path runs from the leaf `l` to the leaf `m`.
-/

open Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {a b : Y}

/-- The charts that send the leaves of a foliation of codimension one of a three-manifold to
horizontal planes. -/
abbrev HeightChart (Y : Type u) [TopologicalSpace Y] : Type u :=
  OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1))

/-- The charts of `S` are charts of the foliation `F`, they cover the space, and their changes keep
the direction across the leaves. -/
structure IsCoorientation (F : CodimensionFoliation 3 1 Y) (S : Set (HeightChart Y)) : Prop where
  subset_charts : S ⊆ F.charts
  exists_mem_source : ∀ x, ∃ φ ∈ S, x ∈ φ.source
  preserves : ∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ

/-- The map `f` runs in leaves of the foliation `F`: in every chart the height is locally constant
along `f`. -/
def IsLeafMap {Z : Type*} [TopologicalSpace Z] (F : CodimensionFoliation 3 1 Y) (f : Z → Y) :
    Prop :=
  ∀ z, ∀ φ ∈ F.charts, f z ∈ φ.source → ∀ᶠ w in 𝓝 z, (φ (f w)).2 = (φ (f z)).2

/-- The paths `p` and `q` are homotopic with fixed ends in a leaf of the foliation `F`. -/
def IsLeafHomotopic (F : CodimensionFoliation 3 1 Y) (p q : Path a b) : Prop :=
  ∃ H : p.Homotopy q, IsLeafMap F H

/-- The path `t` crosses the leaves upwards: in the charts of `S` the height is locally strictly
increasing along `t`. -/
def IsUpPath (S : Set (HeightChart Y)) (t : Path a b) : Prop :=
  ∀ s, ∀ φ ∈ S, t s ∈ φ.source → ∃ U ∈ 𝓝 s, StrictMonoOn (fun r => (φ (t r)).2 0) U

/-- The *leaf space* of the universal cover of the foliated space `Y`: the homotopy classes of paths
from `x`, where two are identified if they differ by a path in a leaf. -/
def LeafSpace (F : CodimensionFoliation 3 1 Y) (x : Y) : Type u :=
  Quot fun g h : Σ y, Path.Homotopic.Quotient x y =>
    ∃ δ : Path g.1 h.1, IsLeafMap F δ ∧ h.2 = g.2.trans (.mk δ)

namespace LeafSpace

variable {F : CodimensionFoliation 3 1 Y} {x : Y}

/-- The leaf through the end of the path `g`, lifted to the universal cover. -/
def mk (F : CodimensionFoliation 3 1 Y) {y : Y} (g : Path.Homotopic.Quotient x y) : LeafSpace F x :=
  Quot.mk _ ⟨y, g⟩

/-- The fundamental group acts on the leaf space by the deck transformations. -/
instance : MulAction (FundamentalGroup Y x) (LeafSpace F x) where
  smul s := Quot.map (fun g => ⟨g.1, s.toPath.symm.trans g.2⟩) fun g h ⟨δ, hδ, e⟩ =>
    ⟨δ, hδ, by rw [e, Path.Homotopic.Quotient.trans_assoc]⟩
  one_smul := by
    rintro ⟨y, g⟩
    exact congrArg (mk F) (Path.Homotopic.Quotient.refl_trans g)
  mul_smul := by
    rintro s t ⟨y, g⟩
    refine congrArg (mk F) ?_
    rw [← Path.Homotopic.Quotient.trans_assoc]
    refine congrArg (Path.Homotopic.Quotient.trans · g) ?_
    induction s using Path.Homotopic.Quotient.ind with | mk s =>
    induction t using Path.Homotopic.Quotient.ind with | mk t =>
    exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm t s)

/-- An upward path runs from the leaf `l` to the leaf `m` of the universal cover. -/
def IsBelow (S : Set (HeightChart Y)) (l m : LeafSpace F x) : Prop :=
  ∃ (y z : Y) (g : Path.Homotopic.Quotient x y) (t : Path y z), IsUpPath S t ∧ l = mk F g ∧
    m = mk F (g.trans (.mk t))

end LeafSpace

end FurtherProofs.GraphManifold
