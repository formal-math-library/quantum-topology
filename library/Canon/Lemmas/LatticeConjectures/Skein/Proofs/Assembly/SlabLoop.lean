/-
The loops round the slabs of a cell system.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Meridian
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.SlabRing

/-!
# The loops round the slabs

The loop round a slab is the ring of radius `2` in its middle plane, in either direction.

## Main definitions

* `LatticeConjectures.Skein.slabLoops`: the loops of one colour round one slab.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph TensorCat
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : Type*}

/-- The loops coloured by the class `i` round the slab `p`. -/
def slabLoops (o : Manifold.Orientation I M) (slab : P → ℝ × ℝ × ℝ → M) (p : P)
    (i : SimpleClass C) : Set (InManifold C o) :=
  {L | ∃ d, L.figure = Figure.image I (slab p) (shapeFigure (slabRing i.out d 2 0))}

end LatticeConjectures.Skein
