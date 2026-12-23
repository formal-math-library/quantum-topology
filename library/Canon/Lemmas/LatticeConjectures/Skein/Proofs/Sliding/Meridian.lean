/-
The hypothesis on meridians under which an invariant extends across curves.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Weighted meridians

An invariant of graphs off a set `A` sees weighted meridians as a scalar when, for every cube of
the manifold whose vertical middle line is what it contains of `A`, the small round circles about
this line in the middle plane, coloured by the simple objects and weighted by their dimensions,
multiply the value of every graph off the cube by the sum of the squared dimensions. This is the
hypothesis under which a strand passes through `A`.

## Main definitions

* `LatticeConjectures.Skein.shrinkCube`: space contracted about the centre of the cube.
* `LatticeConjectures.Skein.IsMeridianScalar`: the hypothesis.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- Space contracted by the factor `ε` towards the centre of the cube. -/
def shrinkCube (ε : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ε * (y.1 - 1 / 2), 1 / 2 + ε * (y.2.1 - 1 / 2), 1 / 2 + ε * (y.2.2 - 1 / 2))

/-- The contraction of space towards the centre of the cube is smooth. -/
theorem contDiff_shrinkCube (ε : ℝ) : ContDiff ℝ ∞ (shrinkCube ε) := by
  unfold shrinkCube
  fun_prop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [Field k] [Preadditive C] [Linear k C]
  [Fintype (SimpleClass C)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {X : Type*} [AddCommGroup X] [Module k X]

variable (k) in
/-- **Weighted meridians act as a scalar.** For every oriented cube in `W` which meets `A` in its
vertical middle line and every graph off the cube and off `A`, all sufficiently small weighted
round circles about the line multiply the value of the graph by the sum of the squared
dimensions. -/
def IsMeridianScalar (θ : 𝟭 C ≅ 𝟭 C) (W A : Set M) (f : InManifold C o → X) : Prop :=
  ∀ β : ℝ × ℝ × ℝ → M, IsOrientedCube o β → β '' Icc 0 1 ⊆ W →
    (∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β y ∈ A ↔ y.1 = 1 / 2 ∧ y.2.1 = 1 / 2) →
    ∀ T : InManifold C o, T.support ⊆ W \ A → Disjoint T.support (β '' Icc 0 1) →
      ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ T' : SimpleClass C → InManifold C o,
        (∀ i, (T' i).figure = T.figure ⊔
          Figure.image I (β ∘ shrinkCube ε) (Diagram.roundAnnulus i.out true).figure) →
        ∑ i, ribbonScalarDim k θ i.out • f (T' i) =
          (∑ i : SimpleClass C, ribbonScalarDim k θ i.out ^ 2) • f T

end LatticeConjectures.Skein
