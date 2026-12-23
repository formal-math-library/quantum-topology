/-
Orbifolds, presented by a manifold over them.
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Orbifolds

An orbifold is presented by a manifold over it, for example the disjoint union of the domains of its
charts.  The points over one point are matched by moves: local diffeomorphisms over the identity, of
which finitely many are needed near each point.  Off a null set they are determined by one value.

Functions on the orbifold are smooth if they are smooth on the manifold.

## Main definitions

* `FurtherProofs.Orbifold.OrbifoldSpace I X`: orbifold structures on the space `X`.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsMatched`: the values of the moves which identify the
  fibres of bundles.
* `FurtherProofs.Orbifold.IsSmoothFunction`, `FurtherProofs.Orbifold.IsDiffFunctionAt`: smooth
  functions, and functions which are differentiable at a point.
-/

open scoped Manifold ContDiff Topology
open Set Module MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

/-- An orbifold structure on a topological space, given by a manifold over it. -/
class OrbifoldSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*)
    [TopologicalSpace X] where
  /-- The manifold. -/
  Cover : Type
  [topologicalSpace : TopologicalSpace Cover]
  [chartedSpace : ChartedSpace H Cover]
  [isManifold : IsManifold I ∞ Cover]
  [t2Space : T2Space Cover]
  [sigmaCompactSpace : SigmaCompactSpace Cover]
  [measurableSpace : MeasurableSpace Cover]
  [borelSpace : BorelSpace Cover]
  /-- The projection of the manifold to the orbifold. -/
  proj : Cover → X
  continuous_proj : Continuous proj
  isOpenMap_proj : IsOpenMap proj
  /-- The index set of the moves. -/
  Move : Type
  [countable_move : Countable Move]
  /-- The moves: local diffeomorphisms over the identity. -/
  move : Move → OpenPartialHomeomorph Cover Cover
  contMDiffOn_move (m : Move) : ContMDiffOn I I ∞ (move m) (move m).source
  contMDiffOn_move_symm (m : Move) : ContMDiffOn I I ∞ (move m).symm (move m).target
  proj_move (m : Move) {y : Cover} : y ∈ (move m).source → proj (move m y) = proj y
  /-- The regular points, at which a move is determined by its value. -/
  regular : Set Cover
  isOpen_regular : IsOpen regular
  move_mem_regular_iff (m : Move) {y : Cover} :
    y ∈ (move m).source → (move m y ∈ regular ↔ y ∈ regular)
  /-- The other points form a null set. -/
  null_compl_regular [MeasurableSpace E] [BorelSpace E] (c : Cover) : (finBasis ℝ E).addHaar
    {z ∈ (extChartAt I c).target | (extChartAt I c).symm z ∉ regular} = 0
  /-- Near each point finitely many moves give all points over the same point. -/
  exists_orbit (y : Cover) : ∃ W, IsOpen W ∧ y ∈ W ∧ ∃ s : Finset Move,
    (∀ m ∈ s, W ⊆ (move m).source ∧ MapsTo (move m) W W) ∧
    (∀ u ∈ W, SurjOn (fun m => move m u) s (W ∩ proj ⁻¹' {proj u})) ∧
    ∀ u ∈ W ∩ regular, InjOn (fun m => move m u) s
  /-- A point over each point of the orbifold. -/
  lift : X → Cover
  proj_lift (x : X) : proj (lift x) = x
  measurable_lift [MeasurableSpace X] [BorelSpace X] : Measurable lift
  /-- The move from the chosen point of a fibre to another one. -/
  base : Cover → Move
  measurableSet_base (m : Move) : MeasurableSet {y | base y = m}
  lift_mem_source (y : Cover) : lift (proj y) ∈ (move (base y)).source
  move_base (y : Cover) : move (base y) (lift (proj y)) = y
  /-- The move from the chosen point to itself is the identity. -/
  base_lift (x : X) : ∀ᶠ y in 𝓝 (lift x), move (base (lift x)) y = y

namespace OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
  [OrbifoldSpace I X]

instance : TopologicalSpace (Cover I X) := topologicalSpace

instance : ChartedSpace H (Cover I X) := chartedSpace

instance : IsManifold I ∞ (Cover I X) := isManifold

instance : T2Space (Cover I X) := t2Space

instance : SigmaCompactSpace (Cover I X) := sigmaCompactSpace

instance : Countable (Move I X) := countable_move

instance : MeasurableSpace (Cover I X) := measurableSpace

instance : BorelSpace (Cover I X) := borelSpace

variable {I X}

/-- The move identifies the fibres of bundles at `y` and at its value: the point is regular, or it
is the chosen point of its fibre and the move is the chosen one. -/
def IsMatched (m : Move I X) (y : Cover I X) : Prop :=
  y ∈ (move m).source ∧ (y ∈ regular ∨ y = lift (proj y) ∧ base (move m y) = m)

/-- The chosen move matches the chosen point of a fibre with each other one. -/
theorem isMatched_base (y : Cover I X) : IsMatched (base y) (lift (proj y)) :=
  ⟨lift_mem_source y, .inr ⟨by rw [proj_lift], by rw [move_base]⟩⟩

/-- The regular points are dense. -/
theorem dense_regular [I.Boundaryless] : Dense (regular : Set (Cover I X)) := by
  borelize E
  refine dense_iff_inter_open.2 fun U hU ⟨c, hc⟩ => ?_
  have h1 : IsOpen ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hU
  by_contra h
  refine (h1.measure_pos (finBasis ℝ E).addHaar ⟨_, mem_extChartAt_target c, ?_⟩).ne'
    (measure_mono_null ?_ (null_compl_regular c))
  · rwa [mem_preimage, extChartAt_to_inv]
  · exact fun z hz => ⟨hz.1, fun hz' => h ⟨_, hz.2, hz'⟩⟩

end OrbifoldSpace

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The function `f` on an orbifold is smooth. -/
def IsSmoothFunction (I : ModelWithCorners ℝ E H) [OrbifoldSpace I X] (f : X → V) : Prop :=
  ContMDiff I 𝓘(ℝ, V) ∞ (f ∘ (proj : Cover I X → X))

/-- The function `f` on an orbifold is continuously differentiable at `x`. -/
def IsDiffFunctionAt (I : ModelWithCorners ℝ E H) [OrbifoldSpace I X] (f : X → V) (x : X) : Prop :=
  ContMDiffAt I 𝓘(ℝ, V) 1 (f ∘ (proj : Cover I X → X)) (lift x)

theorem IsSmoothFunction.isDiffFunctionAt {I : ModelWithCorners ℝ E H} [OrbifoldSpace I X]
    {f : X → V} (hf : IsSmoothFunction I f) (x : X) : IsDiffFunctionAt I f x :=
  (ContMDiff.contMDiffAt hf).of_le (by simp)

end FurtherProofs.Orbifold
