import Canon.Lemmas.Geometry.Manifold.JetBundle.Smooth
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi

/-!
# The multijet space is a smooth manifold

Over a Hausdorff manifold `M` the multijet space `J^{(k₁, …, k_s)}(M, N)` is the open set of the
product `J^{k₁}(M, N) × ⋯ × J^{k_s}(M, N)` of the tuples of jets with pairwise distinct sources.
When the jet spaces are smooth manifolds, so is the multijet space, with the charts of an open
subset of a product.

## Main definitions

* `Manifold.MultijetSpace.opens`: the tuples of jets with pairwise distinct sources, as an open
  set of the product of the jet spaces.
* `Manifold.MultijetSpace.instChartedSpace`, `Manifold.MultijetSpace.instIsManifold`: the
  multijet space is a smooth manifold.
-/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold.MultijetSpace

/-- The tuples of pairwise distinct points of a Hausdorff space form an open set of the space of
all tuples. -/
theorem isOpen_setOf_injective {X : Type*} [TopologicalSpace X] [T2Space X] (s : ℕ) :
    IsOpen {x : Fin s → X | Function.Injective x} := by
  have h : {x : Fin s → X | Function.Injective x} =
      ⋂ (i : Fin s) (j : Fin s), {x : Fin s → X | i ≠ j → x i ≠ x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter, Function.Injective]
    exact ⟨fun h i j hij hx => hij (h hx), fun h i j hx => by_contra fun hij => h i j hij hx⟩
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The tuples of jets with pairwise distinct sources, as an open set of the product of the jet
spaces; the multijet space is this open set. -/
def opens [T2Space M] [IsManifold I ∞ M] [IsManifold I' ∞ N] {s : ℕ} (k : Fin s → ℕ) :
    TopologicalSpace.Opens (∀ i, JetSpace I I' M N (k i)) :=
  ⟨{p | Function.Injective fun i => (JetSpace.ends I I' (p i)).1},
    (isOpen_setOf_injective s).preimage (continuous_pi fun i => continuous_fst.comp
      ((JetSpace.continuous_ends I I' (k i)).comp (continuous_apply i)))⟩

/-- The multijet space of two manifolds without boundary, `M` Hausdorff of finite dimension, is
a charted space modelled on the product of the models of the jet spaces: its charts are those of
an open subset of the product of the jet spaces. -/
instance instChartedSpace [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] {s : ℕ}
    (k : Fin s → ℕ) :
    ChartedSpace (ModelPi fun i => JetSpace.Model E E' (k i)) (MultijetSpace I I' M N k) :=
  inferInstanceAs (ChartedSpace (ModelPi fun i => JetSpace.Model E E' (k i)) (opens I I' k))

/-- The multijet space of two manifolds without boundary, `M` Hausdorff of finite dimension, is
a smooth manifold. -/
instance instIsManifold [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] {s : ℕ}
    (k : Fin s → ℕ) :
    IsManifold (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) ∞
      (MultijetSpace I I' M N k) :=
  inferInstanceAs (IsManifold (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) ∞
    (opens I I' k))

end Manifold.MultijetSpace
