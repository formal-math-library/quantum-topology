/-
Parallel sections over quotients of simply connected manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PrimitiveAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push

/-!
# Parallel sections over quotients

Let the manifold over an orbifold be simply connected.  A flat bundle over the orbifold has parallel
sections on the manifold, which are given by their values at one point.  The moves which are defined
on the manifold carry them to each other.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.parallelSections K`: the parallel sections on the manifold.
* `FurtherProofs.Orbifold.MetricBundle.alongMap hm`: the action of a move.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_eval`: the values at one point.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {K : MetricBundle T V}

variable (K) in
/-- The parallel sections on the manifold over the orbifold. -/
def parallelSections : Submodule ℝ (Cover I X → V) where
  carrier := {σ | ∀ y, K.cover.IsParallelAt σ y}
  add_mem' hs ht y := (hs y).add (ht y)
  zero_mem' y := ⟨InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt y,
    InstantonKnot.MetricBundle.gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])⟩
  smul_mem' c s hs y := (hs y).const_smul c

theorem isSmooth_parallel (σ : K.parallelSections) : K.cover.IsSmooth σ.1 :=
  InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => (σ.2 y).1

variable [I.Boundaryless]

/-- **Parallel sections** are given by their values at one point. -/
theorem exists_eval [SimplyConnectedSpace (Cover I X)]
    (hK : ∀ i j x, K.curvatureMap i j x = 0) (y : Cover I X) :
    ∃ L : K.parallelSections ≃ₗ[ℝ] V, ∀ σ, L σ = σ.1 y := by
  have : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H (Cover I X)
  refine ⟨.ofBijective ((LinearMap.proj y).comp K.parallelSections.subtype) ⟨fun σ τ h =>
    Subtype.ext (funext fun z => ?_), fun v => ?_⟩, fun σ => rfl⟩
  · exact InstantonKnot.MetricBundle.eqOn_of_isParallelAt isOpen_univ isPreconnected_univ
      (fun z _ => σ.2 z) (fun z _ => τ.2 z) (mem_univ y) h (mem_univ z)
  · obtain ⟨u, hu, huy⟩ := InstantonKnot.MetricBundle.exists_isParallelAlong (F := K.cover)
      continuous_id (fun z => .of_forall fun w i j => (K.curvatureMap_proj i j w).symm.trans
        (hK i j _)) y v
    obtain ⟨σ, hσ, hσu⟩ := hu.exists_section IsOpenMap.id fun _ _ h => congrArg u h
    exact ⟨⟨σ, hσ⟩, (hσu y).trans huy⟩

variable {m : Move I X} (hm : univ ⊆ (move m).source)

/-- A move carries parallel sections to parallel sections. -/
def alongMap : K.parallelSections →ₗ[ℝ] K.parallelSections where
  toFun σ := ⟨K.along m σ.1, by
    have h1 : K.cover.IsSmooth (K.along m σ.1) := InstantonKnot.MetricBundle.isSmooth_iff.2
      fun u => K.isSmoothAt_along (σ.2 _).1 (hm (mem_univ u))
    have h2 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense
      (InstantonKnot.MetricBundle.isSmooth_gradient h1) InstantonKnot.MetricBundle.isSmooth_zero
      dense_regular fun u hu => PiLp.ext fun i =>
        (K.deriv_along ⟨hm (mem_univ u), .inl hu⟩ (σ.2 _).1.isDiffAt i).trans
          (congrArg (fun p : PiLp 2 fun _ : Fin n => V => p i) (σ.2 (move m u)).2)
    exact fun y => ⟨h1.isSmoothAt y, congrFun h2 y⟩⟩
  map_add' σ τ := Subtype.ext <| funext fun u => by simp [MetricBundle.along]
  map_smul' c σ := Subtype.ext <| funext fun u => by simp [MetricBundle.along]

/-- The action of a move at the regular points. -/
theorem alongMap_apply (σ : K.parallelSections) {u : Cover I X} (hu : u ∈ regular) :
    (alongMap hm σ).1 u = σ.1 (move m u) :=
  K.along_eq ⟨hm (mem_univ u), .inl hu⟩

end FurtherProofs.Orbifold.MetricBundle
