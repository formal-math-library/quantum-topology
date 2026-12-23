/-
A propagator without loop contributions, as the connection is not acyclic.
-/
import Canon.Gauge.LoopContribution
import Canon.Lemmas.Gauge.HalfTwistTorus.Forms
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherNotions.Propagator.Existence
import Canon.Lemmas.FurtherNotions.Propagator.ProductConnection

/-!
# Loop contributions need an acyclic connection

For a group with abelian Lie algebra the sum over the graphs of positive order is zero for every
kernel.  The product connection of such a group has a propagator kernel, but it is not acyclic, so
it has no loop contribution.

## Main results

* `FurtherNotions.Propagator.isKernelLoopSum_zero_of_lie_eq_zero`: the sums for abelian Lie algebras.
* `FurtherNotions.Propagator.productConnection_not_isLoopContribution`: the product connection.
* `FurtherNotions.Propagator.torus_not_isLoopContribution`: the flat three-torus.
-/

open Module Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Propagator

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : LinearMap.BilinForm ℝ E}

omit [FiniteDimensional ℝ E] in
/-- **For an abelian Lie algebra the sums over the graphs are zero**, for every kernel and every
positive order. -/
theorem isKernelLoopSum_zero_of_lie_eq_zero {P : PrincipalBundle G M}
    (o : Manifold.Orientation (𝓡 3) M) (hlie : ∀ X Y : GroupLieAlgebra I G, ⁅X, Y⁆ = 0)
    (hb : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (l : ℕ) :
    IsKernelLoopSum I o B L (l + 1) 0 := by
  refine ⟨fun _ => 0, fun D _ => ⟨hb, fun b _ q _ =>
    Jacobi.Diagram.isIntegralOverConfigurations_zero fun x u => ?_⟩, by simp⟩
  have hs : ∀ i j k, structureConstant I (G := G) B b i j k = 0 := fun i j k =>
    (congrArg (fun z : E => B (b i) z) (hlie _ _)).trans (map_zero _)
  exact Finset.sum_eq_zero fun c _ => mul_eq_zero_of_left
    (Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * (l + 1)))) (hs _ _ _)) _

/-- **The product connection of a compact group with abelian Lie algebra** has a propagator kernel
and the sum over the graphs of every positive order is zero for each of them, yet it has no loop
contribution, as it is not acyclic. -/
theorem productConnection_not_isLoopContribution [Nonempty M] [Nontrivial E] [T2Space G]
    [CompactSpace G] [ContinuousMul G]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {o : Manifold.Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hlie : ∀ X Y : GroupLieAlgebra I G, ⁅X, Y⁆ = 0)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hτo : IsOrthonormalFraming g o τ) (l : ℕ) :
    (∃ L, IsPropagatorKernel (productConnection M I G) g o B L) ∧
      (∀ L, IsPropagatorKernel (productConnection M I G) g o B L →
        IsKernelLoopSum I o B L (l + 1) 0) ∧
      ∀ r, ¬ IsLoopContribution (productConnection M I G) g o B (l + 1) r := by
  obtain ⟨F⟩ := nonempty_adjointFrames (Θ := productConnection M I G) hB
  exact ⟨exists_isPropagatorKernel hB hτo, fun L _ =>
    isKernelLoopSum_zero_of_lie_eq_zero o hlie ⟨F.basis, F.orthonormal⟩ L l,
    fun r h => not_isAcyclic_productConnection h.2.1⟩

section Torus

open HalfTwistTorus

/-- The multiplication of the group of the isometries of the circle is continuous. -/
local instance continuousMul_circleFlip : ContinuousMul CircleFlip :=
  (topologicalGroup_of_lieGroup groupModel ∞).toContinuousMul

/-- **Over the flat three-torus** the product connection of the isometries of the circle has a
propagator kernel and all sums over graphs of positive order are zero, yet it has no loop
contribution. -/
theorem torus_not_isLoopContribution (l : ℕ) :
    (∃ L, IsPropagatorKernel (productConnection (Manifold.FlatTorus 3) groupModel CircleFlip)
        (Manifold.FlatTorus.metric 3) (Manifold.FlatTorus.orientation 3) adInnerForm L) ∧
      (∀ L, IsPropagatorKernel (productConnection (Manifold.FlatTorus 3) groupModel CircleFlip)
          (Manifold.FlatTorus.metric 3) (Manifold.FlatTorus.orientation 3) adInnerForm L →
        IsKernelLoopSum groupModel (Manifold.FlatTorus.orientation 3) adInnerForm L (l + 1) 0) ∧
      ∀ r, ¬ IsLoopContribution (productConnection (Manifold.FlatTorus 3) groupModel CircleFlip)
        (Manifold.FlatTorus.metric 3) (Manifold.FlatTorus.orientation 3) adInnerForm (l + 1) r :=
  productConnection_not_isLoopContribution lie_eq_zero adInnerForm_innerProduct
    (τ := fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    ⟨Manifold.FlatTorus.isLocalFrameOn_torusFrame, fun _ _ _ => rfl, fun _ =>
      DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) _⟩ l

end Torus

end FurtherNotions.Propagator
