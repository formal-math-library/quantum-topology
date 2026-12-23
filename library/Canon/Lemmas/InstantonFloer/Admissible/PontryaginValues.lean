/-
The four-form of a point on the irreducible connections and the topological first Pontryagin class.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PeriodsNaturality
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RankThreePontryagin
import Canon.Lemmas.InstantonFloer.Admissible.PointClass

/-!
# The class of a point and the first Pontryagin class

The four-form with the values of `InstantonFloer.Admissible.IsPointClassValue`, times `-4`,
represents the restriction of the first Pontryagin class of the universal bundle to a slice.

## Main results

* `InstantonFloer.Admissible.exists_representsClass_pointClass`.
-/

open AlgebraicTopology Bundle Manifold Set ComparisonTheorems.FramingNumber InstantonWeb
open GaugeAnalysis.ConvexCharts GaugeAnalysis.Marking FurtherProofs.InstantonKnot.Official
open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Admissible

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A}

/-- The changes of frame of the universal bundle are rotations. -/
theorem ConnectionFamily.norm_coordChange_and_det (F : ConnectionFamily J N P)
    (hA : ∀ i, Convex ℝ (A.domain i)) (k l : F.Index × A.Index) (q : N × M)
    (hq : q ∈ (F.universalBundle hA).baseSet k ∩ (F.universalBundle hA).baseSet l) :
    (∀ w, ‖(F.universalBundle hA).coordChange k l q w‖ = ‖w‖) ∧ LinearMap.det
      ((F.universalBundle hA).coordChange k l q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 := by
  obtain ⟨⟨hk, hk'⟩, hl, hl'⟩ := hq
  have h (τ : End3) (hτ : IsRotation τ) : (∀ w, ‖τ w‖ = ‖w‖) ∧
      LinearMap.det (τ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 :=
    ⟨(ContinuousLinearMap.norm_map_iff_adjoint_comp_self τ).2 hτ.1, hτ.2⟩
  have h1 := h _ (P.isRotation k.2 l.2 _ _ (isRegularPoint_of_mem_domain (inv_spec hk').1)
    (isRegularPoint_of_mem_domain (inv_spec hl').1) ((inv_spec hk').2.trans (inv_spec hl').2.symm))
  have h2 := h _ ((F.isBundleIso_change k.1 l.1 q.1 ⟨hk, hl⟩).2.1 k.2 _ (inv_spec hk').1)
  exact ⟨fun w => (h1.1 _).trans (h2.1 w), (LinearMap.det_comp _ _).trans (by
    rw [h1.2, h2.2, one_mul])⟩

variable [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] [I.Boundaryless] [T2Space M] [CompactSpace M] (g : BifoldMetric A)
  {o : Manifold.Orientation I M}

/-- **The four-form of `IsPointClassValue` represents `-(1/4) p₁ / [y]`** for the first Pontryagin
class `p₁` of the universal bundle in singular cohomology: `-4` times the form represents the
restriction of `p₁` to `N × {y}`, for every point `y`. -/
theorem exists_representsClass_pointClass [ConnectedSpace M] (ho : A.IsOriented)
    (hpos : IsPositiveAtlas o A) (F : ConnectionFamily J N P)
    {p : relativeCohomology ℤ (N × M) ℤ ((J.prod I).boundary (N × M)) 4}
    (hp : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 3))
      (F.universalBundle fun i => (hpos i).1).Fiber (relativeCohomology.forget ℤ _ ℤ _ 4 p)) :
    ∃ α : (t : N) → TangentSpace J t [⋀^Fin 4]→L[ℝ] ℝ,
      (∀ a, ∀ t ∈ F.baseSet a, ∀ v r, IsPointClassValue g P o (F.connection a t)
        (fun l => F.velocity a t (v l)) r ↔ r = α t v) ∧
      ∀ (y : M) (h : MapsTo (⟨fun t => (t, y), by fun_prop⟩ : C(N, N × M)) (J.boundary N)
          ((J.prod I).boundary (N × M))),
        RepresentsClass J ((-4 : ℝ) • α) (relativeCohomology.map ℤ ℤ 4 _ h p) := by
  have hA i := (hpos i).1
  obtain ⟨α, hval, hα, hdα, hclass⟩ := exists_pointClassForm g ho hpos F
  obtain ⟨D, η, hη, -⟩ := F.exists_universalConnection (g := g) ho hA (fun _ => rfl)
    fun _ _ _ _ => rfl
  have hrep := representsClass_of_isRealChernWeilForm (F.norm_coordChange_and_det hA) hη hp
  refine ⟨α, hval, fun y h => ⟨hα.const_smul _, fun z hz => ?_⟩⟩
  have hy : ContMDiff J (J.prod I) ∞ fun t : N => (t, y) := contMDiff_id.prodMk contMDiff_const
  have h1 := Submodule.smul_mem _ (-4 : ℝ) (hclass D η hη y)
  have h2 : (-4 : ℝ) • α - pullback J (J.prod I) (fun t : N => (t, y)) (η 4) ∈
      exactForms J N 4 := by
    convert h1 using 1
    module
  rw [chainIntegral_eq_of_sub_mem_exactForms ((hη.isSmoothForm 4).pullback hy) h2
    (chainBoundary_eq_zero_of_boundaryless hz)]
  exact chainIntegral_pullback_eq hy h hrep.2 z hz

end InstantonFloer.Admissible
