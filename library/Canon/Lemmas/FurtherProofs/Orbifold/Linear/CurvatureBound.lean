/-
Bounds of the curvature of metric bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.CompactSets
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weitzenbock

/-!
# Bounds of the curvature over orbifolds

The curvature of a metric bundle is bounded on compact sets, so it is bounded on closed orbifolds
and on orbifolds with cylindrical ends on which the bundle comes from the slices.  The bound is the
only thing that the elliptic estimate needs from the geometry.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_norm_curvatureMap_le`: compact sets.
* `FurtherProofs.Orbifold.IsEndSystem.exists_isCurvatureBound`: orbifolds with ends.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (translate)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {n : ℕ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace MetricBundle

variable {T : MetricFrame I X n} {F : MetricBundle T V} {N : ℝ}

/-- **The curvature is bounded on compact sets.** -/
theorem exists_norm_curvatureMap_le (F : MetricBundle T V) {K : Set X} (hK : IsCompact K) :
    ∃ R, ∀ x ∈ K, ∀ i j, ‖F.curvatureMap i j x‖ ≤ R := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  obtain ⟨R, hR⟩ := F.cover.exists_norm_curvatureMap_le hL
  refine ⟨R, fun x hx i j => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hKL hx
  exact (congrArg norm (F.curvatureMap_proj i j y)).trans_le (hR y (interior_subset hy) i j)

/-- A bound of the curvature as a field of endomorphisms. -/
theorem isCurvatureBound_of_curvatureMap (h0 : 0 ≤ N) (h : ∀ x i j, ‖F.curvatureMap i j x‖ ≤ N) :
    F.IsCurvatureBound N where
  nonneg := h0
  norm_extDeriv_le u hu i j x := by
    rw [F.extDeriv_gradient (hu.isSmoothAt x)]
    exact (F.curvatureMap i j x).le_of_opNorm_le (h x i j) _

/-- **The curvature is bounded on closed orbifolds.** -/
theorem exists_isCurvatureBound [CompactSpace X] (F : MetricBundle T V) :
    ∃ N, F.IsCurvatureBound N := by
  obtain ⟨N, hN⟩ := F.exists_norm_curvatureMap_le isCompact_univ
  exact ⟨|N|, isCurvatureBound_of_curvatureMap (abs_nonneg N) fun x i j =>
    (hN x (mem_univ x) i j).trans (le_abs_self N)⟩

end MetricBundle

/-- **The curvature is bounded on orbifolds with cylindrical ends** if the bundle is that of the
slices on the ends. -/
theorem IsEndSystem.exists_isCurvatureBound {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {T : MetricFrame I X (n + 1)} {F : MetricBundle T V} {κ : Type*} [Finite κ]
    {τ : X → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {F₁ : ∀ k, MetricBundle (Φ k).frame S}
    {ρ : V ≃ₗᵢ[ℝ] S} (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) : ∃ N, F.IsCurvatureBound N := by
  obtain ⟨N, hN⟩ := F.exists_norm_curvatureMap_le (h.isCompact_le 0)
  choose G hG hρ using hF
  choose C hC using fun k => (F₁ k).cylinder.exists_norm_curvatureMap_le
    (isCompact_singleton.prod isCompact_univ : IsCompact (({0} : Set ℝ) ×ˢ univ))
  have := Fintype.ofFinite κ
  have hs : 0 ≤ ∑ k, |C k| := Finset.sum_nonneg fun k _ => abs_nonneg (C k)
  refine ⟨|N| + ∑ k, |C k|, MetricBundle.isCurvatureBound_of_curvatureMap
    (add_nonneg (abs_nonneg N) hs) fun x i j => ?_⟩
  obtain hx | hx := le_or_gt (τ x) 0
  · exact (hN x hx i j).trans ((le_abs_self N).trans (le_add_of_nonneg_right hs))
  · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx
    have h1 : translate (Φ k).Slice (-p.1) p ∈ ({0} : Set ℝ) ×ˢ univ :=
      ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩
    have h2 := hC k _ h1 i j
    rw [← ((F₁ k).isIdentification_translate (-p.1)).curvatureMap_eq (mem_univ p)] at h2
    rw [← (hG k).curvatureMap_eq hp]
    refine (ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h2) fun v => ?_).trans
      ((le_abs_self _).trans ((Finset.single_le_sum (f := fun l => |C l|)
        (fun l _ => abs_nonneg (C l)) (Finset.mem_univ k)).trans
          (le_add_of_nonneg_left (abs_nonneg N))))
    have h3 := (hρ k).curvatureMap i j p v
    exact (ρ.norm_map _).symm.trans_le ((congrArg norm h3).symm.trans_le
      ((((F₁ k).cylinder.curvatureMap i j p).le_of_opNorm_le h2 _).trans_eq
        (congrArg _ (ρ.norm_map v))))

end FurtherProofs.Orbifold
