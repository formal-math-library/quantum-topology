/-
Sums and products of bounded sections of metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection

/-!
# Bounded sections

The smooth sections of a metric bundle which are bounded with their covariant derivatives are closed
under sums, parallel maps and parallel pairings.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsBounded.add`: sums.
* `FurtherProofs.InstantonKnot.IsParallelPairing.isBounded`: products.
* `FurtherProofs.InstantonKnot.MetricBundle.isBounded_prod`: sections of a sum of two bundles.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}

/-- Parallel maps carry bounded sections to bounded sections. -/
theorem IsParallel.isBounded {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) {a : M → V}
    (ha : F.IsBounded a) : F'.IsBounded fun x => L (a x) := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  refine ⟨hL.isSmooth ha.isSmooth, max (‖L.toContinuousLinearMap‖ * C)
    (‖(mapForm n L).toContinuousLinearMap‖ * C), fun x => ⟨?_, ?_⟩⟩
  · exact (L.toContinuousLinearMap.le_opNorm_of_le (hC x).1).trans (le_max_left _ _)
  · have h : F'.gradient (fun x => L (a x)) x = mapForm n L (F.gradient a x) :=
      PiLp.ext fun i => hL.deriv (ha.isSmooth.isDiffAt x) i
    rw [h]
    exact ((mapForm n L).toContinuousLinearMap.le_opNorm_of_le (hC x).2).trans (le_max_right _ _)

namespace MetricBundle.IsBounded

variable {a b : M → V}

omit [FiniteDimensional ℝ V] in
theorem zero : F.IsBounded 0 where
  isSmooth := isSmooth_zero
  exists_bound := ⟨0, fun x => ⟨norm_zero.le, (norm_eq_zero.2
    (gradient_eq_zero_of_notMem_tsupport (by simp [tsupport]))).le⟩⟩

omit [FiniteDimensional ℝ V] in
theorem add (ha : F.IsBounded a) (hb : F.IsBounded b) : F.IsBounded fun x => a x + b x := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  obtain ⟨D, hD⟩ := hb.exists_bound
  refine ⟨ha.isSmooth.add hb.isSmooth, C + D, fun x => ⟨norm_add_le_of_le (hC x).1 (hD x).1, ?_⟩⟩
  rw [gradient_add (ha.isSmooth.isDiffAt x) (hb.isSmooth.isDiffAt x)]
  exact norm_add_le_of_le (hC x).2 (hD x).2

theorem neg (ha : F.IsBounded a) : F.IsBounded fun x => -a x :=
  IsParallel.isBounded (L := -LinearMap.id)
    ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩ ha

theorem sub (ha : F.IsBounded a) (hb : F.IsBounded b) : F.IsBounded fun x => a x - b x := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

end MetricBundle.IsBounded

private theorem exists_norm_apply_le {W W' W'' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    [NormedAddCommGroup W''] [NormedSpace ℝ W''] (B : W →ₗ[ℝ] W' →ₗ[ℝ] W'') (c d : ℝ) :
    ∃ K, ∀ p q, ‖p‖ ≤ c → ‖q‖ ≤ d → ‖B p q‖ ≤ K :=
  ⟨_, fun _ _ hp hq => B.toContinuousBilinearMap.le_of_opNorm₂_le_of_le le_rfl hp hq⟩

/-- **Products of bounded sections.** -/
theorem IsParallelPairing.isBounded {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    {a : M → V} {b : M → V'} (ha : F.IsBounded a) (hb : F'.IsBounded b) :
    F''.IsBounded fun x => B (a x) (b x) := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  obtain ⟨D, hD⟩ := hb.exists_bound
  obtain ⟨K, hK⟩ := exists_norm_apply_le B C D
  obtain ⟨K', hK'⟩ := exists_norm_apply_le (mapForm n ∘ₗ B) C D
  obtain ⟨K'', hK''⟩ := exists_norm_apply_le (mapForm n ∘ₗ B.flip) D C
  refine ⟨hB.isSmooth ha.isSmooth hb.isSmooth, max K (K' + K''), fun x =>
    ⟨(hK _ _ (hC x).1 (hD x).1).trans (le_max_left _ _), ?_⟩⟩
  rw [hB.gradient (ha.isSmooth.isDiffAt x) (hb.isSmooth.isDiffAt x)]
  exact (norm_add_le_of_le (hK' _ _ (hC x).1 (hD x).2) (hK'' _ _ (hD x).1 (hC x).2)).trans
    (le_max_right _ _)

/-- **Sections of a sum of two bundles** are bounded if their parts are. -/
theorem MetricBundle.isBounded_prod {a : M → WithLp 2 (V × V')} : (F.prod F').IsBounded a ↔
    F.IsBounded (fun x => (a x).fst) ∧ F'.IsBounded fun x => (a x).snd := by
  refine ⟨fun h => ⟨isParallel_fstL.isBounded h, isParallel_sndL.isBounded h⟩, fun ⟨h, h'⟩ => ?_⟩
  have h1 : IsParallel F (F.prod F')
      ((WithLp.linearEquiv 2 ℝ (V × V')).symm.toLinearMap ∘ₗ LinearMap.id.prod 0) :=
    .toLp_prod ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  have h2 : IsParallel F' (F.prod F')
      ((WithLp.linearEquiv 2 ℝ (V × V')).symm.toLinearMap ∘ₗ LinearMap.prod 0 LinearMap.id) :=
    .toLp_prod ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  convert (h1.isBounded h).add (h2.isBounded h') using 2 with x
  exact WithLp.ofLp_injective 2 (Prod.ext (add_zero (a x).fst).symm (zero_add (a x).snd).symm)

end FurtherProofs.InstantonKnot
