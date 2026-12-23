/-
Covariant derivatives of sections of subbundles and of sums of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prod
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Derivatives in subbundles and sums over orbifolds

The covariant derivatives of all orders of a section of an invariant subbundle are those of the
section of the whole bundle.  Those of a pair bound the derivatives of its second part, and they are
the same if the first part vanishes.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.orderSize_restrict`: subbundles.
* `FurtherProofs.Orbifold.MetricBundle.orderSize_snd_le`,
  `FurtherProofs.Orbifold.MetricBundle.orderSize_inr_le`: pairs.
-/

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {V₀ : Submodule ℝ V} (m : ℕ) (x : X)

/-- **Sections of a subbundle.** -/
theorem orderSize_restrict (h : F.IsInvariant V₀) {u : X → V₀} (hu : (restrict h).IsSmooth u) :
    (restrict h).orderSize m u x = F.orderSize m (fun y => (u y : V)) x := by
  refine le_antisymm ?_ ((isParallel_subtype h).orderSize_le (fun v => le_rfl) m hu x)
  have h1 := (isParallel_projection h).orderSize_le V₀.norm_orthogonalProjectionOnto_apply_le m
    ((isSmooth_restrict h).1 hu) x
  refine le_of_eq_of_le (congrArg ((restrict h).orderSize m · x) (funext fun y => ?_)) h1
  exact (V₀.orthogonalProjectionOnto_mem_subspace_eq_self (u y)).symm

/-- **The second part of a pair.** -/
theorem orderSize_snd_le {u : X → WithLp 2 (V × W)} (hu : (F.prod F').IsSmooth u) :
    F'.orderSize m (fun y => (u y).snd) x ≤ (F.prod F').orderSize m u x :=
  isParallel_sndL.orderSize_le (fun v => WithLp.norm_snd_le _ v) m hu x

/-- **Pairs whose first part vanishes.** -/
theorem orderSize_inr_le {u : X → W} (hu : F'.IsSmooth u) :
    (F.prod F').orderSize m (fun y => WithLp.toLp 2 (0, u y)) x ≤ F'.orderSize m u x := by
  have h1 : IsParallel F' (F.prod F') ((WithLp.linearEquiv 2 ℝ (V × W)).symm.toLinearMap ∘ₗ
      .inr ℝ V W) :=
    ⟨fun {k y} _ a => WithLp.ofLp_injective 2 (Prod.ext (map_zero (F.cover.turn k y)) rfl),
      fun {k y} _ i a => WithLp.ofLp_injective 2 (Prod.ext (map_zero (F.cover.form k i y)) rfl)⟩
  exact h1.orderSize_le (fun v => (WithLp.norm_toLp_snd 2 V W v).le) m hu x

end FurtherProofs.Orbifold.MetricBundle
